import "./support/setup.ts";
import assert from "node:assert/strict";
import { mkdir, symlink, writeFile } from "node:fs/promises";
import { join } from "node:path";
import { test } from "node:test";

import { gobraContractClauses, gobraMarkers } from "../src/backends/gobra/annotations.ts";
import { gobraSoundnessProblems } from "../src/backends/gobra/soundness.ts";
import { goPackages } from "../src/backends/gobra/unit.ts";
import { gobraSupports } from "../src/backends/gobra/support.ts";
import { temporary } from "./support/hermetic.ts";
import { needsNativeAddon } from "./support/native-addon.ts";

test("Gobra reads spaced annotations in Go, skips comments inside them, and leaves .gobra comments alone", () => {
  const source = [
    "package p",
    "// @ #backend",
    "// @ [opaque()]",
    "func f() {",
    "\t// @ assume false",
    "\t/* @ inhale false @ */",
    "\t//@ assert s != \"assume float32\" // inhale",
    "\t//@ assert s != `outline` /* float64 */",
    "}",
  ].join("\r\n");
  assert.deepEqual(gobraSoundnessProblems("p.go", source).map(p => [p.line, p.kind]), [
    [2, "backend-annotation"], [5, "assume"], [6, "inhale"],
  ]);
  assert.deepEqual(gobraSoundnessProblems("p.gobra", source), []);
});

test("Gobra rejects annotation delimiters that rewrite Go literals, fuse tokens or hide shipped code", () => {
  for (const line of [
    'const msg = "// @ hello"',
    'const msg = `/*@ 42 @*/`',
    'const msg = "@ */"',
    '/*@ assume false */',
    '/* comment @*/',
    '/*@ass@*//*@ume false@*/',
    '/*@ /@*//*@/ @*/ return 42',
    '/*@ // note @*/ return 42',
  ]) {
    const source = `package p\n${line}\n`;
    assert.ok(gobraSoundnessProblems("p.go", source).some(p => p.line === 2 && p.kind === "annotation"), line);
  }
  assert.deepEqual(gobraSoundnessProblems("p.go", 'package p\nconst doc = "//  @ and ##("\n'), []);
  assert.deepEqual(gobraSoundnessProblems("p.gobra", 'package p\nconst doc = "//@ not an annotation"\n'), []);
});

test("Gobra cannot prove a different return value by adding or erasing executable Go in comments", () => {
  for (const body of [
    "return 0 /*@ + 1 @*/",
    "//@ return 1\nreturn 0",
    "res = 0\n//@ res++\nreturn res",
    "//@ assert true; res = 1\nreturn res",
    "//@ Change(&res)\nreturn res",
    "//@ if true {\nreturn 1\n//@ }\nreturn 0",
  ]) {
    const text = `package p\n//@ ensures res == 1\nfunc F() (res int) {\n${body}\n}\n`;
    assert.ok(gobraSoundnessProblems("p.go", text).some(p => p.kind === "executable"), body);
  }
  const erased = "package p\n//@ ghost\n//@ decreases\nfunc F() int { return 0 }\n";
  assert.match(gobraSoundnessProblems("p.go", erased)[0]?.message ?? "", /:2: .*ghost/);
  const helper = "package p\n//@ ghost\n//@ decreases\n//@ func G() int { return 0 }\n//@ ensures res == G()\nfunc F() (res int) { return 0 }\n";
  assert.deepEqual(gobraSoundnessProblems("p.go", helper), []);
});

test("Gobra checks a loop condition for overflow on entry but not when the body returns to it", () => {
  const source = [
    "package loop",
    "//@ ensures res == 2",
    "func Loop() (res int) {",
    "    var x int8 = 126",
    "    //@ invariant x == 126 || x == 127",
    "    for x + 1 > 0 {",
    "        if x == 127 { return 2 }",
    "        x++",
    "    }",
    "    return 1",
    "}",
  ].join("\n");
  for (const header of [
    "x + 1 > 0",
    "i := 0; (x /* bounded */ +\n 1) > 0; i++",
    "i := 0\nint8(i) >= 0\ni++",
    "; x * 2 > 0; x--",
    "x << 1 > 0",
    "-x > 0",
  ]) {
    const problems = gobraSoundnessProblems("loop.go", source.replace("x + 1 > 0", header));
    assert.match(problems[0]?.message ?? "", /^loop\.go:6: .*loop condition.*overflow/, header);
  }
  for (const header of ["x > -1", "i := x + 1; i < 127; i++", "i := 0; i < len(xs); i += 2", "range xs[:n+1]", "*p > 0", ""]) {
    assert.deepEqual(gobraSoundnessProblems("loop.go", source.replace("x + 1 > 0", header)), [], header);
  }
});

test("Gobra checks assignment values but omits overflow checks on computed destination indices", () => {
  const source = "package p\nfunc Set() int { var a [257]int; var i uint8 = 255; a[i+1] = 7; return a[0] }";
  assert.match(gobraSoundnessProblems("p.go", source)[0]?.message ?? "", /index.*overflow/);
  assert.deepEqual(gobraSoundnessProblems("p.go", source.replace("a[i+1] = 7", "a[i] = a[i+1]")), []);
  const alias = "package p\ntype Counter = uint8\nfunc Loop(x int) { for Counter(x) > 0 { x++ } }";
  assert.ok(gobraSoundnessProblems("p.go", alias).some(problem => problem.kind === "loop-condition"));
});

test("Gobra can update earlier destinations before evaluating later ones in a parallel write or return", () => {
  for (const statement of ["a, b := 2, a", "i, a[i] = 1, 7", "return b, a"]) {
    const problems = gobraSoundnessProblems("p.go", `package p\nfunc F() (a,b int) { ${statement} }`);
    assert.match(problems[0]?.message ?? "", /parallel/, statement);
  }
  for (const statement of ["return Pair(x, y)", "a[0] += 1", "for i, v := range xs { a[i] = v }"]) {
    assert.deepEqual(gobraSoundnessProblems("p.go", `package p\nfunc F() { ${statement} }`), []);
  }
});

test("Gobra cannot erase integer widths or assume interface values equal themselves", () => {
  for (const [kind, source] of [
    ["named-integer", "type Count uint8\nfunc Next() bool { var x Count = 255; return x+1 > x }"],
    ["named-integer", "type (Count = (uint8); Other struct{})"],
    ["complement", "func Same() bool { var a uint8; var b uint16; return (^a == 255) == (^b == 255) }"],
    ["interface", "func Equal(x interface{}) bool { return x == x }"],
    ["interface", "func Equal(x any) bool { return x == x }"],
  ]) {
    assert.ok(gobraSoundnessProblems("p.go", `package p\n${source}`).some(problem => problem.kind === kind), source);
  }
  assert.deepEqual(gobraSoundnessProblems("p.go", 'package p\ntype Box struct { Value uint8 }\nconst label = "^ interface any"'), []);
});

test("a wildcard termination measure lets recursive pure functions assume false without proof", () => {
  for (const measure of ["_", "_ if true", "/* unchecked */ _"]) {
    const source = `package p\n//@ ensures false\n//@ decreases ${measure}\n//@ pure\nfunc Recursive() bool { return Recursive() }\n`;
    assert.match(gobraSoundnessProblems("p.go", source)[0]?.message ?? "", /:3: .*decreases _/);
    assert.match(gobraSoundnessProblems("p.gobra", source.replaceAll("//@ ", ""))[0]?.message ?? "", /:3: .*decreases _/);
  }
  assert.deepEqual(gobraSoundnessProblems("p.go", "package p\n//@ decreases n\n//@ pure\nfunc F(n int) int { return n }\n"), []);
});

test("a lone carriage return can end a comment in Gobra but not in Go", () => {
  const source = "package p\n// note\rassume false\n";
  for (const file of ["p.go", "p.gobra"]) {
    assert.match(gobraSoundnessProblems(file, source)[0]?.message ?? "", /:2: .*carriage return/);
  }
});

test("Go import refusals follow Gobra's string escapes, identifiers and ghost imports", () => {
  const source = [
    "package p",
    'import π "\\x75nsafe"',
    'import _ "\\103"',
    'import . "\\U00000075nsafe"',
    '// @ import "unsafe"',
    'const path = "unsafe"',
    'var λfloat64, outlineπ int',
  ].join("\n");
  assert.deepEqual(gobraSoundnessProblems("p.go", source).map(p => [p.line, p.kind]), [
    [2, "unsafe"], [3, "cgo"], [4, "unsafe"], [5, "unsafe"],
  ]);
  const group = 'package p\nimport (\nimportRequires Check("C")\n"unsafe"\n)\n';
  assert.deepEqual(gobraSoundnessProblems("p.gobra", group).map(p => [p.line, p.kind]), [[4, "unsafe"]]);
});

test("verified sources cannot rely on imported type aliases or constants that Gobra and Go resolve differently", () => {
  const alias = 'package p\nimport "example.com/semantics/defs"\n//@ ensures res\nfunc Reflexive(f defs.Number) (res bool) { return f == f }';
  assert.match(gobraSoundnessProblems("p.go", alias)[0]?.message ?? "", /:2: .*import/);
  const spec = 'package p\nimport ("time")\nconst seconds = time.Second';
  assert.match(gobraSoundnessProblems("p.gobra", spec)[0]?.message ?? "", /:2: .*import/);
});

test("supplemental declarations cannot replace a predeclared Go name in a proof", () => {
  const min = "func min(x, y int) int { return 12 }";
  for (const file of ["gobra_specs.gobra", "x_spots_test.go", "x_refute_min.go"]) {
    const source = `package p\n// TRUSTED: helper\n//@ trusted\n${min}\n`;
    assert.match(gobraSoundnessProblems(file, source)[0]?.message ?? "", /:4: .*predeclared.*min/);
  }
  assert.match(gobraSoundnessProblems("p.go", `package p\n//@ ghost pure ${min}`)[0]?.message ?? "", /predeclared.*min/);
  assert.match(gobraSoundnessProblems("p.gobra", "package p\nconst (n = 0; true = false)")[0]?.message ?? "", /predeclared.*true/);
  assert.deepEqual(gobraSoundnessProblems("p.go", `package p\n${min}`), []);
  assert.deepEqual(gobraSoundnessProblems("p_spots_test.go", "package p\nfunc SpotMin() int { return min(3, 5) }"), []);
});

test("Gobra contracts span annotated lines and semicolons without counting comments or strings as clauses or trust sites", () => {
  const source = [
    "// @ requires x > 0 &&",
    "// @   Allowed(x) // axiom",
    '/* @ ensures s == "trusted; requires f()"; preserves acc(p) @ */',
    "//@ pure; trusted",
    "func F(x int) (s string) {}",
  ].join("\r\n");
  assert.deepEqual(gobraContractClauses(source), ["x > 0 && Allowed(x)", 's == "trusted; requires f()"', "acc(p)"]);
  assert.deepEqual(gobraMarkers(source), [{ line: 4, marker: "trusted", text: "//@ pure; trusted" }]);
  const spec = "//@ requires Ignored()\nrequires Valid(x); ensures\n  P(x)\nfunc F(x int) {}\n";
  assert.deepEqual(gobraContractClauses(spec, "specs.gobra"), ["Valid(x)", "P(x)"]);
});

test("Go package lookup accepts an absolute path through a link above the checkout", async () => {
  const base = temporary("gobra-alias-");
  const root = join(base, "real", "checkout");
  await mkdir(join(root, ".git"), { recursive: true });
  const file = join(root, "fees.go");
  await writeFile(file, "package fees\n");
  await symlink(join(base, "real"), join(base, "link"), "junction");
  assert.deepEqual(await goPackages([join(base, "link", "checkout", "fees.go")], root), [[file]]);
});

test("a Go helper does not make a non-Go unit verifiable in place", async t => {
  const root = temporary("gobra-source-");
  const unit = { language: "python", name: "f", source: "app.py::f", files: ["app.py", "helper.go"] };
  const support = await gobraSupports(unit, t.signal, root);
  assert.equal(support.ok, false);
  assert.match(support.reasons[0]!, /app\.py/);
});

test("supports checks the existing package, not the siblings of planned files or unrequested Go tests", { skip: needsNativeAddon }, async t => {
  const root = temporary("gobra-support-");
  await mkdir(join(root, "planned"));
  await writeFile(join(root, "planned", "other.go"), 'package q\nimport "C"\n');
  await writeFile(join(root, "p.go"), "package p\nfunc F(x float64) {}\n");
  await writeFile(join(root, "specs.gobra"), "package p\nghost func G() { assume false }\n");
  await writeFile(join(root, "p_test.go"), 'package p\nimport "unsafe"\n');
  const unit = { language: "go", name: "F", source: "p.go::F", files: ["p.go", "planned/new.go"] };
  const support = await gobraSupports(unit, t.signal, root);
  assert.equal(support.ok, false);
  assert.equal(support.reasons.length, 2);
  assert.match(support.reasons[0]!, /^p\.go:2: .*float64/);
  assert.match(support.reasons[1]!, /^specs\.gobra:2: .*assume/);
});
