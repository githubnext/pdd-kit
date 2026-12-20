import { personalHomes } from "./support/setup.ts";
import assert from "node:assert/strict";
import { hash } from "node:crypto";
import { readFile, writeFile } from "node:fs/promises";
import { join } from "node:path";
import { test } from "node:test";

import { runTool } from "../src/backends/tool-cli.ts";
import { applyMutant, codeMask, mutantLanguage, mutantsOf } from "../src/workflows/lib/mutants.ts";
import type { MutationReport } from "../src/workflows/lib/spec-quality.ts";
import { setVariables, temporary } from "./support/hermetic.ts";

const real = process.env.PDD_KIT_REAL_GOBRA === "1" ? false : "set PDD_KIT_REAL_GOBRA=1 with pinned Gobra and Go installed";

async function mutate(root: string, kind: "code" | "spec", signal: AbortSignal) {
  const inputs = ["a_refute_wrong.go", "a_test.go"];
  const scratch = temporary("gobra-mutate-");
  const out = join(scratch, "report.json");
  let output = "";
  const collect = (text: string) => { output += text; };
  const code = await runTool("gobra", "mutate", [
    "--kind", kind, "--root", root, "--work", join(scratch, "work"), "--out", out, "--jobs", "1",
    ...inputs.flatMap(file => ["--input", file]), "a.go",
  ], { out: collect, err: collect }, signal);
  assert.equal(code, 0, output);
  const report = JSON.parse(await readFile(out, "utf8")) as MutationReport;
  assert.deepEqual(report.inputs, await Promise.all(inputs.map(async path => ({
    path, sha256: hash("sha256", await readFile(join(root, path))),
  }))));
  assert.doesNotMatch(report.check, /a_refute_wrong\.go|a_test\.go/);
  return report;
}

test("real Gobra: code mutation distinguishes an invalid pointer parameter from a disproved postcondition", { skip: real }, async t => {
  setVariables(t, { PDD_KIT_TOOLS_HOME: personalHomes.tools, GOTOOLCHAIN: "local", GOPROXY: "off", CI: "false" });
  const root = temporary("gobra-code-");
  await writeFile(join(root, "go.mod"), "module example.com/test\n\ngo 1.24\n");
  await writeFile(join(root, "a.go"), "package p\n//@ ensures r == 0\nfunc F(p *int) (r int) { return 0 }\n");
  await writeFile(join(root, "a_refute_wrong.go"), "//go:build pdd_refute_wrong\n\npackage p\n//@ ensures r == 1\nfunc Wrong() (r int) { return F(nil) }\n");
  await writeFile(join(root, "a_test.go"), 'package p\nimport "testing"\nfunc TestF(t *testing.T) {}\n');
  const report = await mutate(root, "code", t.signal);
  assert.deepEqual(report.mutants.map(m => [m.after, m.outcome]), [
    ["func F(p +int) (r int) { return 0 }", "unviable"],
    ["func F(p *int) (r int) { return 1 }", "killed"],
  ]);
});

test("real Gobra: spec mutation hashes refutations and ordinary tests without verifying them as primary inputs", { skip: real }, async t => {
  setVariables(t, { PDD_KIT_TOOLS_HOME: personalHomes.tools });
  const root = temporary("gobra-spec-");
  await writeFile(join(root, "a.go"), "package p\n//@ preserves acc(p)\n//@ ensures r == *p\nfunc F(p *int) (r int) { return *p }\n");
  await writeFile(join(root, "a_refute_wrong.go"), "//go:build pdd_refute_wrong\n\npackage p\n//@ ensures false\nfunc Wrong() {}\n");
  await writeFile(join(root, "a_test.go"), 'package p\nimport "testing"\n// Call a pdd_spot.\nfunc TestF(t *testing.T) {}\n');
  const report = await mutate(root, "spec", t.signal);
  assert.deepEqual(report.mutants.map(m => [m.after, m.outcome]), [
    ["//@ ensures r != *p", "killed"],
    ["//@ ensures r == +p", "unviable"],
  ]);
});

test("standalone Gobra definitions are spec only, and Go-style annotation comments do not become clauses", () => {
  assert.equal(mutantLanguage("pkg/arith/arith.go"), "go");
  const language = mutantLanguage("pkg/arith/gobra_specs.gobra")!;
  const source = [
    "package arith",
    "//@ ensures false",
    "requires x > 0",
    "decreases",
    "pure func valid(x int) bool { return x > 1 && `x + 1` != `z` }",
  ].join("\n");
  const spec = mutantsOf(source, language, "spec");
  assert.deepEqual([...new Set(spec.map(m => m.line))], [3, 5]);
  assert.ok(spec.every(m => m.original !== "+"));
  assert.deepEqual(mutantsOf(source, language, "code"), []);
});

test("a Go implementation without annotations contributes no spec mutants", () => {
  const source = "package p\nfunc Next(x int) int { return x + 1 }\n";
  assert.deepEqual(mutantsOf(source, "go", "spec"), []);
  assert.ok(mutantsOf(source, "go", "code").some(m => m.original === "+"));
});

test("mutantsOf splits Go implementation code from //@ and /*@ ... @*/ Gobra specs and ignores raw strings", () => {
  const src = [
    "package arith",
    "",
    "// plain comment: 1 + 2 <= 3",
    "/* plain block: a && b */",
    "const rawSlash = `\\`",
    "const rawMulti = `x + 1 <= 2",
    "y == true`",
    "//@ requires 0 <= lo && lo <= hi",
    "/*@",
    "ensures lo <= res && res <= hi",
    "@*/",
    "func SafeMidpoint(lo, hi int) (res int) {",
    "\treturn lo + (hi-lo)/2",
    "}",
    "",
  ].join("\n");

  const mask = codeMask(src, "go");
  assert.equal(mask[src.indexOf("1 + 2")], false, "plain // comment is masked");
  assert.equal(mask[src.indexOf("a && b")], false, "plain /* */ block comment is masked");
  assert.equal(mask[src.indexOf("x + 1")], false, "multiline raw string is masked");
  assert.equal(mask[src.indexOf("y == true")], false, "second line of raw string is masked");

  const specMutants = mutantsOf(src, "go", "spec");
  assert.ok(specMutants.length > 0, "expected spec mutants inside //@ and /*@ ... @*/");
  assert.ok(specMutants.every(m => m.line >= 8 && m.line <= 10), `unexpected spec mutant lines: ${specMutants.map(m => m.line).join(", ")}`);
  assert.ok(specMutants.some(m => m.line === 8 && m.original === "<="));
  assert.ok(specMutants.some(m => m.line === 10 && m.original === "&&"));

  const codeMutants = mutantsOf(src, "go", "code");
  assert.ok(codeMutants.length > 0, "expected code mutants inside function body");
  assert.ok(codeMutants.every(m => m.line === 13), `unexpected code mutant lines: ${codeMutants.map(m => `${m.line}:${m.original}`).join(", ")}`);
  const mutated = applyMutant(src, codeMutants.find(m => m.original === "+")!);
  assert.match(mutated, /return lo - \(hi-lo\)\/2/);
});

test("spaced Gobra annotations keep UTF-16 mutation positions in a CRLF Go file", () => {
  const source = [
    "package p",
    "const label = `🐢 // @ ensures false`",
    "// @ requires x >= 0",
    "/* @ ensures r == x + 1 @ */",
    "func Next(x int) (r int) { return x + 1 }",
  ].join("\r\n");
  const spec = mutantsOf(source, "go", "spec");
  assert.deepEqual([...new Set(spec.map(m => m.line))], [3, 4]);
  assert.equal(applyMutant(source, spec.find(m => m.original === "==")!), source.replace("r == x", "r != x"));
  assert.deepEqual([...new Set(mutantsOf(source, "go", "code").map(m => m.line))], [5]);
});

test("mutantsOf handles Go backslash raw strings in addsNumbers, Go channel <- operators, and comments/raw strings inside specs", () => {
  const concatSrc = "package p\nfunc Join(dir string) string { return dir + `\\` + `.env` }\n";
  assert.equal(mutantsOf(concatSrc, "go", "code").filter(m => m.original === "+").length, 0);

  const indexSrc = "package p\nfunc ByteSum(x byte) byte { return x + `\\`[0] }\n";
  assert.ok(mutantsOf(indexSrc, "go", "code").some(m => m.original === "+" && m.replacement === "-"));

  const chanSrc = "package p\nfunc Pipe(ch <-chan int, out chan<- int) bool {\n\tv := <-ch\n\tout <- v\n\treturn v<3\n}\n";
  const chanMutants = mutantsOf(chanSrc, "go", "code");
  assert.deepEqual(chanMutants.filter(m => m.original === "<").map(m => m.after), ["\treturn v<=3"]);

  const specSrc = [
    "package p",
    "//@ requires x > 0 /* note: 1 + 2 */",
    "//@ ensures u == `http://x` && x > 0",
    "func F(x int, u string) {}",
    "",
  ].join("\n");
  const specMutants = mutantsOf(specSrc, "go", "spec");
  assert.equal(specMutants.filter(m => m.line === 2 && (m.original === "1" || m.original === "+" || m.original === "2")).length, 0);
  assert.ok(specMutants.some(m => m.line === 3 && m.original === "&&"), "real spec operator after raw URL stays mutable");
  assert.ok(specMutants.some(m => m.line === 3 && m.original === ">"), "real spec comparison after raw URL stays mutable");
});
