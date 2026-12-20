import { personalHomes } from "./support/setup.ts";
import assert from "node:assert/strict";
import { mkdir, symlink, unlink, writeFile } from "node:fs/promises";
import { delimiter, join } from "node:path";
import { test } from "node:test";

import { gobraPin, gobraZ3Pin, javaRuntimePin } from "../src/backends/gobra-kit/pins.ts";
import { gobraContractClauses, gobraMarkers, scanGoSource } from "../src/backends/gobra/annotations.ts";
import { gobraErrorLines, parseGobraStats } from "../src/backends/gobra/stats.ts";
import { gobra, gobraLayout } from "../src/backends/gobra/index.ts";
import { gobraReport, summarizeStats } from "../src/backends/gobra/report.ts";
import { gobraSoundnessProblems } from "../src/backends/gobra/soundness.ts";
import { gobraSupports } from "../src/backends/gobra/support.ts";
import { goModuleName, goModuleRoot, goPackages, gobraUnitFiles, isGoFile, isGoSpotFile } from "../src/backends/gobra/unit.ts";
import { checkCommand, shellLine, sourcesOf } from "../src/backends/knowledge.ts";
import { registry } from "../src/backends/registry.ts";
import { shArgv } from "../src/backends/sh.ts";
import { resolveBackend } from "../src/backends/resolve.ts";
import { runTool } from "../src/backends/tool-cli.ts";
import type { Command, Unit } from "../src/backends/types.ts";
import { whichBackend } from "../src/backends/which-backend.ts";
import { runProcess } from "../src/workflows/lib/processes.ts";
import { setVariables, temporary } from "./support/hermetic.ts";
import { needsNativeAddon } from "./support/native-addon.ts";
import { pddKitShim } from "./support/pdd-kit-shim.ts";

const signal = () => new AbortController().signal;

async function runCommand(command: Command, cwd: string, signal: AbortSignal) {
  const argv = shArgv(shellLine(command));
  assert.ok(argv);
  const ran = await runProcess(argv, { cwd, signal });
  assert.equal(ran.error, undefined);
  return { code: ran.exit_code, output: ran.stdout + ran.stderr };
}

test("Gobra is registered, claims go, verifies in place with no wall-clock limit, and configures pins and CI", () => {
  assert.ok(registry.includes(gobra));
  assert.equal(gobra.id, "gobra");
  assert.deepEqual(gobra.languages, ["go"]);
  assert.equal(gobra.setup.layout, gobraLayout);
  assert.equal(gobra.commands.checksTogether, true);
  assert.deepEqual(gobra.skills, ["gobra"]);
  assert.deepEqual(gobra.setup.pins.map(pin => [pin.tool, pin.version]), [
    [gobraPin.tool, gobraPin.version],
    [gobraZ3Pin.tool, gobraZ3Pin.version],
    [javaRuntimePin.tool, javaRuntimePin.version],
  ]);

  const unit: Unit = { name: "SafeMidpoint", language: "go", source: "arith/arith.go::SafeMidpoint", files: ["arith/arith.go"] };
  const check = gobra.commands.check(unit);
  const prove = gobra.commands.prove(unit);
  assert.equal(check.timeoutMs, undefined);
  assert.equal(prove.timeoutMs, undefined);
  assert.equal(check.cwd, undefined);
  assert.equal(prove.cwd, undefined);
  assert.equal(gobraLayout.specModule, "<package>/gobra_specs.gobra");
});

test("planned .go and .gobra sources both route to Gobra without a tool install", async t => {
  const root = temporary("gobra-planned-");
  for (const path of ["pkg/inc.go::Inc", "pkg/gobra_specs.gobra"]) {
    const result = await whichBackend(["--root", root, path], t.signal, registry);
    assert.equal(result.exitCode, 0, result.err);
    assert.match(result.out!, /, go\): gobra, in place/);
  }
});

test("unit helpers classify Go files, SPOT files, and read go.mod", async () => {
  assert.equal(isGoFile("a.go"), true);
  assert.equal(isGoFile("specs.gobra"), true);
  assert.equal(isGoFile("a.rs"), false);
  assert.equal(isGoSpotFile("a_spots_test.go"), true);
  assert.equal(isGoSpotFile("a_test.go"), false);
  assert.deepEqual(
    gobraUnitFiles({ source: "pkg/b.go::Mid", files: ["pkg/a.go", "README.md", "pkg/a.go"], spots: ["pkg/a_spots_test.go"] }),
    ["pkg/b.go", "pkg/a.go", "pkg/a_spots_test.go"],
  );

  const root = temporary("gobra-mod-");
  const pkgDir = join(root, "pkg", "arith");
  await mkdir(pkgDir, { recursive: true });
  await writeFile(join(root, "go.mod"), 'module "example.com/demo"\n\ngo 1.24\n');
  await writeFile(join(pkgDir, "arith.go"), "package arith\n");
  assert.equal(goModuleRoot(join("pkg", "arith", "arith.go"), root), root);
  assert.equal(goModuleName(root), "example.com/demo");
  const sibling = `${root}-sibling`;
  await mkdir(join(sibling, "pkg"), { recursive: true });
  await writeFile(join(sibling, "go.mod"), "module example.com/sibling\n");
  assert.equal(goModuleRoot(join(sibling, "pkg", "a.go"), root), root);
});

test("Gobra checks each package separately with sibling code, specs and SPOTs, keeping explicit negative inputs", async () => {
  const root = temporary("gobra-pkgs-");
  await mkdir(join(root, "pkg"));
  for (const file of ["pkg/a.go", "pkg/b.go", "pkg/gobra_specs.gobra", "pkg/a_spots_test.go", "pkg/a_test.go", "pkg/a_refute_bad.go", "app.go"]) {
    await writeFile(join(root, file), "package p\n");
  }
  const pkg = ["a.go", "a_spots_test.go", "b.go", "gobra_specs.gobra"].map(file => join(root, "pkg", file));
  assert.deepEqual(await goPackages(["pkg/b.go", "app.go", "./pkg/a.go"], root), [pkg, [join(root, "app.go")]]);
  for (const requested of ["pkg/a_refute_bad.go", "pkg/a_test.go"]) {
    assert.deepEqual(await goPackages([requested], root), [[...pkg, join(root, requested)].sort()]);
  }
  await assert.rejects(goPackages(["pkg/absent.go"], root), /absent\.go/);
});

test("Gobra mutation selects package inputs without dropping explicit test and refutation targets", async t => {
  const root = temporary("gobra-mutation-sources-");
  const targets = ["a.go", "a_test.go", "a_refute_wrong.go"];
  for (const file of [...targets, "a_spots_test.go", "notes.txt"]) await writeFile(join(root, file), "package p\n");
  const automatic = await sourcesOf(gobra, ["a.go"], root, t.signal);
  assert.deepEqual(automatic?.files, ["a.go", "a_spots_test.go"]);
  const explicit = await sourcesOf(gobra, targets, root, t.signal);
  assert.deepEqual(explicit?.files, ["a.go", "a_refute_wrong.go", "a_spots_test.go", "a_test.go"]);
  const command = shellLine(checkCommand(gobra, targets, root));
  for (const file of targets) assert.ok(command.includes(file), command);
  await assert.rejects(sourcesOf(gobra, ["a.go", "notes.txt"], root, t.signal)!, /notes\.txt/);
});

test("Gobra finds sibling packages from a subdirectory but never reads through project links or a non-file go.mod", async () => {
  const root = temporary("gobra-boundary-");
  for (const dir of [".git", "first", "other"]) await mkdir(join(root, dir));
  const source = join(root, "other", "source.go");
  await writeFile(source, "package other\n");
  assert.deepEqual(await goPackages(["../other/source.go"], join(root, "first")), [[source]]);
  await symlink(join(root, "other"), join(root, "alias"), "junction");
  await assert.rejects(goPackages(["alias/source.go"], root), /alias/);
  await assert.rejects(goPackages([source], temporary("gobra-other-")), /outside/);
  await mkdir(join(root, "other", "go.mod"));
  assert.throws(() => goModuleRoot(source, root), /go\.mod.*regular file/);
});

test("CI hands the committed gate every tracked package's sources and SPOTs, never an empty or failed listing", async t => {
  const root = temporary("gobra-ci-");
  const ci = gobra.ci.steps[0]!.run;
  await mkdir(join(root, ".github", "pdd-kit"), { recursive: true });
  await writeFile(join(root, gobra.ci.files[0]!.path), "process.stdout.write(JSON.stringify(process.argv.slice(2)))\n");
  const outside = await runCommand(ci, root, t.signal);
  assert.notEqual(outside.code, 0);
  const init = await runCommand({ argv: ["git", "init", "-q"] }, root, t.signal);
  assert.equal(init.code, 0, init.output);
  const empty = await runCommand(ci, root, t.signal);
  assert.notEqual(empty.code, 0);
  assert.match(empty.output, /No tracked Go or Gobra sources/);
  for (const dir of ["plain", "refutes", "specs", "sub dir"]) await mkdir(join(root, dir));
  await writeFile(join(root, "plain", "main.go"), "package main\nfunc F(x float64) {}\n");
  await writeFile(join(root, "plain", "main_test.go"), "package main\n//@ ensures true\nfunc TestOnly() {}\n");
  const track = async () => {
    const result = await runCommand({ argv: ["git", "add", "-A"] }, root, t.signal);
    assert.equal(result.code, 0, result.output);
  };
  await track();
  assert.notEqual((await runCommand(ci, root, t.signal)).code, 0);
  await writeFile(join(root, "-a.go"), "package p\n// @ ensures true\nfunc F() {}\n");
  for (const file of ["b.go", "refutes/a.go", "refutes/a_refute_bad.go", "specs/a.go", "specs/gobra_specs.gobra", "sub dir/a.go", "sub dir/a_test.go", "sub dir/a_spots_test.go"]) {
    await writeFile(join(root, file), "package p\n");
  }
  await track();
  await writeFile(join(root, "plain", "untracked.go"), "package main\n//@ ensures true\n");
  const result = await runCommand(ci, root, t.signal);
  assert.equal(result.code, 0, result.output);
  assert.deepEqual(JSON.parse(result.output), ["gobra", "./-a.go", "./b.go", "./refutes/a.go", "./specs/a.go", "./specs/gobra_specs.gobra", "./sub dir/a.go", "./sub dir/a_spots_test.go"]);
  await unlink(join(root, "-a.go"));
  const missing = await runCommand(ci, root, t.signal);
  assert.notEqual(missing.code, 0);
  assert.match(missing.output, /-a\.go/);
});

test("scanGoSource and gobraContractClauses respect Go raw strings, interpreted strings, runes, and block comments", () => {
  const source = [
    "package arith",
    "",
    "// ordinary comment mentioning requires x > 0 and float64 and outline",
    "/* block comment with //  @ assume false and import \"unsafe\" */",
    "//@ requires 0 <= lo && lo <= hi",
    "/*@",
    "ensures lo <= res && res <= hi",
    "preserves acc(p)",
    "@*/",
    "func Safe(lo, hi int) (res int) {",
    "\traw := `",
    "//  @ assume false",
    "var x float64",
    "`",
    "\tmsg := \"//  @ inhale acc(p)\"",
    "\tr := '\"'",
    "\t_, _, _ = raw, msg, r",
    "\treturn lo + (hi-lo)/2",
    "}",
    "",
  ].join("\n");

  const scanned = scanGoSource(source);
  assert.doesNotMatch(scanned.code, /float64/);
  assert.doesNotMatch(scanned.code, /assume/);
  assert.deepEqual(gobraContractClauses(source), [
    "0 <= lo && lo <= hi",
    "lo <= res && res <= hi",
    "acc(p)",
  ]);
  assert.deepEqual(gobraSoundnessProblems("arith.go", source), []);
  assert.deepEqual(gobraMarkers(source), []);
});

test("gobraSoundnessProblems catches every audited Gobra hazard and passes clean Go", () => {
  const clean = "package ok\n\n//@ requires x < 100\n//@ ensures res == x + 1\nfunc Inc(x int) (res int) { return x + 1 }\n";
  assert.deepEqual(gobraSoundnessProblems("ok.go", clean), []);

  const cases: [string, string][] = [
    ["directive", 'package p\nconst s = "##(--noVerify)"\n'],
    ["outline", "package p\nfunc f(a, b int) int {\n//@ outline ( a = a + b )\nreturn a\n}\n"],
    ["float", "package p\nfunc f(x float64) bool { return x == x }\n"],
    ["backend-annotation", "package p\n//@ #backend[opaque()]\nfunc f() {}\n"],
    ["cgo", 'package p\nimport "C"\nfunc f() {}\n'],
    ["unsafe", 'package p\nimport "unsafe"\nfunc f() {}\n'],
    ["assume", "package p\nfunc f(x int) {\n//@ assume x > 0\n}\n"],
    ["inhale", "package p\nfunc f(p *int) {\n//@ inhale acc(p)\n}\n"],
  ];

  for (const [kind, text] of cases) {
    const found = gobraSoundnessProblems("bad.go", text);
    assert.ok(found.some(problem => problem.kind === kind), `expected ${kind}, got ${JSON.stringify(found)}`);
  }
});

test("gobraSupports accepts non-existent planned files, refuses unsound existing files, and falls back for state-machine", { skip: needsNativeAddon }, async t => {
  const root = temporary("gobra-supports-");
  const missing: Unit = { name: "Planned", language: "go", source: "pkg/planned.go::Planned", files: ["pkg/planned.go"] };
  const planned = await gobraSupports(missing, t.signal, root);
  assert.equal(planned.ok, true);
  if (planned.ok) assert.equal(planned.relation.kind, "in-place");

  const badFile = join(root, "float.go");
  await writeFile(badFile, "package p\nfunc F(x float64) bool { return x == x }\n");
  const refused = await gobraSupports({ name: "F", language: "go", source: "float.go::F", files: ["float.go"] }, t.signal, root);
  assert.equal(refused.ok, false);
  if (!refused.ok) assert.ok(refused.reasons.some(reason => reason.includes("float32/float64")));

  const routed = await resolveBackend(
    { name: "F", language: "go", source: "float.go::F", files: [badFile], subject: "state-machine" },
    {},
    undefined,
    t.signal,
    registry,
    root,
  );
  assert.equal(routed.backend, "tla", "a Go state-machine refused by Gobra falls back to TLA+");

  const clean = temporary("gobra-clean-");
  const cleanFile = join(clean, "clean.go");
  await writeFile(cleanFile, "package p\nfunc Inc(x int) int { return x + 1 }\n");
  setVariables(t, { PDD_KIT_TOOLS_HOME: temporary("gobra-empty-tools-"), ATOMIC_OFFLINE: "1" });
  await assert.rejects(
    gobraSupports({ name: "Inc", language: "go", source: "clean.go::Inc", files: ["clean.go"] }, t.signal, clean),
    { name: "ToolInstallStop" },
  );
});

test("check and report inspect sibling sources before starting Gobra, even with shell punctuation in the path", { skip: needsNativeAddon }, async t => {
  const root = temporary("gobra-check-");
  const file = "-who's $(pwd).go";
  await writeFile(join(root, file), "package p\n");
  await writeFile(join(root, "other.go"), "package p\n// ##(--noVerify)\n//@ trusted\nfunc Stub() {}\n");
  setVariables(t, { PATH: `${pddKitShim()}${delimiter}${process.env.PATH}`, Z3_EXE: "not-shown" });
  const check = await runCommand(gobra.commands.check({ name: "p", source: file, files: [file], language: "go" }), root, t.signal);
  assert.equal(check.code, 125, check.output);
  assert.match(check.output, /other\.go:2: .*##\(/);
  const report = await gobraReport([file], root, t.signal);
  assert.match(report, /UNSOUND .*other\.go:2: .*##\(/);
  assert.match(report, /other\.go:3: trusted/);
  assert.match(report, /Z3_EXE is set/);
  assert.doesNotMatch(report, /not-shown|VERIFIED|0 errors/);
});

test("a missing mutation target cannot kill a mutant, but still fails ordinary check and trust", async t => {
  const root = temporary("gobra-missing-target-");
  const unit: Unit = { name: "Missing", source: "missing.go", files: ["missing.go"], language: "go" };
  setVariables(t, { PATH: `${pddKitShim()}${delimiter}${process.env.PATH}` });
  for (const [mutant, expected] of [["", 1], ["mutant-id", 125]] as const) {
    setVariables(t, { PDD_KIT_MUTANT: mutant });
    for (const command of [gobra.commands.check(unit), gobra.commands.prove(unit)]) {
      const result = await runCommand(command, root, t.signal);
      assert.equal(result.code, expected, result.output);
      assert.match(result.output, /missing\.go.*not found/);
    }
  }
});

test("parseGobraStats and gobraErrorLines read real Gobra output shapes", async () => {
  const stats = parseGobraStats(JSON.stringify([
    {
      id: ".. - probes.TrustedStub(int)",
      pkgId: ".. - probes",
      pkg: "probes",
      name: "probes.TrustedStub",
      args: "(int)",
      nodeType: "FunctionDeclaration",
      trusted: true,
      abstract: true,
      viperMembers: [{ name: "TrustedStub_F", taskName: ".. - probes", time: 20, nodeType: "Method", success: true, cached: false, fromImport: false, hasBody: false, verified: false }],
      dependencies: [],
    },
  ]));
  assert.equal(stats.length, 1);
  assert.equal(stats[0]!.trusted, true);
  assert.deepEqual(summarizeStats([
    { ...stats[0]!, trusted: false, abstract: false, viperMembers: [] },
  ]), ["  UNVERIFIED probes.TrustedStub(int) (FunctionDeclaration)"]);

  assert.ok(gobraSoundnessProblems("gobra_specs.gobra", "package p\nfunc f() { assume false }\n").some(p => p.kind === "assume"));
  assert.ok(gobraSoundnessProblems("a.go", "package p\n//@ ghost func f(x float64) bool { return x == x }\n").some(p => p.kind === "float"));
  assert.ok(gobraSoundnessProblems("a.go", 'package p\nimport ("unsafe")\n').some(p => p.kind === "unsafe"));
  assert.ok(gobraSoundnessProblems("a.go", "package p\nimport `unsafe`\n").some(p => p.kind === "unsafe"));
  assert.deepEqual(gobraSoundnessProblems("a.go", 'package p\nconst doc = `\nimport "unsafe"\n`\n'), []);

  const nonGo = await gobraSupports({ name: "Py", language: "python", source: "app.py::Py", files: ["app.py"] }, signal());
  assert.equal(nonGo.ok, false);

  const errors = gobraErrorLines([
    "08:42:26.432 [worker] ERROR viper.gobra.reporting.FileWriterReporter - Error at: </work/bad.go:6:9> Expression may cause integer overflow.",
    "Expression (lo + hi) / 2 might cause integer overflow.",
    "08:42:26.523 [thread-1] ERROR viper.gobra.Gobra - Gobra found 1 error.",
  ].join("\n"));
  assert.ok(errors.some(line => line.includes("Expression (lo + hi) / 2 might cause integer overflow.")));
});

test("pdd-kit tool gobra report validates arguments and renders A6 help", async () => {
  let out = "";
  let err = "";
  const helpCode = await runTool("gobra", "report", ["--help"], { out: s => { out += s; }, err: s => { err += s; } }, signal(), registry);
  assert.equal(helpCode, 0, err);
  assert.match(out, /Usage:\n  pdd-kit tool gobra report/);

  err = "";
  const missingCode = await runTool("gobra", "report", [], { out: () => {}, err: s => { err += s; } }, signal(), registry);
  assert.equal(missingCode, 2);
  assert.match(err, /Name the Go files to check/);
});

const real = process.env.PDD_KIT_REAL_GOBRA === "1" ? false : "set PDD_KIT_REAL_GOBRA=1 with pinned Gobra and Go installed";

const midpoint = "package arith\n\n//@ requires 0 <= lo && lo <= hi\n//@ ensures lo <= res && res <= hi\nfunc Mid(lo, hi int) (res int) { return lo + (hi-lo)/2 }\n";
const midUnit: Unit = { name: "Mid", language: "go", source: "arith/mid.go::Mid", files: ["arith/mid.go"] };

async function realProject() {
  const root = temporary("gobra-real-");
  await mkdir(join(root, "arith"));
  await writeFile(join(root, "go.mod"), "module example.com/realtest\n\ngo 1.24\n");
  await writeFile(join(root, "arith", "mid.go"), midpoint);
  return root;
}

test("real Gobra: ready, routing, report and check distinguish verified code, errors and overflow", { skip: real }, async t => {
  setVariables(t, { PDD_KIT_TOOLS_HOME: personalHomes.tools, PATH: `${pddKitShim()}${delimiter}${process.env.PATH}` });
  const root = await realProject();
  let readyOutput = "";
  const collect = (message: string) => { readyOutput += message; };
  const ready = await runTool("gobra", "ready", [], { out: collect, err: collect }, t.signal, registry);
  assert.equal(ready, 0, readyOutput);
  assert.match(readyOutput, /Gobra found 0 errors\./);
  const supported = await gobra.supports({ ...midUnit, files: [...midUnit.files, "planned/not-yet.go"] }, t.signal, root);
  assert.ok(supported.ok, JSON.stringify(supported));
  const check = gobra.commands.check(midUnit);
  const good = await runCommand(check, root, t.signal);
  assert.equal(good.code, 0, good.output);
  const report = await gobraReport(midUnit.files, root, t.signal);
  assert.match(report, /VERIFIED +arith\.Mid\(/, report);
  await writeFile(join(root, "arith", "mid.go"), midpoint.replace("lo + (hi-lo)/2", "(lo + hi) / 2"));
  const bad = await runCommand(check, root, t.signal);
  assert.equal(bad.code, 1, bad.output);
  assert.match(bad.output, /might cause integer overflow/);
  await writeFile(join(root, "arith", "mid.go"), "package arith\nfunc Mid( {\n");
  const invalid = await gobra.supports(midUnit, t.signal, root);
  assert.ok(!invalid.ok && invalid.reasons.some(line => /mid\.go|ERROR viper\.gobra/.test(line)), JSON.stringify(invalid));
});

test("real Gobra: mutant prove still requires trust and an explicit refutation is checked", { skip: real }, async t => {
  setVariables(t, { PDD_KIT_TOOLS_HOME: personalHomes.tools, PATH: `${pddKitShim()}${delimiter}${process.env.PATH}`, CI: "false", PDD_KIT_MUTANT: "mutant-id" });
  const root = await realProject();
  const refute = "arith/mid_refute_wrong.go";
  await writeFile(join(root, refute), "//go:build pdd_refute_wrong\n\npackage arith\n\n//@ ensures res == 8\nfunc refuted_wrong() (res int) { return Mid(7, 7) }\n");
  const rejected = await runCommand(checkCommand(gobra, [refute], root), root, t.signal);
  assert.equal(rejected.code, 1, rejected.output);
  assert.match(rejected.output, /mid_refute_wrong\.go:.*Postcondition might not hold/);
  await writeFile(join(root, "arith", "mid.go"), `${midpoint}\n// TRUSTED: not attached to a trusted item\n`);
  const unjudged = await runCommand(gobra.commands.prove(midUnit), root, t.signal);
  assert.equal(unjudged.code, 125, unjudged.output);
  assert.match(unjudged.output, /STRAY/);
});

test("real Gobra: prove and standalone CI verify a package, SPOT and refutation with stock Go", { skip: real }, async t => {
  setVariables(t, { PDD_KIT_TOOLS_HOME: personalHomes.tools, PATH: `${pddKitShim()}${delimiter}${process.env.PATH}`, GOTOOLCHAIN: "local", GOPROXY: "off", CI: "true" });
  const root = await realProject();
  const pass = async (command: Command) => {
    const ran = await runCommand(command, root, t.signal);
    assert.equal(ran.code, 0, ran.output);
    return ran.output;
  };
  await pass({ argv: ["git", "init", "-q"] });
  await writeFile(join(root, "arith", "mid_spots_test.go"), "package arith\n\n// pdd_spot: equal bounds\n//@ ensures res == 7\nfunc spotEqual() (res int) { return Mid(7, 7) }\n");
  await writeFile(join(root, "arith", "mid_test.go"), 'package arith\n\nimport "testing"\n\nfunc TestEqual(t *testing.T) { if spotEqual() != 7 { t.Fatal("equal bounds") } }\n');
  await writeFile(join(root, "arith", "mid_refute_wrong.go"), "//go:build pdd_refute_wrong\n\npackage arith\n\n//@ ensures res == 8\nfunc refuted_wrong() (res int) { return Mid(7, 7) }\n");
  await pass(gobra.ci.files[0]!.write);
  await pass({ argv: ["git", "add", "-A"] });
  await pass({ argv: ["go", "test", "./..."] });
  for (const command of [gobra.commands.prove(midUnit), gobra.ci.steps[0]!.run]) {
    const output = await pass(command);
    assert.match(output, /spot +.*spotEqual verified/);
    assert.match(output, /refuted +.*mid_refute_wrong\.go/);
    assert.match(output, /trust account: justified/);
  }
});
