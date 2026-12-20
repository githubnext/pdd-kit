import "./support/setup.ts";
import assert from "node:assert/strict";
import { mkdir, readFile, rename, rm, symlink, writeFile } from "node:fs/promises";
import { dirname, join } from "node:path";
import { test, type TestContext } from "node:test";

import { gobraPin, gobraZ3Pin } from "../src/backends/gobra-kit/pin-data.ts";
import { scanGoTopLevelFuncs } from "../src/backends/gobra/declarations.ts";
import { mutationJudged } from "../src/backends/gobra/report.ts";
import { parseGobraStats, type GobraMemberStat } from "../src/backends/gobra/stats.ts";
import { gobraTrust, type GobraGateRun } from "../src/backends/gobra/trust.ts";
import { trustGateScript } from "../src/backends/trust-kit/file.ts";
import { servesBackend } from "../src/backends/trust-kit/gate-file-rules.ts";
import { trustGate } from "../src/backends/trust-kit/main.ts";
import { matchTrusted, readSourceText } from "../src/backends/trust-kit/sites.ts";
import { callReaches } from "../src/plans/contract-name-rules.ts";
import { commandProgram, spawnProgramSync } from "../src/program-launch.ts";
import { sourceCovers } from "../src/progress/step-rules.ts";
import { temporary } from "./support/hermetic.ts";

async function makeGoProject(t: TestContext, files: Record<string, string>): Promise<string> {
  const root = temporary("pdd-kit-gobra-trust-");
  t.after(() => rm(root, { recursive: true, force: true }));
  for (const [rel, text] of Object.entries(files)) {
    const abs = join(root, rel);
    await mkdir(dirname(abs), { recursive: true });
    await writeFile(abs, text, "utf8");
  }
  return root;
}

function verifiedMember(name: string, opts: Partial<GobraMemberStat> = {}): GobraMemberStat {
  const args = name === "SafeMidpoint" ? "(int, int)" : "()";
  const checked = !opts.trusted && !opts.abstract;
  return {
    id: `.. - arith.${name}${args}`,
    pkgId: ".. - arith",
    pkg: "arith",
    name: `arith.${name}`,
    args,
    nodeType: "FunctionDeclaration",
    trusted: false,
    abstract: false,
    viperMembers: [
      {
        name: `${name}_F`,
        taskName: ".. - arith",
        time: 50,
        nodeType: "Method",
        success: true,
        cached: false,
        fromImport: false,
        hasBody: checked,
        verified: checked,
      },
    ],
    dependencies: [],
    ...opts,
  };
}

test("Gobra stats reject malformed records and duplicate identities rather than granting partial evidence", () => {
  const member = verifiedMember("SafeMidpoint");
  const viper = member.viperMembers[0]!;
  for (const bad of [
    null,
    { ...member, trusted: "false" },
    { ...member, nodeType: "UnknownDeclaration" },
    { ...member, viperMembers: [{ ...viper, success: "false" }] },
    { ...member, viperMembers: [{ ...viper, fromImport: undefined }] },
    { ...member, viperMembers: [viper, viper] },
    { ...member, dependencies: [false] },
    { ...member, dependencies: [".. - arith.Missing()"] },
  ]) {
    assert.throws(() => parseGobraStats(JSON.stringify([bad])), /stats\.json/);
  }
  assert.throws(() => parseGobraStats(JSON.stringify([member, member])), /stats\.json/);
  assert.throws(() => parseGobraStats(JSON.stringify([member, verifiedMember("Other", { viperMembers: [viper] })])), /stats\.json/);
});

const cleanArithGo = [
  "package arith",
  "",
  "//@ requires 0 <= lo && lo <= hi",
  "//@ ensures lo <= res && res <= hi",
  "func SafeMidpoint(lo, hi int) (res int) {",
  "\treturn lo + (hi-lo)/2",
  "}",
  "",
].join("\n");

const cleanSpotsGo = [
  "package arith",
  "",
  "// pdd_spot: SafeMidpoint(4, 10) returns 7.",
  "//@ ensures res == 7",
  "func SpotSafeMidpoint() (res int) {",
  "\treturn SafeMidpoint(4, 10)",
  "}",
  "",
].join("\n");

const cleanRefuteGo = [
  "//go:build pdd_refute_wrong_mid",
  "",
  "package arith",
  "",
  "//@ ensures res == 999",
  "func RefuteWrongMid() (res int) {",
  "\treturn SafeMidpoint(4, 10)",
  "}",
  "",
].join("\n");

const revision = `Gobra 0.1.0-SNAPSHOT (${gobraPin.commit}@HEAD)\n`;
const solver = `Z3 version ${gobraZ3Pin.version} - 64 bit\n`;
const tools = { java: "/fake/java", jar: "/fake/gobra.jar", z3: "/fake/z3" };

function packageInit(count: number): GobraMemberStat {
  const member = verifiedMember(".. - arith_package_init");
  return {
    ...member, nodeType: "Package", args: "", id: ".. - arith... - arith_package_init",
    viperMembers: Array.from({ length: count }, (_, index) => ({ ...member.viperMembers[0]!, name: `$INIT_eb3e867f_${index}` })),
  };
}

type FixtureOptions = {
  listing?: object;
  initCount?: number;
  code?: number;
  output?: string;
  goarch?: string;
  solver?: string;
  revision?: string;
  failGo?: string;
  refute?: { members?: unknown[]; code: number | null; output: string };
  signal?: AbortSignal;
  onRun?: (argv: readonly string[], cwd: string, original: string) => void;
};

async function checkPackage(t: TestContext, files: Record<string, string>, members: unknown[], options: FixtureOptions = {}) {
  const root = await makeGoProject(t, { "go.mod": "module example.com/demo\n\ngo 1.22\n", ...files });
  const names = Object.keys(files);
  const run: GobraGateRun = async (argv, cwd) => {
    await options.onRun?.(argv, cwd, root);
    if (argv[0] === tools.z3) return { code: 0, stdout: options.solver ?? solver, stderr: "" };
    if (argv[0] === "go") {
      const listing = {
        Name: "arith", Dir: cwd, ImportPath: "example.com/demo",
        GoFiles: names.filter(name => name.endsWith(".go") && !name.endsWith("_test.go") && !name.includes("_refute_")),
        TestGoFiles: names.filter(name => name.endsWith("_test.go")),
        IgnoredGoFiles: names.filter(name => name.includes("_refute_")),
        ...options.listing,
      };
      if (argv[1] === options.failGo) return { code: 1, stdout: "", stderr: "Go failed" };
      return { code: 0, stdout: argv[1] === "list" ? JSON.stringify(listing) : argv[1] === "env" ? options.goarch ?? "amd64\n" : "", stderr: "" };
    }
    const statsDir = argv[argv.indexOf("--gobraDirectory") + 1]!;
    const refute = argv.some(file => file.includes("_refute_")) ? options.refute : undefined;
    const stats = refute ? refute.members : members;
    const count = options.initCount ?? argv.slice(argv.indexOf("-i") + 1).length;
    if (stats) await writeFile(join(statsDir, "stats.json"), JSON.stringify(count ? [...stats, packageInit(count)] : stats));
    return { code: refute ? refute.code : options.code ?? 0, stdout: (options.revision ?? revision) + (refute?.output ?? options.output ?? "Gobra found 0 errors.\n"), stderr: "" };
  };
  return gobraTrust({ root, files: [join(root, names[0]!)], run, tools, signal: options.signal });
}

test("a mutation needs a complete Gobra report and a checked local body with the corresponding result", () => {
  const member = verifiedMember("F");
  const output = revision + "Gobra found 0 errors.\n";
  const run = { output, exitCode: 0, stats: [member] };
  assert.equal(mutationJudged(run, []), true);
  const lines: string[] = [];
  assert.equal(mutationJudged({ ...run, output: output + "unread line\n" }, lines), false);
  assert.match(lines.join("\n"), /UNREAD.*unread line/);
  assert.equal(mutationJudged({ ...run, stats: [] }, []), false);
  assert.equal(mutationJudged({ ...run, exitCode: 1 }, []), false);
  assert.equal(mutationJudged({ ...run, output: revision + "Gobra found 1 error.", exitCode: 1 }, []), false);
});

test("verification and the Go build use the same snapshot and reject a concurrent save", async t => {
  const checked: string[] = [];
  let snapshot = "";
  const result = await checkPackage(t, { "arith.go": cleanArithGo }, [verifiedMember("SafeMidpoint")], {
    async onRun(argv, cwd, original) {
      if (argv[0] === tools.java) {
        snapshot = cwd;
        assert.notEqual(cwd, original);
        assert.ok(argv.includes(join(cwd, "arith.go")));
        await writeFile(join(original, "arith.go"), "package arith\n");
      }
      if (argv[0] === tools.java || argv[1] === "build") {
        assert.equal(cwd, snapshot);
        checked.push(await readFile(join(cwd, "arith.go"), "utf8"));
      }
    },
  });
  assert.deepEqual(checked, [cleanArithGo, cleanArithGo]);
  assert.equal(result.ok, false);
  assert.match(result.text, /arith\.go changed during verification/);
  assert.doesNotMatch(result.text, /trust account: justified/);
  await assert.rejects(readFile(join(snapshot, "arith.go")), { code: "ENOENT" });
});

test("the final Go comparison refuses a parent replaced by a link even when all bytes match", async t => {
  let swapped = false;
  const result = await checkPackage(t, { "pkg/arith.go": cleanArithGo }, [verifiedMember("SafeMidpoint")], {
    listing: { GoFiles: ["arith.go"] },
    async onRun(argv, _cwd, original) {
      if (argv[0] !== tools.java) return;
      const dir = join(original, "pkg");
      const moved = join(original, "moved");
      await rename(dir, moved);
      await symlink(moved, dir, "junction");
      swapped = true;
    },
  });
  assert.ok(swapped);
  assert.equal(result.ok, false);
  assert.match(result.text, /not a regular directory/);
  assert.doesNotMatch(result.text, /trust account: justified/);
});

test("a changed Go module, new sibling or cancellation cannot earn proof credit", async t => {
  for (const change of ["go.mod", "new.go", "cancel"]) {
    const controller = new AbortController();
    const result = await checkPackage(t, { "arith.go": cleanArithGo }, [verifiedMember("SafeMidpoint")], {
      signal: controller.signal,
      async onRun(argv, _cwd, original) {
        if (argv[1] !== "build") return;
        if (change === "cancel") controller.abort();
        else await writeFile(join(original, change), "changed\n");
      },
    });
    assert.equal(result.ok, false, change);
    assert.doesNotMatch(result.text, /trust account: justified/);
    assert.match(result.text, change === "cancel" ? /abort/i : /changed during verification/);
  }
});

test("the gate requires the pinned Gobra revision and the complete Z3 version", async t => {
  for (const change of [{ revision: "" }, { revision: revision.replace(gobraPin.commit, "0".repeat(40)) }, { solver: solver.replace("version ", "version 1") }]) {
    const result = await checkPackage(t, { "arith.go": cleanArithGo }, [verifiedMember("SafeMidpoint")], change);
    assert.equal(result.ok, false, result.text);
    assert.match(result.text, /pinned Gobra revision|expected Z3/);
  }
});

test("only a successfully verified local body is proof of a Go declaration", async t => {
  const member = verifiedMember("SafeMidpoint");
  const body = member.viperMembers[0]!;
  const files = { "arith.go": cleanArithGo };
  const clean = await checkPackage(t, files, [member]);
  assert.equal(clean.ok, true, clean.text);
  for (const changes of [{ fromImport: true }, { hasBody: false }, { verified: false }, { success: false }, { taskName: ".. - other" }, { nodeType: "Predicate" }]) {
    const result = await checkPackage(t, files, [{ ...member, viperMembers: [{ ...body, ...changes }] }]);
    assert.equal(result.ok, false, JSON.stringify(changes));
    assert.doesNotMatch(result.text, /^verified\s+.*SafeMidpoint/m);
  }
});

test("Gobra proof credit requires one clean completion record, not just an exit status or a partial report", async t => {
  const files = { "arith.go": cleanArithGo };
  const members = [verifiedMember("SafeMidpoint")];
  const output = "19:45:46.040 [thread-55] INFO viper.gobra.Gobra - Gobra found 0 errors.\n";
  const clean = await checkPackage(t, files, members, { output });
  assert.equal(clean.ok, true, clean.text);
  for (const changes of [{ output: "" }, { output: output + output }, { output: "unexpected failure\n" + output }, { output: "not Gobra found 0 errors.\n" }, { output, code: 1 }]) {
    const refused = await checkPackage(t, files, members, changes);
    assert.equal(refused.ok, false, refused.text);
    assert.doesNotMatch(refused.text, /^verified /m);
  }
  const malformed = await checkPackage(t, files, [null]);
  assert.equal(malformed.ok, false);
  assert.match(malformed.text, /UNREAD.*stats\.json/);
});

test("each source needs package initialization evidence, including inlined init functions and spec siblings", async t => {
  const files = { "arith.go": "package arith\nfunc init() {}\n", "types.gobra": "package arith\ntype Distance struct { Value int }\n" };
  const valid = await checkPackage(t, files, []);
  assert.equal(valid.ok, true, valid.text);
  for (const initCount of [0, 1, 3]) {
    const missing = await checkPackage(t, files, [], { initCount });
    assert.equal(missing.ok, false, missing.text);
    assert.match(missing.text, /UNPROVEN.*package-init/);
  }
  const empty = await checkPackage(t, { "arith.go": "package arith\n" }, [], { initCount: 0 });
  assert.equal(empty.ok, false);
});

test("the trust account matches the declaration, not a count, same-named interface signature or unreported ghost", async t => {
  const files = { "arith.go": [
    "package arith",
    "// TRUSTED: platform clock",
    "//@ trusted",
    "func Now() int { return 0 }",
    "func Other() int { return 1 }",
  ].join("\n") };
  const now = verifiedMember("Now");
  const other = verifiedMember("Other");
  const trusted = { trusted: true, abstract: true };
  const valid = await checkPackage(t, files, [{ ...now, ...trusted }, other]);
  assert.equal(valid.ok, true, valid.text);
  const swapped = await checkPackage(t, files, [now, { ...other, ...trusted }]);
  assert.equal(swapped.ok, false, swapped.text);
  const signature = await checkPackage(t, files, [{ ...now, ...trusted }, { ...other, nodeType: "MethodSignature" }]);
  assert.equal(signature.ok, false, signature.text);
  assert.match(signature.text, /UNPROVEN.*Other/);
  const ghost = await checkPackage(t, { "arith.go": cleanArithGo + "//@ ghost pure func Double(x int) int { return x + x }\n" }, [verifiedMember("SafeMidpoint")]);
  assert.equal(ghost.ok, false);
  assert.match(ghost.text, /UNPROVEN.*Double/);
});

test("Go lexical masking handles raw strings with trailing backslashes, rune literals, and TRUSTED comment blocks", () => {
  const source = readSourceText("/r/sample.go", [
    "package sample",
    "",
    "// TRUSTED: justified through contract block",
    "//@ requires x >= 0",
    "//@ trusted",
    "func One(x int) int { return x }",
    "",
    "const rawSlash = `\\` // TRUSTED: after raw string",
    "const rawFake = `line1",
    "// TRUSTED: inside multiline raw string`",
    "const runeQuote = '\"' // TRUSTED: after rune quote",
    "func Two() int { return 0 }",
    "",
    "// TRUSTED: separated by blank line",
    "",
    "func Three() int { return 0 }",
  ].join("\n"), "go");

  assert.ok(source.comments.some(c => c.line === 8 && c.text.includes("after raw string")));
  assert.ok(!source.comments.some(c => c.line === 10));
  assert.ok(source.comments.some(c => c.line === 11 && c.text.includes("after rune quote")));

  const account = matchTrusted(
    [
      { label: "One", source, anchors: [6, 5] },
      { label: "Three", source, anchors: [16] },
    ],
    [source],
    () => true,
    "/r",
  );
  assert.ok(account.lines.some(l => l.startsWith("justified") && l.includes("One")));
  assert.ok(account.lines.some(l => l.startsWith("MISSING") && l.includes("Three")));
  assert.ok(account.lines.some(l => l.startsWith("STRAY") && l.includes("sample.go:14")));
});

test("scanGoTopLevelFuncs distinguishes concrete funcs, methods, bodyless interface{} decls, and ignores type/var func literals", () => {
  const src = readSourceText("/r/decls.go", [
    "package decls",
    "type S struct{}",
    "type Callback func(x int) int",
    "var fn = func(x int) int { return x }",
    "type I interface { Ignored(x int) int }",
    "func Bodyless(x int) int",
    "func BodylessAny() interface{}",
    "func (s *S) Method(x int) int {",
    "\treturn x",
    "}",
    "func MultiLine(",
    "\tx int,",
    ") int {",
    "\treturn x",
    "}",
  ].join("\n"), "go");
  assert.deepEqual(scanGoTopLevelFuncs(src.code), [
    { pkg: "decls", receiver: "", name: "Bodyless", line: 6, bodyless: true },
    { pkg: "decls", receiver: "", name: "BodylessAny", line: 7, bodyless: true },
    { pkg: "decls", receiver: "*S", name: "Method", line: 8, bodyless: false },
    { pkg: "decls", receiver: "", name: "MultiLine", line: 11, bodyless: false },
  ]);
});

test("Gobra matches exemptions by declaration and requires one justification per assumption", async t => {
  const source = [
    "package arith",
    "// TRUSTED: wraps platform monotonic clock",
    "//@ ensures res >= 0",
    "//@ trusted",
    "func Now() (res int) { return 0 }",
    "// TRUSTED: external implementation",
    "func AsmStub() int",
    "// TRUSTED: algebraic identity for external stub",
    "/*@ type D domain { axiom { true } } @*/",
  ].join("\n");
  const members = [verifiedMember("Now", { trusted: true, abstract: true }), verifiedMember("AsmStub", { abstract: true })];
  const valid = await checkPackage(t, { "arith.go": source }, members);
  assert.equal(valid.ok, true, valid.text);
  for (const bad of [source.replace("axiom { true }", "axiom { true }; axiom { false }"), source.replace("// TRUSTED: external implementation", ""), source.replace("// TRUSTED: wraps platform monotonic clock", "")]) {
    const result = await checkPackage(t, { "arith.go": bad }, members);
    assert.equal(result.ok, false);
    assert.match(result.text, /MISSING/);
  }
  const unmatched = await checkPackage(t, { "arith.go": source }, [...members, verifiedMember("SneakyAbstract", { abstract: true })]);
  assert.equal(unmatched.ok, false);
  assert.match(unmatched.text, /MISSING.*SneakyAbstract/);
});

test("Go methods and Unicode declarations need their own evidence, even on split lines", async t => {
  const source = "package arith\ntype A struct{}\ntype B struct{}\nfunc (a *A) Check() int { return 1 }\nfunc (b *B) Check() int { return 2 }\nfunc\nΔ() int { return 0 }\n";
  const a = verifiedMember("*A.Check", { nodeType: "MethodDeclaration" });
  const b = verifiedMember("*B.Check", { nodeType: "MethodDeclaration" });
  const missing = await checkPackage(t, { "arith.go": source }, [a]);
  assert.equal(missing.ok, false);
  assert.match(missing.text, /UNPROVEN.*\*B\.Check/);
  assert.match(missing.text, /UNPROVEN.*Δ/);
  const complete = await checkPackage(t, { "arith.go": source }, [a, b, verifiedMember("Δ")]);
  assert.equal(complete.ok, true, complete.text);
});

test("the trust gate rejects source hazards before starting the verifier", async t => {
  for (const snippet of ["// ##(--noVerify)", "//@ assume false", "//@ inhale false", "//@ outline ( return 0 )", "var x float64", "//@ #backend[foo(1)]", 'import ("unsafe")', 'import `unsafe`']) {
    const result = await checkPackage(t, { "arith.go": `package arith\n${snippet}\n// TRUSTED: nope\nfunc A() int { return 0 }\n` }, [], { onRun: () => assert.fail(snippet) });
    assert.equal(result.ok, false);
    assert.match(result.text, /UNSOUND/);
  }
  const spec = await checkPackage(t, { "gobra_specs.gobra": "package arith\ntype D domain { axiom { false } }\nfunc Bad() { assume false }\n" }, []);
  assert.equal(spec.ok, false);
  assert.match(spec.text, /UNSOUND.*assume/);
  assert.match(spec.text, /MISSING.*axiom/);
});

test("a positive SPOT is one concrete Go function under its marker in the package SPOT file", async t => {
  const arith = verifiedMember("SafeMidpoint");
  const spot = verifiedMember("SpotSafeMidpoint");
  const files = { "arith.go": cleanArithGo, "arith_spots_test.go": cleanSpotsGo };
  const clean = await checkPackage(t, files, [arith, spot]);
  assert.equal(clean.ok, true, clean.text);
  assert.match(clean.text, /^spot\s+arith_spots_test\.go:5\s+SpotSafeMidpoint verified$/m);
  for (const text of [
    cleanSpotsGo.replace("// pdd_spot", "// example"),
    cleanSpotsGo.replace("//@ ensures res == 7", "// ensures res == 7"),
    cleanSpotsGo.replace("//@ ensures res == 7", "//@ requires true"),
    cleanSpotsGo.replace("//@ ensures", "//@ requires false\n//@ ensures"),
    cleanSpotsGo.replace("//@ ensures", "\n//@ ensures"),
    cleanSpotsGo.replace("// pdd_spot", "// pdd_spot\n// pdd_spot"),
    cleanSpotsGo + "// pdd_spot\n",
    "package arith\n// pdd_spot\n/*@ ghost ensures true; func SpotSafeMidpoint() {} @*/ var x int\n",
  ]) {
    const result = await checkPackage(t, { ...files, "arith_spots_test.go": text }, [arith, spot]);
    assert.equal(result.ok, false, text);
    assert.match(result.text, /SPOT/);
  }
  const assertion = cleanSpotsGo.replace("//@ ensures res == 7", "// boundary case").replace("return SafeMidpoint(4, 10)", "res = SafeMidpoint(4, 10)\n\t//@ assert res == 7\n\treturn");
  const asserted = await checkPackage(t, { ...files, "arith_spots_test.go": assertion }, [arith, spot]);
  assert.equal(asserted.ok, true, asserted.text);
  const misplaced = await checkPackage(t, { "arith.go": cleanArithGo, "other.go": cleanSpotsGo }, [arith, spot]);
  assert.equal(misplaced.ok, false);
  const trusted = await checkPackage(t, { ...files, "arith_spots_test.go": cleanSpotsGo.replace("//@ ensures", "// TRUSTED: stub\n//@ trusted\n//@ ensures") }, [arith, { ...spot, trusted: true, abstract: true }]);
  assert.equal(trusted.ok, false);
  assert.doesNotMatch(trusted.text, /^spot\s/m);
});

test("only an isolated, attributed failure of the refutation's own checked body earns credit", async t => {
  const name = "arith_refute_wrong_mid.go";
  const files = { "arith.go": cleanArithGo, "arith_refute_wrong_mid.go": cleanRefuteGo };
  const main = verifiedMember("SafeMidpoint");
  const refute = verifiedMember("RefuteWrongMid");
  const body = { ...refute.viperMembers[0]!, success: false };
  const failed = { ...refute, viperMembers: [body] };
  const output = `Error at: <${name}:5:13> Postcondition might not hold.\nAssertion res == 999 might not hold.\nGobra found 1 error.\n`;
  const rejected = { members: [main, failed], code: 1, output };
  const valid = await checkPackage(t, files, [main], { refute: rejected });
  assert.equal(valid.ok, true, valid.text);
  assert.match(valid.text, /^refuted\s+arith_refute_wrong_mid.go/m);
  for (const changes of [
    { code: 0 }, { code: null }, { code: 2 }, { members: undefined }, { members: [null] },
    { output: "Syntax error: unexpected token\n" },
    { output: output.replace(name, "arith.go") },
    { output: output.replace(":5:13>", ":3:13>") },
    { output: output.replace("Postcondition might not hold", "Expression may cause integer overflow") },
    { output: output.replace("Assertion res == 999 might not hold.", "Permission to x might not suffice.") },
    { output: output + "Exception: prover failed\n" },
    { members: [main, refute] },
    { members: [main, { ...failed, trusted: true }] },
    { members: [main, { ...failed, abstract: true }] },
    { members: [main, { ...failed, nodeType: "MethodSignature" }] },
    { members: [main, { ...failed, viperMembers: [{ ...body, fromImport: true }] }] },
    { members: [main, { ...failed, viperMembers: [{ ...body, verified: false }] }] },
    { members: [main, { ...failed, viperMembers: [{ ...body, hasBody: false }] }] },
    { members: [{ ...main, viperMembers: [{ ...main.viperMembers[0]!, success: false }] }, failed] },
  ]) {
    const result = await checkPackage(t, files, [main], { refute: { ...rejected, ...changes } });
    assert.equal(result.ok, false, JSON.stringify(changes));
    assert.doesNotMatch(result.text, /^refuted\s/m);
  }
  for (const text of [
    cleanRefuteGo.replace("pdd_refute_wrong_mid", "pdd_refute_other"),
    cleanRefuteGo.replace("//go:build pdd_refute_wrong_mid\n\npackage arith", "package arith\n\n//go:build pdd_refute_wrong_mid"),
    cleanRefuteGo.replace("pdd_refute_wrong_mid", "pdd_refute_wrong_mid || linux"),
    "//go:build pdd_refute_wrong_mid\n\npackage arith\n",
    cleanRefuteGo + "func Extra() {}\n",
    cleanRefuteGo.replace("//@ ensures", "//@ trusted\n//@ ensures"),
    cleanRefuteGo.replace("//@ ensures", "//@ assume false\n//@ ensures"),
  ]) {
    const result = await checkPackage(t, { ...files, "arith_refute_wrong_mid.go": text }, [main], { refute: rejected });
    assert.equal(result.ok, false, text);
    assert.doesNotMatch(result.text, /^refuted\s/m);
  }
});

test("stock Go must build the same production sources and compile the same SPOTs, not ordinary tests as proof inputs", async t => {
  const files = { "arith.go": cleanArithGo, "arith_spots_test.go": cleanSpotsGo, "client_test.go": "package arith\n" };
  const members = [verifiedMember("SafeMidpoint"), verifiedMember("SpotSafeMidpoint")];
  const commands: (readonly string[])[] = [];
  const valid = await checkPackage(t, files, members, { onRun: argv => commands.push(argv) });
  assert.equal(valid.ok, true, valid.text);
  assert.match(valid.text, /^built\s/m);
  assert.ok(commands.some(argv => argv[1] === "build" && argv.includes("-o")));
  assert.ok(commands.some(argv => argv[1] === "test" && argv.includes("-c")));
  assert.ok(commands.every(argv => !argv.some(value => value.endsWith("client_test.go"))));
  for (const listing of [
    { GoFiles: ["other.go"] }, { GoFiles: ["arith.go", "extra.go"] }, { Name: "elsewhere" }, { Dir: "/elsewhere" },
    { Incomplete: true }, { Error: {} }, { IgnoredGoFiles: [null] }, { TestGoFiles: ["client_test.go"] },
    { TestGoFiles: ["arith_spots_test.go", "extra_spots_test.go"] }, { CgoFiles: ["c.go"] }, { Imports: ["unsafe"] },
  ]) {
    const drift = await checkPackage(t, files, members, { listing });
    assert.equal(drift.ok, false, JSON.stringify(listing));
    assert.match(drift.text, /DRIFT|UNREAD|UNSOUND/);
    assert.doesNotMatch(drift.text, /^built\s/m);
  }
  for (const failGo of ["list", "build", "test"]) {
    const failure = await checkPackage(t, files, members, { failGo });
    assert.equal(failure.ok, false);
    assert.match(failure.text, /DRIFT.*Go failed/);
  }
  const noisy = await checkPackage(t, files, members, { goarch: "amd64\nunknown" });
  assert.equal(noisy.ok, false);
  assert.match(noisy.text, /UNREAD.*GOARCH/);
  const narrow = await checkPackage(t, files, members, { goarch: "386" });
  assert.equal(narrow.ok, false);
  assert.match(narrow.text, /64-bit/);
  const noGo = await checkPackage(t, { "arith.gobra": "package arith\nfunc A() {}\n" }, [verifiedMember("A")]);
  assert.equal(noGo.ok, false);
  assert.match(noGo.text, /production/);
});

test("a same-named declaration in a different directory cannot supply evidence for its sibling", async t => {
  const root = await makeGoProject(t, { "left/a.go": cleanArithGo, "right/a.go": cleanArithGo });
  const run: GobraGateRun = async (argv, cwd, env) => {
    assert.equal(env?.LC_ALL, argv[0] === tools.java ? "C.UTF-8" : "C");
    if (argv[0] === tools.z3) return { code: 0, stdout: solver, stderr: "" };
    if (argv[0] === "go") {
      return { code: 0, stdout: argv[1] === "env" ? "amd64" : JSON.stringify({ Name: "arith", Dir: cwd, GoFiles: ["a.go"] }), stderr: "" };
    }
    const members = argv.includes(join(cwd, "left/a.go")) ? [verifiedMember("SafeMidpoint")] : [];
    await writeFile(join(argv[argv.indexOf("--gobraDirectory") + 1]!, "stats.json"), JSON.stringify([...members, packageInit(1)]));
    return { code: 0, stdout: revision + "Gobra found 0 errors.", stderr: "" };
  };
  const result = await gobraTrust({ root, files: ["left/a.go", "right/a.go"], run, tools });
  assert.equal(result.ok, false);
  assert.match(result.text, /UNPROVEN.*right\/a\.go.*SafeMidpoint/);
  assert.doesNotMatch(result.text, /UNPROVEN.*left\/a\.go/);
});

test("trustGate CLI refuses evidence overrides and produces a standalone gate", async t => {
  const help = await trustGate(["gobra", "--help"], "");
  assert.equal(help.exitCode, 0);
  assert.match(help.text, /trust-gate\.mjs gobra/);
  assert.doesNotMatch(help.text, /--no-build|--no-refute|--stats|--log/);

  assert.equal((await trustGate(["gobra", "--no-build", "a.go"], "")).exitCode, 2);
  assert.equal((await trustGate(["gobra", "--no-refute", "a.go"], "")).exitCode, 2);
  assert.equal((await trustGate(["gobra", "--stats", "stats.json", "a.go"], "")).exitCode, 2);
  assert.equal((await trustGate(["gobra", "--log", "gobra.log", "a.go"], "")).exitCode, 2);
  const root = await makeGoProject(t, { "arith.go": cleanArithGo });
  const scriptPath = join(root, "trust-gate.mjs");
  const script = await trustGateScript(new Set(["gobra"]));
  await writeFile(scriptPath, script, "utf8");

  assert.equal(servesBackend(script, "gobra"), true);
  assert.equal(servesBackend("trustGateModule", "gobra"), false);
  assert.equal(sourceCovers("gobra", "pkg/arith.go", false, "pkg/arith", "pkg/arith.go", "", ""), true);
  assert.equal(sourceCovers("gobra", "pkg/gobra_specs.gobra", false, "pkg/gobra_specs", "pkg/gobra_specs.gobra", "", ""), true);
  assert.equal(sourceCovers("gobra", "pkg/arith.ts", false, "pkg/arith", "pkg/arith.ts", "", ""), false);
  assert.equal(callReaches("go", true, "c", true), true);
  assert.equal(callReaches("go", false, "", true), false);
  assert.equal(callReaches("go", false, "", false), true);

  const run = spawnProgramSync(commandProgram(process.execPath, root)!, [scriptPath, "gobra", "--help"], { cwd: root, encoding: "utf8" });
  assert.equal(run.status, 0, run.stderr);
  assert.match(run.stdout, /trust-gate\.mjs gobra/);
});
