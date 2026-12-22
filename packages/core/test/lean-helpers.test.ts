import "./support/setup.ts";
import assert from "node:assert/strict";
import { createHash } from "node:crypto";
import { chmod, copyFile, mkdir, readdir, readFile, symlink, writeFile } from "node:fs/promises";
import { join, resolve } from "node:path";
import { test } from "node:test";

import { leanAuditProgram } from "../src/backends/lean-kit/audit.ts";
import { auditRequests } from "../src/backends/lean-kit/audit-batch.ts";
import { elanLeanInstalled } from "../src/backends/lean-kit/elan.ts";
import { installLeanHelpers, leanHelperTool, removeOtherLeanHelperBuilds } from "../src/backends/lean-kit/helper-build.ts";
import { markLine } from "../src/backends/tool-mark.ts";
import { leanCommandsSource, leanHelperFolder, leanHelperLakefile, leanHelperPin, leanHelperPlatform, leanHelperProgram, leanHelpers, leanHelperVersion, nativeProgramDigest } from "../src/backends/lean-kit/helpers.ts";
import { processFailure, runProcess } from "../src/workflows/lib/processes.ts";
import { setVariables, temporary } from "./support/hermetic.ts";
import { personalHomes } from "./support/setup.ts";

const sha256 = (bytes: string | Uint8Array) => createHash("sha256").update(bytes).digest("hex");
const lean = { lake: "/toolchain/bin/lake", lean: "/toolchain/bin/lean" };
const pinned = leanHelperPin.binaries[leanHelperPlatform()];

/**
 * The parity corpus with the real pinned Lean: the native programs pdd-kit builds print the same bytes on stdout and
 * stderr, and exit with the same code, as `lean --run` of their sources, on a project and proof files made to reach
 * each of their answers and refusals. It builds them as the LemmaScript install does, in a tools folder of its own.
 * Set PDD_KIT_REAL_LEAN=1 with Lean 4.34.0 in the Elan home; it takes about a minute.
 */
const realLean = process.env.PDD_KIT_REAL_LEAN === "1" ? await elanLeanInstalled({ ...process.env, ELAN_HOME: personalHomes.elan }) : undefined;
const skipReal = realLean === undefined ? "set PDD_KIT_REAL_LEAN=1 to compare the native programs with lean --run on the pinned Lean"
  : "problem" in realLean ? realLean.problem
  : pinned === undefined ? `pdd-kit pins no native build for ${leanHelperPlatform()}`
  : false;

test("the pins name the very sources the native programs are built from, so a change to either program or to their Lake configuration comes with new pins", async () => {
  assert.deepEqual(leanHelperPin.sources, {
    lakefile: sha256(leanHelperLakefile),
    PddKitAudit: sha256(await readFile(leanAuditProgram)),
    PddKitCommands: sha256(leanCommandsSource),
  }, "run node packages/core/scripts/lean-helpers.ts pins and copy what it prints into leanHelperPin in src/backends/lean-kit/helpers.ts");
  assert.match(leanCommandsSource, /initSearchPath \(← findSysroot\)\n {2}unsafe enableInitializersExecution/, "the reader sets Lean's search path itself, as lean --run does before it runs a program, so its native build finds the toolchain's modules");
});

test("a native program is read whole as the file at its name: a byte changed gives another SHA-256, and a link, a file that can't run or none at all has none", async () => {
  const dir = temporary("pdd-kit-lean-helper-");
  const program = join(dir, "PddKitAudit");
  const bytes = Buffer.from("#!/bin/sh\necho audit\n");
  await writeFile(program, bytes, { mode: 0o755 });
  assert.deepEqual(await nativeProgramDigest(program), { digest: sha256(bytes) });
  const flipped = Buffer.from(bytes);
  flipped[12] = flipped[12]! ^ 1;
  await writeFile(program, flipped);
  assert.deepEqual(await nativeProgramDigest(program), { digest: sha256(flipped) });
  await writeFile(program, bytes);
  if (process.platform !== "win32") {
    await chmod(program, 0o644);
    assert.deepEqual(await nativeProgramDigest(program), { problem: `${program} isn't executable` });
    // Others may run it, but not its owner, who runs the gate.
    if (process.getuid?.() !== 0) {
      await chmod(program, 0o655);
      assert.deepEqual(await nativeProgramDigest(program), { problem: `${program} isn't executable` });
    }
    await chmod(program, 0o755);
  }
  const linked = join(dir, "linked");
  await symlink(program, linked);
  assert.ok("problem" in await nativeProgramDigest(linked), "a link to the program is no program pdd-kit built");
  assert.deepEqual(await nativeProgramDigest(join(dir, "missing")), { problem: `no native build is installed at ${join(dir, "missing")}` });
});

test("the native programs build with the pinned toolchain's environment alone: a variable it leaves out, such as a compiler Lake would take, is masked over pdd-kit's own", t => {
  setVariables(t, { LEAN_CC: "/elsewhere/cc", LAKE_HOME: "/elsewhere/lake" });
  const tool = leanHelperTool({ lake: lean.lake, env: { PATH: "/toolchain/bin", LEAN_SYSROOT: "/toolchain" } }, {});
  // As the install runs each command: the tool's environment over the process's.
  const merged = { ...process.env, ...tool.env?.("/staging") };
  assert.equal(merged.LEAN_CC, undefined);
  assert.equal(merged.LAKE_HOME, undefined);
  assert.deepEqual(Object.entries(merged).filter(([, value]) => value !== undefined), [["PATH", "/toolchain/bin"], ["LEAN_SYSROOT", "/toolchain"]]);
});

test("an install removes the native builds an earlier one left for another toolchain or source, only folders that hold PDD Kit's own mark for them, never through a link", async t => {
  const tools = temporary("pdd-kit-lean-helper-tools-");
  setVariables(t, { PDD_KIT_TOOLS_HOME: tools });
  const home = join(tools, "lean-helpers");
  const folder = async (name: string, mark: string | "link" | undefined) => {
    await mkdir(join(home, name, "bin"), { recursive: true });
    await writeFile(join(home, name, "bin", "PddKitAudit"), "built");
    const file = join(home, name, ".pdd-kit-tool.json");
    if (mark === "link") {
      const elsewhere = join(temporary("pdd-kit-lean-helper-mark-"), ".pdd-kit-tool.json");
      await writeFile(elsewhere, markLine("lean-helpers", name, "4e5f"));
      await symlink(elsewhere, file);
    } else if (mark !== undefined) await writeFile(file, mark);
  };
  await folder("4.33.0-0123456789abcdef", markLine("lean-helpers", "4.33.0-0123456789abcdef", "4e5f"));
  await folder(leanHelperVersion, markLine("lean-helpers", leanHelperVersion, "4e5f"));
  await folder("4.32.0-fedcba9876543210", "link");
  await folder("4.31.0-00112233445566aa", undefined);
  await folder("4.30.0-aabbccddeeff0011", markLine("lean-helpers", "4.29.0-aabbccddeeff0011", "4e5f"));
  await folder("someone's", markLine("lean-helpers", "someone's", "4e5f"));
  await removeOtherLeanHelperBuilds();
  assert.deepEqual((await readdir(home)).sort(), ["4.30.0-aabbccddeeff0011", "4.31.0-00112233445566aa", "4.32.0-fedcba9876543210", leanHelperVersion, "someone's"].sort());
});

test("without a native build of its source, each program runs through Lean's interpreter, decided before it runs, and says why", async () => {
  const tools = temporary("pdd-kit-lean-helper-tools-");
  const env = { ...process.env, PDD_KIT_TOOLS_HOME: tools };
  const missing = await leanHelpers(env).command("PddKitAudit", lean, leanAuditProgram, ["«a.def»", "«a.proof»"]);
  assert.deepEqual(missing.argv, [lean.lake, "env", lean.lean, "--run", leanAuditProgram, "«a.def»", "«a.proof»"]);
  assert.equal(missing.native, false);
  if (pinned === undefined) {
    assert.match(missing.note, new RegExp(`^PddKitAudit ran through Lean's interpreter: pdd-kit pins no native build of it for ${leanHelperPlatform()}$`));
    return;
  }
  assert.match(missing.note, /^PddKitAudit ran through Lean's interpreter: no native build is installed at .+: pdd-kit tool lemmascript install builds it$/);
  // Lake runs the program in the unit's own package: a relative tools folder still names the one file that was hashed.
  const relative = await leanHelpers({ ...process.env, PDD_KIT_TOOLS_HOME: "tools" }).command("PddKitAudit", lean, leanAuditProgram, ["«a.def»"]);
  assert.ok(relative.note.includes(`no native build is installed at ${leanHelperProgram(resolve("tools", "lean-helpers", leanHelperVersion), "PddKitAudit")}`), relative.note);

  // A program at the native build's place that isn't the build pdd-kit pins: one written there by any other hand.
  const program = leanHelperProgram(leanHelperFolder(env), "PddKitAudit");
  await mkdir(join(program, ".."), { recursive: true });
  await writeFile(program, "#!/bin/sh\necho '{\"constants\":0}'\n", { mode: 0o755 });
  const helpers = leanHelpers(env);
  const tampered = await helpers.command("PddKitAudit", lean, leanAuditProgram, ["«a.def»"]);
  assert.deepEqual(tampered.argv, [lean.lake, "env", lean.lean, "--run", leanAuditProgram, "«a.def»"]);
  assert.match(tampered.note, new RegExp(`has SHA-256 [0-9a-f]{64}, not the ${pinned.PddKitAudit} pdd-kit pins for it`));
  assert.deepEqual(helpers.notes(), [tampered.note], "each run says how each program ran, once");

  // An audit program that isn't the source pdd-kit's build is made from, such as a stale copy beside a committed gate.
  const stale = join(temporary("pdd-kit-lean-helper-source-"), "PddKitAudit.lean");
  await writeFile(stale, `${await readFile(leanAuditProgram, "utf8")}\n-- edited\n`);
  const other = await leanHelpers(env).command("PddKitAudit", lean, stale, ["«a.def»"]);
  assert.deepEqual(other.argv, [lean.lake, "env", lean.lean, "--run", stale, "«a.def»"]);
  assert.equal(other.note, `PddKitAudit ran through Lean's interpreter: ${stale} isn't the source pdd-kit's native build of it is made from`);
});

test("the native audit and command reader print and exit exactly as lean --run of their sources does, for every answer and refusal", { skip: skipReal, timeout: 30 * 60_000 }, async () => {
  if (realLean === undefined || "problem" in realLean) return;
  const tools = temporary("pdd-kit-lean-helper-tools-");
  const env = { ...realLean.env, PDD_KIT_TOOLS_HOME: tools, ATOMIC_OFFLINE: "", PI_OFFLINE: "" };
  const saved = { ...process.env };
  Object.assign(process.env, { PDD_KIT_TOOLS_HOME: tools, ELAN_HOME: personalHomes.elan, ATOMIC_OFFLINE: "", PI_OFFLINE: "" });
  try {
    assert.equal(await installLeanHelpers(AbortSignal.timeout(10 * 60_000)), undefined);
  } finally {
    for (const name of ["PDD_KIT_TOOLS_HOME", "ELAN_HOME", "ATOMIC_OFFLINE", "PI_OFFLINE"]) {
      if (saved[name] === undefined) delete process.env[name];
      else process.env[name] = saved[name];
    }
  }

  const project = temporary("pdd-kit-lean-helper-project-");
  await writeFile(join(project, "lean-toolchain"), "leanprover/lean4:v4.34.0\n");
  await writeFile(join(project, "lakefile.toml"), 'name = "fixture"\ndefaultTargets = ["Fixture"]\n\n[[lean_lib]]\nname = "Fixture"\nroots = ["Shared", "Probe", "Unchecked", "Other", "OrderA", "OrderB", "Solo", "Bare"]\n');
  await writeFile(join(project, "Shared.lean"), "def Shared.s : Nat := 0\n");
  await writeFile(join(project, "Probe.lean"), [
    "import Shared",
    "def Probe.f (x : Nat) : Nat := x + 1",
    "def Probe.f.spec_triple : Prop := ∀ x, Probe.f x = x + 1",
    "theorem Probe.f.spec : ∀ x, Probe.f x = x + 1 := fun _ => rfl",
    "theorem Probe.open : 1 + 1 = 3 := sorry",
    "theorem Probe.native : 10 < 20 := by native_decide",
    "axiom Probe.assumed : ∀ n : Nat, n = n",
    "opaque Probe.hidden : Nat",
    '@[extern "probe_ext"] def Probe.ext (x : Nat) : Nat := x',
    "def Probe.impl (x : Nat) : Nat := x",
    "@[implemented_by Probe.impl] def Probe.slow (x : Nat) : Nat := x",
    "",
  ].join("\n"));
  // A theorem of False added without the kernel's check, which only the audit's replay through the kernel finds.
  await writeFile(join(project, "Unchecked.lean"), [
    "import Shared",
    "import Lean",
    "open Lean in",
    "set_option debug.skipKernelTC true in",
    "run_meta addDecl (.thmDecl { name := `Unchecked.bad, levelParams := [], type := mkConst ``False, value := mkConst ``True.intro })",
    "",
  ].join("\n"));
  // Modules for Lean's audit of several files in one run: two that import the same modules in other orders, one that
  // names no import, so it shares only the Init that Lean adds, and one that imports nothing, not even Init.
  await writeFile(join(project, "Other.lean"), "import Shared\ndef Other.g : Nat := 1\n");
  await writeFile(join(project, "OrderA.lean"), "import Shared\nimport Probe\nimport Other\ndef OrderA.a : Nat := Probe.f Other.g\n");
  await writeFile(join(project, "OrderB.lean"), "import Shared\nimport Other\nimport Probe\ndef OrderB.b : Nat := Other.g\n");
  await writeFile(join(project, "Solo.lean"), "def Solo.x : Nat := 0\n");
  await writeFile(join(project, "Bare.lean"), "prelude\ndef Bare.x : Sort 2 := Sort 1\n");
  const signal = AbortSignal.timeout(10 * 60_000);
  const built = await runProcess([realLean.lake, "build"], { cwd: project, env, signal });
  assert.equal(processFailure(built), undefined, `${built.stdout}${built.stderr}`);

  const reader = join(project, "PddKitCommands.lean");
  await writeFile(reader, leanCommandsSource);
  const proofs = {
    good: ["import Probe", "set_option maxHeartbeats 400 in", "open Probe in", "theorem t1 : f 1 = 2 := rfl", 'macro "twice" : term => `(2)', "theorem t2 : twice = 2 := rfl", "example : True := trivial", ""],
    badHeader: ["import Nope", "theorem x : True := trivial", ""],
    unparsed: ["import Probe", "theorem x : True := trivial", "theorem y : := 1", ""],
    unproved: ["import Probe", "theorem x : True := trivial", "theorem y : 1 = 2 := rfl", ""],
  };
  for (const [name, lines] of Object.entries(proofs)) await writeFile(join(project, `${name}.lean`), lines.join("\n"));
  const cases: [name: "PddKitAudit" | "PddKitCommands", args: string[], expect: RegExp][] = [
    ["PddKitAudit", ["Probe"], /"axioms":\["sorryAx"\]/],
    ["PddKitAudit", ["--all-packages", "Probe"], /"states":\{"def":"Probe\.f\.spec_triple","theorem":"Probe\.f\.spec"\}/],
    ["PddKitAudit", ["Unchecked"], /kernel rejects a project declaration/],
    ["PddKitAudit", ["Nope"], /unknown module prefix 'Nope'/],
    ["PddKitAudit", ["--build-root"], /^usage: /],
    ["PddKitCommands", ["Lean.Parser.Command.declaration", "good.lean", "Probe"], /"args":/],
    ["PddKitCommands", ["none", "good.lean", "Unchecked"], /"added":true/],
    ["PddKitCommands", ["none", "unproved.lean", "Unchecked", "Probe=Unchecked"], /"renamed":\[\{"module":"Unchecked"/],
    ["PddKitCommands", ["none", "badHeader.lean", "Probe"], /unknown module prefix 'Nope'/],
    ["PddKitCommands", ["none", "unparsed.lean", "Probe"], /"error":\{"column":11,"line":3/],
    ["PddKitCommands", ["none", "unproved.lean", "Probe"], /"error":\{"column":21,"line":3,"text":"Type mismatch/],
    ["PddKitCommands", ["none", "unproved.lean"], /^usage: /],
  ];
  for (const [name, args, expect] of cases) {
    const source = name === "PddKitAudit" ? leanAuditProgram : reader;
    const helpers = leanHelpers(env);
    const native = await helpers.command(name, realLean, source, args);
    assert.equal(native.native, true, native.note);
    const interpreted: string[] = [realLean.lake, "env", realLean.lean, "--run", source, ...args];
    const [fast, slow] = await Promise.all([native.argv, interpreted].map(argv => runProcess(argv, { cwd: project, env, signal })));
    const shown = `${name} ${args.join(" ")}`;
    assert.deepEqual({ code: fast!.exit_code, stdout: fast!.stdout, stderr: fast!.stderr }, { code: slow!.exit_code, stdout: slow!.stdout, stderr: slow!.stderr }, shown);
    assert.match(`${slow!.stdout}${slow!.stderr}`, expect, shown);
  }

  // Several requests in one run: natively and through the interpreter alike, and each request's audit, as auditRequests
  // takes it from that run or from its own run alone, exactly what its own run alone gives.
  const batches: [scope: string[], requests: string[][], expect: RegExp][] = [
    [[], [["Probe"], ["OrderA"]], /"request":1\}/],
    // Two files whose modules import the same modules in other orders, then swapped.
    [[], [["OrderA"], ["OrderB"]], /"request":1\}/],
    [[], [["OrderB"], ["OrderA"]], /"request":1\}/],
    // A module that starts with no import the other does, or with Init alone: the run exits 4 before it imports
    // anything, and each request is audited in a run of its own.
    [[], [["Bare"], ["Probe"]], /^$/],
    [[], [["Solo"], ["Probe"]], /^$/],
    // The kernel rejects the second request after the first's frame closed, or the first before the second's opens.
    [[], [["Probe"], ["Unchecked"]], /"replayed":0\}\n.*"request":1/s],
    [[], [["Unchecked"], ["Probe"]], /^(?![\s\S]*"request":1)/],
    [[], [["Probe"], ["Nope"]], /^$/],
    [["--all-packages"], [["OrderA"], ["Probe", "Other"]], /"requests":2/],
    [["--build-root", ".lake/build"], [["OrderB"], ["Other"]], /"requests":2/],
    [[], [["Probe"]], /"requests":1/],
  ];
  for (const [scope, requests, expect] of batches) {
    const args = [...scope, ...requests.flatMap(modules => ["--request", ...modules])];
    const helpers = leanHelpers(env);
    const native = await helpers.command("PddKitAudit", realLean, leanAuditProgram, args);
    const interpreted: string[] = [realLean.lake, "env", realLean.lean, "--run", leanAuditProgram, ...args];
    const [fast, slow] = await Promise.all([native.argv, interpreted].map(argv => runProcess(argv, { cwd: project, env, signal })));
    const shown = args.join(" ");
    assert.deepEqual({ code: fast!.exit_code, stdout: fast!.stdout, stderr: fast!.stderr }, { code: slow!.exit_code, stdout: slow!.stdout, stderr: slow!.stderr }, shown);
    assert.match(slow!.stdout, expect, shown);
    if (["Bare", "Solo"].includes(requests[0]![0]!)) assert.equal(slow!.exit_code, 4, shown);
    const audit = async (argv: readonly string[]) => {
      const result = await runProcess((await helpers.command("PddKitAudit", realLean, leanAuditProgram, [...scope, ...argv])).argv, { cwd: project, env, signal });
      return { code: result.exit_code, stdout: result.stdout, stderr: result.stderr };
    };
    const alone = await Promise.all(requests.map(modules => audit(modules)));
    assert.deepEqual(await auditRequests(requests, audit, stdout => ({ code: 0, stdout, stderr: "" })), alone, shown);
  }

  // One byte of the installed build changed: it is no longer the program pdd-kit built, and the audit runs interpreted.
  const program = leanHelperProgram(leanHelperFolder(env), "PddKitAudit");
  const copy = join(temporary("pdd-kit-lean-helper-copy-"), "PddKitAudit");
  await copyFile(program, copy);
  const bytes = await readFile(copy);
  bytes[bytes.length >> 1] = bytes[bytes.length >> 1]! ^ 1;
  await writeFile(program, bytes, { mode: 0o755 });
  const tampered = await leanHelpers(env).command("PddKitAudit", realLean, leanAuditProgram, ["Probe"]);
  assert.deepEqual([tampered.native, tampered.argv], [false, [realLean.lake, "env", realLean.lean, "--run", leanAuditProgram, "Probe"]]);
  assert.match(tampered.note, /has SHA-256 [0-9a-f]{64}, not the [0-9a-f]{64} pdd-kit pins for it/);
});
