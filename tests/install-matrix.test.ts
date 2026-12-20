import assert from "node:assert/strict";
import { mkdir, readFile, rm, writeFile } from "node:fs/promises";
import { join } from "node:path";
import { test } from "node:test";

import { load } from "js-yaml";

import { registry } from "../packages/core/src/backends/registry.ts";
import { temporary } from "../packages/core/test/support/hermetic.ts";
import { fakeLscPackage } from "../packages/core/test/support/lemmascript-project.ts";
import { cells, checkResult, install, sh, tapResult } from "../scripts/install-matrix.ts";

/** A backend whose ready check and install commands are these sh lines. */
const backend = (ready: string, ...installs: string[]) => ({
  id: "fixture",
  setup: { ready: { argv: ["sh", "-c", ready] }, install: installs.map(line => ({ argv: ["sh", "-c", line] })) },
});

/** A project folder and a home with its own tools folder, which the test removes after it. */
async function places(t: { after(fn: () => Promise<void>): void }) {
  const dir = temporary("install-matrix-");
  t.after(() => rm(dir, { recursive: true, force: true }));
  const project = join(dir, "project");
  await mkdir(project);
  const tools = join(dir, "home", ".pdd-kit", "tools");
  return { project, tools, env: { ...process.env, HOME: join(dir, "home"), PDD_KIT_TOOLS_HOME: tools } };
}

const nothing = async () => {};

test("install matrix: installs that exit 0 while the ready check still fails are a failure, not a pass", async t => {
  const { project, env } = await places(t);
  const outcome = await install(backend("echo 'Verus isn'\\''t in the tools folder' >&2; exit 1", "true", "true"), project, nothing, env);
  assert.equal(outcome.state, "failed");
  assert.equal(outcome.reason, "the installs exited 0, but the ready check still fails: Verus isn't in the tools folder");
});

test("install matrix: an install command that stops with pdd-kit's message for a machine it pins no build for, having installed nothing, is a refusal", async t => {
  const { project, env } = await places(t);
  const message = "pdd-kit pins no archive of Lean 4.34.0 for this machine (Linux-x86_64-musl), so nothing was installed";
  const outcome = await install(backend("exit 1", "true", `echo '${message}' >&2; exit 1`, "echo never runs"), project, nothing, env);
  assert.deepEqual([outcome.state, outcome.reason], ["refused", message]);
  const archive = "pdd-kit has no build of it for this platform, linux-x64-musl: it installs it on linux-x64 with glibc.";
  assert.equal((await install(backend("exit 1", `echo '${archive}' >&2; exit 1`), project, nothing, env)).state, "refused");
  const fstar = "pdd-kit pins the F* 2026.10.25 checksums for Linux and Windows on x86_64 only, so it installs nothing here";
  assert.equal((await install(backend("exit 1", `echo '${fstar}' >&2; exit 1`), project, nothing, env)).state, "refused");
});

test("install matrix: Gobra must install on fresh supported runners and must refuse both musl runners", async t => {
  const run = async (platform: string, ready: string, command: string) => {
    const { project, env } = await places(t);
    return (await install({ ...backend(ready, command), id: "gobra" }, project, nothing, { ...env, INSTALL_MATRIX_PLATFORM: platform })).state;
  };
  const ready = "test -f installed";
  const refuse = (platform: string) => `echo 'pdd-kit has no build of it for this platform, ${platform}: it installs it on linux-x64 with glibc.' >&2; exit 1`;
  for (const platform of ["linux-x64-gnu", "linux-arm64-gnu", "darwin-arm64", "darwin-x64", "win32-x64", "win32-arm64"]) {
    assert.equal(await run(platform, ready, "touch installed"), "ready", platform);
    assert.equal(await run(platform, ready, refuse(platform)), "failed", platform);
  }
  for (const platform of ["linux-x64-musl", "linux-arm64-musl"]) {
    assert.equal(await run(platform, ready, refuse(platform)), "refused", platform);
    assert.equal(await run(platform, ready, "touch installed"), "failed", platform);
  }
  const prerequisite = "which has no build for this platform, linux-x64-musl, so nothing was installed. pdd-kit installs gobra-z3 on linux-x64 with glibc";
  assert.equal(await run("linux-x64-musl", ready, `echo '${prerequisite}' >&2; exit 1`), "refused");
  assert.equal(await run("linux-x64-gnu", "true", "exit 1"), "failed", "a preexisting tool must not mask a broken download");
});

test("install matrix: a refusal after the install left a tool's folder behind, and a failure without pdd-kit's refusal, are failures", async t => {
  const { project, tools, env } = await places(t);
  const leaves = `mkdir -p '${tools}/verus/0.2026.11.29'; echo 'pdd-kit pins no bundle of Verus for this machine (Linux-x86_64), so nothing was installed' >&2; exit 1`;
  const left = await install(backend("exit 1", leaves), project, nothing, env);
  assert.equal(left.state, "failed");
  assert.match(left.reason, /^install command 1 refused \(.*\), but the install left verus\/0\.2026\.11\.29 in the tools folder$/);
  const refusesLate = await install(backend("exit 1", `mkdir -p '${tools}/rust/1.100.0'`, "echo 'pdd-kit pins no bundle of Verus for this machine (Linux-x86_64-musl), so nothing was installed' >&2; exit 1"), project, nothing, env);
  assert.equal(refusesLate.state, "failed", "a refusal after an earlier command installed something is no clean refusal");
  assert.match(refusesLate.reason, /^install command 2 refused \(.*\), but the install left rust\/1\.100\.0 in the tools folder$/);
  const other = await install(backend("exit 1", "true", "echo 'there is no curl in the system'\\''s folders, so nothing was installed' >&2; exit 1"), project, nothing, env);
  assert.deepEqual([other.state, other.reason], ["failed", "install command 2 of 2 exited 1: there is no curl in the system's folders, so nothing was installed"]);
});

test("install matrix: a folder an install command writes to GITHUB_PATH is on PATH for the commands after it, the layout runs before the last ready check, and that check passing is ready", async t => {
  const { project, env } = await places(t);
  const bin = join(project, "..", "bin");
  const writesBin = `mkdir -p '${bin}' && printf '#!/bin/sh\\necho probe ran\\n' > '${bin}/probe' && chmod +x '${bin}/probe' && echo '${bin}' >> "$GITHUB_PATH"`;
  const outcome = await install(
    backend("probe && [ -f laid-out ]", writesBin, "probe"),
    project,
    async run => { assert.equal((await run("probe > laid-out")).code, 0); },
    env,
  );
  assert.deepEqual(outcome, { state: "ready", reason: "the ready check passes", path: [bin] });
  assert.equal(await readFile(join(project, "laid-out"), "utf8"), "probe ran\n");
});

test("install matrix: every backend in the registry has a cell, so a new backend fails the matrix until it has units to prove and refute", () => {
  assert.deepEqual(Object.keys(cells).sort(), registry.map(entry => entry.id).sort());
});

test("install matrix: Gobra must finish verification and refute the midpoint for overflow, not skip or abort", () => {
  const cell = cells.gobra!;
  const overflow = "Expression (lo + hi) / 2 might cause integer overflow.\nGobra found 1 error.";
  assert.ok(checkResult(cell, "prove", { code: 0, out: "Gobra found 0 errors." }).ok);
  assert.ok(!checkResult(cell, "prove", { code: 0, out: "the verification has been skipped." }).ok);
  assert.ok(checkResult(cell, "refute", { code: 1, out: overflow }).ok);
  assert.ok(!checkResult(cell, "refute", { code: 1, out: "Parser error" }).ok);
  assert.ok(!checkResult(cell, "refute", { code: 1, out: "Expression (lo + hi) / 2 might cause integer overflow.\nVerification aborted." }).ok);
  assert.ok(!checkResult(cell, "refute", { code: 125, out: overflow }).ok);
});

test("install matrix: real-tool tests pass only when some ran, every one passed and node --test exited 0: a skip, as when a variable is missing, fails", () => {
  const counts = (pass: number, skipped: number) => `ok 1 - real one\n# tests ${pass + skipped}\n# suites 0\n# pass ${pass}\n# fail 0\n# cancelled 0\n# skipped ${skipped}\n# todo 0\n`;
  assert.deepEqual(tapResult(counts(3, 0), 0, "^real "), { ok: true, reason: "3 passed, 0 failed, 0 skipped, 0 cancelled, 0 todo, and node --test exited 0" });
  assert.equal(tapResult(counts(2, 1), 0, "^real ").ok, false);
  assert.equal(tapResult(counts(0, 0), 0, "^real ").ok, false);
  assert.equal(tapResult(counts(3, 0), 1, "^real ").ok, false, "counts that look clean don't pass a run that exited non-zero");
  assert.deepEqual(tapResult("Error: Cannot find module\n", 1, "^real "), { ok: false, reason: "node --test exited 1 and printed no counts" });
});

test("install matrix: Gobra enables and selects the backend's real tests; node counting the file alone is not a pass", async () => {
  const real = cells.gobra!.realTests!;
  assert.equal(real.env().PDD_KIT_REAL_GOBRA, "1");
  const source = await readFile(join(import.meta.dirname, "..", real.file), "utf8");
  const titles = [...source.matchAll(/^test\("(real Gobra: [^"]+)"/gm)].map(match => match[1]!);
  assert.ok(titles.some(title => title.includes("standalone CI")), `no real Gobra test of standalone CI in ${real.file}`);
  const report = (name: string) => `ok 1 - ${name}\n1..1\n# tests 1\n# suites 0\n# pass 1\n# fail 0\n# cancelled 0\n# skipped 0\n# todo 0\n`;
  assert.equal(tapResult(`1..0\n${report(real.file)}`, 0, real.names).ok, false);
  for (const title of titles) assert.equal(tapResult(report(title), 0, real.names).ok, true, title);
});

type Job = {
  name: string;
  env: Record<string, string>;
  steps: { if?: string; uses?: string; run?: string; with?: Record<string, unknown> }[];
  strategy: { matrix: { leg: { platform: string; host: string; image?: string }[]; backend?: string } };
};

test("install matrix: the workflow runs PDD Kit's install and every backend on the eight platforms PDD Kit supports, each on its own runner", async () => {
  const workflow = load(await readFile(new URL("../.github/workflows/install-matrix.yml", import.meta.url), "utf8")) as { jobs: Record<string, Job> };
  const pddKit = workflow.jobs["pdd-kit"]!;
  const backends = workflow.jobs.backend!;
  const legs = pddKit.strategy.matrix.leg.map(leg => `${leg.platform} on ${leg.host}${leg.image ? " in Alpine" : ""}`);
  assert.deepEqual(legs, [
    "linux-x64-gnu on ubuntu-latest",
    "linux-arm64-gnu on ubuntu-24.04-arm",
    "linux-x64-musl on ubuntu-latest in Alpine",
    "linux-arm64-musl on ubuntu-24.04-arm in Alpine",
    "darwin-arm64 on macos-26",
    "darwin-x64 on macos-26-intel",
    "win32-x64 on windows-latest",
    "win32-arm64 on windows-11-arm",
  ]);
  assert.deepEqual(backends.strategy.matrix.leg, pddKit.strategy.matrix.leg, "the backend jobs run on the same legs");
  assert.equal(backends.strategy.matrix.backend, "${{ fromJSON(needs.backends.outputs.ids) }}", "the backends come from the registry");
  assert.deepEqual([pddKit.name, backends.name], ["pdd-kit (${{ matrix.leg.platform }})", "${{ matrix.backend }} (${{ matrix.leg.platform }})"]);
  assert.equal(backends.env.BACKEND, "${{ matrix.backend }}");
  assert.equal(backends.env.INSTALL_MATRIX_PLATFORM, "${{ matrix.leg.platform }}");
  const phases = backends.steps.filter(step => step.run?.includes("node scripts/install-matrix.ts"));
  assert.deepEqual(phases.map(step => [step.if, step.run]), ["install", "prove", "refute", "real-tests"].map(phase => [
    undefined, `in-leg node scripts/install-matrix.ts ${phase} "$BACKEND" --project "$PROJECT"`,
  ]));
  const go = backends.steps.slice(0, backends.steps.indexOf(phases[0]!)).find(step => step.uses?.startsWith("actions/setup-go@"));
  assert.ok(go, "Gobra's real proofs and CI gate need Go on every supported runner");
  assert.equal(go.if, "${{ matrix.backend == 'gobra' && !matrix.leg.image }}");
  assert.match(go.uses!, /^actions\/setup-go@[0-9a-f]{40}$/);
  assert.match(String(go.with?.["go-version"]), /^\d+\.\d+\.\d+$/);
  assert.equal(go.with?.cache, false);
  assert.equal(backends.env.GOTOOLCHAIN, "local");
});

test("install matrix: the LemmaScript cell lays its project out with the lsc pdd-kit tool env puts on PATH, as an agent's session does, never one the shell already had", { skip: process.platform === "win32" && "the cell's lines run in sh" }, async t => {
  const { project, tools, env } = await places(t);
  // pdd-kit's install of the pinned lsc, whose gen writes the module it names, as lsc does beside the source.
  await fakeLscPackage(tools, "const fs = require(\"node:fs\"); const file = process.argv.at(-1); fs.writeFileSync(file.replace(/\\.ts$/, \".def.lean\"), \"-- pinned lsc\\n\"); console.log(`Generated: ${file}`);");
  assert.equal(cells.lemmascript!.files["lean-toolchain"], "leanprover/lean4:v4.34.0\n");
  assert.equal(cells.lemmascript!.after?.[0], "pdd-kit tool lemmascript install", "configure the archived packages after the lakefile exists");
  for (const [file, text] of Object.entries(cells.lemmascript!.files)) {
    await mkdir(join(project, file, ".."), { recursive: true });
    await writeFile(join(project, file), text);
  }
  // A PATH with no lsc on it, as a runner's has once pdd-kit installed lsc in its tools folder.
  const path = (process.env.PATH ?? "").split(":").filter(folder => !folder.includes("lemmascript")).join(":");
  for (const line of cells.lemmascript!.after!.slice(1)) {
    const ran = await sh(line, project, { ...env, PATH: path });
    assert.equal(ran.code, 0, `${line}: ${ran.out}`);
  }
  assert.equal(await readFile(join(project, "src", "pddclamp.def.lean"), "utf8"), "-- pinned lsc\n");
});
