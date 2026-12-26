import { temporary } from "./support/hermetic.ts";
import "./support/setup.ts";
import assert from "node:assert/strict";
import { execFileSync } from "node:child_process";
import { subscribe, unsubscribe } from "node:diagnostics_channel";
import { closeSync, existsSync, openSync } from "node:fs";
import { loadNativeBinding } from "@githubnext/pdd-kit-natives/binding";
import { chmod, mkdir, readdir, readFile, realpath, rename, rm, symlink, utimes, writeFile } from "node:fs/promises";
import { registerHooks } from "node:module";
import { dirname, join, resolve } from "node:path";
import { test, type TestContext } from "node:test";
import { setImmediate as settle } from "node:timers/promises";
import { pathToFileURL } from "node:url";

import { spawnProgramSync, thisNode } from "../src/program-launch.ts";
import { registry } from "../src/backends/registry.ts";
import { checkedTargets, receiptTargets, runTool } from "../src/backends/tool-cli.ts";
import type { ToolHelp } from "../src/backends/tool-help.ts";
import type { BackendGate, ProofBackend } from "../src/backends/types.ts";
import { changeProgress, declarePlans, keepsProgress, parseRecord, progressFile, RecordBusy, writeState, readProgress, RecordUnreadable, type ProgressRecord } from "../src/progress/progress-record.ts";
import { issueReceipt as leaveReceipt, readReceipt, unboundFilesIn, worktreeState, type ReceiptTarget } from "../src/progress/receipts.ts";
import { readIndexEntries } from "../src/readers/git-index.ts";
import { progressDisplay, progressPanel } from "../src/progress/view.ts";
import { eventually } from "./support/eventually.ts";
import { needsNativeAddon } from "./support/native-addon.ts";

const native = { skip: needsNativeAddon };

/** A gate run's receipt, as a gate that read only its unit's own files leaves it, unless `read` names others. */
const issueReceipt = (root: string, backend: string, tool: string, exitCode: number, targets: readonly ReceiptTarget[] = [], signal?: AbortSignal, before?: string, read: readonly string[] = [], absent: readonly string[] = []) =>
  leaveReceipt(root, backend, tool, exitCode, targets, signal, before, { read, absent });

/** Whether this host lets a test make a symbolic link: Windows needs a right to, which a runner may not have. */
const linksMade = async () => {
  const at = temporary("pdd-kit-progress-link-probe-");
  try {
    await symlink(at, `${at}-link`, "dir");
    await rm(`${at}-link`);
    return true;
  } catch {
    return false;
  } finally {
    await rm(at, { recursive: true, force: true });
  }
};
const noLinks = needsNativeAddon || (await linksMade() ? false : "this host makes no symbolic link");

async function project(t: TestContext, git = false): Promise<string> {
  const root = temporary("pdd-kit-progress-");
  t.after(() => rm(root, { recursive: true, force: true }));
  if (git) {
    execFileSync("git", ["init", "-q", root]);
    await writeFile(join(root, "lib.rs"), "fn f() {}\n");
  }
  return root;
}

async function progress(root: string, ...args: string[]): Promise<{ code: number; out: string; err: string }> {
  const out: string[] = [];
  const err: string[] = [];
  const [name, ...rest] = args;
  const code = await runTool("progress", name, [...rest, "--project", root], { out: text => void out.push(text), err: text => void err.push(text) }, new AbortController().signal, registry);
  return { code, out: name === "record" && code === 0 ? withoutChatMark(out.join("")) : out.join(""), err: err.join("") };
}

/** A recorded step's output without its last line, the chat mark, which is new each time: it must be there. */
function withoutChatMark(printed: string): string {
  const mark = /\nChat mark: pk[0-9a-f]{8}\n$/.exec(printed);
  assert.ok(mark, `record printed no chat mark: ${JSON.stringify(printed)}`);
  return printed.slice(0, mark.index + 1);
}

async function seed(root: string, record: ProgressRecord): Promise<void> {
  await mkdir(join(root, ".pdd-kit", "state"), { recursive: true });
  await writeFile(progressFile(root), JSON.stringify(record));
}

async function planLinking(root: string, slug: string, files: readonly string[]): Promise<void> {
  const path = join(root, "plans", `${slug}.md`);
  await mkdir(dirname(path), { recursive: true });
  await writeFile(path, [
    "# Refunds", "", "# Summary", "", "- **What it does:** refunds an order.", "- **Entrypoints:**", "  - `refund` → `refund`: Refunds an order once.", "",
    "# Entrypoints", "", "## 1. `refund` → `refund`", "", "- **Description:** Refunds an order once.", "",
    "<details>", "<summary>An order is refunded at most once</summary>", "", "**Formal spec**", "",
    ...files.flatMap(file => [`[\`${file}\`](${file})`, "", "```rust", "fn f() {}", "```", ""]),
    "</details>", "",
  ].join("\n"));
}

const at = "2026-12-11T10:00:00.000Z";
const planAt = (slug: string, step: NonNullable<ProgressRecord["plans"][number]["step"]>, extra: Partial<ProgressRecord["plans"][number]> = {}): ProgressRecord => ({
  version: 1, setup: [], active: { kind: "plan", slug },
  plans: [{ slug, step, tries: { review: 0, attack: 0 }, backends: ["verus"], history: [{ step, at }], ...extra }],
});

const atAttack = (slug: string, backends = ["verus"]) => planAt(slug, "prove.attack", {
  backends, tries: { review: 0, attack: 1 }, history: [{ step: "prove.attack", at, try: 1 }],
});

test("a first step goes into a record that ignores itself in git, and the status line says it", native, async t => {
  const root = await project(t);
  const recorded = await progress(root, "record", "refunds", "plan.intent");
  assert.equal(recorded.code, 0, recorded.err);
  assert.equal(recorded.out, "⊢ PDD refunds ▓░░░░░░░░░░░ 6% · Working out what it should do · Next: choose how to check it\n");
  assert.equal(await readFile(join(root, ".pdd-kit", "state", ".gitignore"), "utf8"), "*\n");
  assert.equal((await readProgress(root)).plans[0]!.step, "plan.intent");
  const shown = await progress(root, "show");
  assert.equal(shown.out, recorded.out);
});

test("a project with no record shows that nothing is in progress", async t => {
  const root = await project(t);
  assert.deepEqual(await progress(root, "show"), { code: 0, out: "⊢ PDD · No verification in progress\n", err: "" });
  assert.deepEqual(await progress(root, "show", "--format", "checklist"), { code: 0, out: "", err: "" });
});

test("proving before the person approves is refused, and the record is left as it was", native, async t => {
  const root = await project(t);
  await progress(root, "record", "refunds", "plan.spec");
  const before = await readFile(progressFile(root), "utf8");
  const refused = await progress(root, "record", "refunds", "prove.attack", "--try", "1");
  assert.equal(refused.code, 1);
  assert.match(refused.err, /^prove\.attack wasn't recorded: proving starts only after the person approves the plan/);
  assert.equal(await readFile(progressFile(root), "utf8"), before);
});

test("approval needs the plan at plan.ready, and plan.ready needs a plan that passes its check and says it is ready", native, async t => {
  const root = await project(t);
  await progress(root, "record", "refunds", "plan.write");
  const early = await progress(root, "record", "refunds", "approved");
  assert.equal(early.code, 1);
  assert.match(early.err, /record plan\.ready first/);
  const missing = await progress(root, "record", "refunds", "plan.ready");
  assert.equal(missing.code, 1);
  assert.match(missing.err, /there is no plans\/refunds\.md to approve/);
  assert.doesNotMatch(missing.err, /\\/, "the plan's path is shown with / on every system");
  await mkdir(join(root, "plans"), { recursive: true });
  await writeFile(join(root, "plans", "refunds.md"), "# Not a plan\n");
  const failing = await progress(root, "record", "refunds", "plan.ready");
  assert.equal(failing.code, 1);
  assert.match(failing.err, /doesn't pass its check .*run pdd-kit tool plan check plans\/refunds\.md/);
  assert.doesNotMatch(failing.err, /\\/, "the plan's path is shown with / on every system");
});

test("reviewer tries go one at a time, may start over, and stop at five", native, async t => {
  const root = await project(t);
  assert.equal((await progress(root, "record", "refunds", "plan.review")).code, 1, "a counting step needs --try");
  assert.equal((await progress(root, "record", "refunds", "plan.review", "--try", "1")).code, 0);
  const skipped = await progress(root, "record", "refunds", "plan.review", "--try", "3");
  assert.equal(skipped.code, 1);
  assert.match(skipped.err, /try 3 doesn't follow try 1: the next try is 2/);
  const second = await progress(root, "record", "refunds", "plan.review", "--try", "2");
  assert.equal(second.out, "⊢ PDD refunds ▓▓▓▓░░░░░░░░ 31% · Reviewers are checking the contracts (try 2 of 5) · Next: write the plan\n");
  await seed(root, planAt("refunds", "plan.review", { tries: { review: 5, attack: 0 } }));
  const sixth = await progress(root, "record", "refunds", "plan.review", "--try", "6");
  assert.equal(sixth.code, 1);
  assert.match(sixth.err, /reviewers get at most 5 tries, and this is try 6: stop and ask the person/);
});

test("a record pdd-kit can't read is never overwritten", native, async t => {
  const root = await project(t);
  await mkdir(join(root, ".pdd-kit", "state"), { recursive: true });
  await writeFile(progressFile(root), "{ not json");
  const result = await progress(root, "record", "refunds", "plan.intent");
  assert.equal(result.code, 1);
  assert.match(result.err, /progress\.json isn't JSON .*remove it to start the progress record again/);
  assert.equal(await readFile(progressFile(root), "utf8"), "{ not json");
  assert.equal((await progress(root, "show")).code, 1);
});

test("a record that names a backend by anything but a backend's name is unread, so no receipt is looked for outside the receipts", native, async t => {
  const plan = atAttack("refunds");
  for (const backend of ["..", "../../outside", "verus/../..", "a/b", "a\\b", "/etc", "Verus", "-x", ""]) {
    const named = [
      { ...plan, plans: [{ ...plan.plans[0]!, backends: [backend] }] },
      { ...plan, plans: [{ ...plan.plans[0]!, history: [{ step: "plan.backend", at, backend }] }] },
      { ...plan, setup: [{ backend, step: "setup.ready", at }] },
      { ...plan, active: { kind: "setup", backend } },
    ];
    for (const record of named) assert.throws(() => parseRecord(JSON.stringify(record), "progress.json"), RecordUnreadable, `${JSON.stringify(backend)} in ${JSON.stringify(record)}`);
  }
  assert.throws(() => parseRecord(JSON.stringify({ ...plan, active: { kind: "plan", slug: "../refunds" } }), "progress.json"), RecordUnreadable, "an active plan is named by its slug");
  const root = await project(t, true);
  await seed(root, { ...plan, plans: [{ ...plan.plans[0]!, backends: ["../../outside"] }] });
  const refused = await progress(root, "record", "refunds", "proved");
  assert.equal(refused.code, 1);
  assert.match(refused.err, /progress\.json isn't a progress record this pdd-kit reads/);
});

test("records made at once each land, under the record's lock", native, async t => {
  const root = await project(t);
  const slugs = ["a", "b", "c", "d", "e", "f"];
  const results = await Promise.all(slugs.map(slug => progress(root, "record", slug, "plan.intent")));
  assert.deepEqual(results.map(result => result.code), slugs.map(() => 0), results.map(result => result.err).join(""));
  assert.deepEqual((await readProgress(root)).plans.map(plan => plan.slug).sort(), slugs);
});

test("the record's lock is the system's lock on its file: a lock file a stopped pdd-kit left never holds a record up, and a lock another holds is never taken, however old its file looks", native, async t => {
  const root = await project(t);
  await mkdir(join(root, ".pdd-kit", "state"), { recursive: true });
  const lock = join(root, ".pdd-kit", "state", "progress.lock");
  await writeFile(lock, "");
  const first = await progress(root, "record", "a", "plan.intent");
  assert.equal(first.code, 0, first.err);
  // Another holds the system's lock on the file, whose text says it was taken long ago: the record waits, then says so.
  await writeFile(lock, `1 ${Date.now() - 600_000}\n`);
  const native = await loadNativeBinding();
  const held = openSync(lock, "r");
  t.after(() => { try { closeSync(held); } catch {} });
  assert.equal(native.installLockTry(held), true);
  assert.equal(await issueReceipt(root, "verus", "ready", 1), true, "a slow progress update does not block a failed receipt");
  await assert.rejects(changeProgress(root, async record => declarePlans(record, ["taken"])), RecordBusy);
  assert.ok(existsSync(lock), "the lock file is never removed");
  closeSync(held);
  const after = await progress(root, "record", "b", "plan.intent");
  assert.equal(after.code, 0, after.err);
  assert.deepEqual((await readProgress(root)).plans.map(plan => plan.slug).sort(), ["a", "b"]);
});

test("proved needs the plan's backend to have passed its trust account on the files as they are now", native, async t => {
  const root = await project(t, true);
  await planLinking(root, "refunds", ["lib.rs"]);
  await seed(root, atAttack("refunds"));
  const none = await progress(root, "record", "refunds", "proved");
  assert.equal(none.code, 1);
  assert.match(none.err, /no run of pdd-kit tool verus trust is recorded/);
  assert.ok(await issueReceipt(root, "verus", "trust", 1));
  assert.match((await progress(root, "record", "refunds", "proved")).err, /the last run of pdd-kit tool verus trust failed \(exit 1\)/);
  assert.ok(await issueReceipt(root, "verus", "trust", 0, [{ path: "lib.rs", folder: false }]));
  await writeFile(join(root, "lib.rs"), "fn f() { g() }\n");
  assert.match((await progress(root, "record", "refunds", "proved")).err, /the project's files changed since pdd-kit tool verus trust last passed/);
  assert.ok(await issueReceipt(root, "verus", "trust", 0, [{ path: "lib.rs", folder: false }]));
  const proved = await progress(root, "record", "refunds", "proved");
  assert.equal(proved.code, 0, proved.err);
  assert.equal(proved.out, "⊢ PDD refunds ▓▓▓▓▓▓▓▓▓▓▓░ 88% · Proven · Next: make the build and CI check the proof\n");
});

test("a failed run replaces a passing receipt without starting git again", native, async t => {
  const root = await project(t, true);
  await seed(root, atAttack("refunds"));
  const before = await worktreeState(root);
  assert.ok(before);
  const targets = [{ path: "lib.rs", folder: false }];
  const record = (code: number, signal?: AbortSignal) => issueReceipt(root, "verus", "trust", code, targets, signal, before);
  let starts = 0;
  const count = () => { starts++; };
  subscribe("child_process", count);
  t.after(() => { unsubscribe("child_process", count); });

  assert.ok(await record(0));
  assert.ok(starts > 0);
  await assert.rejects(record(1, AbortSignal.abort()), { name: "AbortError", code: "ABORT_ERR" });
  assert.equal((await readReceipt(root, "verus", "trust"))?.runs[0]?.worktree, before);

  starts = 0;
  assert.equal(await record(1), false);
  assert.equal(starts, 0);
  const runs = (await readReceipt(root, "verus", "trust"))?.runs;
  assert.deepEqual(runs?.map(run => [run.exitCode, run.worktree, run.targets]), [[1, undefined, targets]]);
});

test("a delayed pass cannot replace a newer failure for the same targets", native, async t => {
  const root = await project(t, true);
  await progress(root, "record", "a", "plan.intent");
  t.mock.timers.enable({ apis: ["Date"], now: 2000 });
  assert.ok(await issueReceipt(root, "verus", "ready", 1));
  t.mock.timers.setTime(1000);
  assert.equal(await issueReceipt(root, "verus", "ready", 0), false);
  assert.equal((await readReceipt(root, "verus", "ready"))?.runs[0]?.exitCode, 1);
  t.mock.timers.setTime(3000);
  assert.ok(await issueReceipt(root, "verus", "ready", 0));
  assert.equal((await readReceipt(root, "verus", "ready"))?.runs[0]?.exitCode, 0);
});

test("concurrent failures replace both passes and leave other targets covered", native, async t => {
  const root = await project(t, true);
  for (const path of ["a.rs", "b.rs"]) await writeFile(join(root, path), "fn f() {}\n");
  const files = ["a.rs", "b.rs", "lib.rs"];
  await planLinking(root, "refunds", files);
  await seed(root, atAttack("refunds"));
  const check = (path: string, code: number) => issueReceipt(root, "verus", "trust", code, [{ path, folder: false }]);
  for (const path of files) assert.ok(await check(path, 0));

  await Promise.all([check("a.rs", 1), check("b.rs", 1)]);
  const refused = await progress(root, "record", "refunds", "proved");
  assert.equal(refused.code, 1, refused.out);
  assert.equal(refused.err, "proved wasn't recorded: proved needs a passing run of pdd-kit tool verus trust covering: a.rs, b.rs.\n");

  await Promise.all([check("a.rs", 0), check("b.rs", 0)]);
  const proved = await progress(root, "record", "refunds", "proved");
  assert.equal(proved.code, 0, proved.err);
});

test("a failed run's receipt records no fingerprint of the files, so passing it off as a pass shows nothing proved", native, async t => {
  const root = await project(t, true);
  await seed(root, atAttack("refunds"));
  assert.ok(await issueReceipt(root, "verus", "trust", 1));
  const file = join(root, ".pdd-kit", "state", "receipts", "verus-trust.json");
  const receipt = JSON.parse(await readFile(file, "utf8")) as { runs: Record<string, unknown>[] };
  assert.equal(receipt.runs[0]!.exitCode, 1);
  assert.equal(receipt.runs[0]!.worktree, undefined, "a failed run records no fingerprint");
  await writeFile(file, JSON.stringify({ ...receipt, runs: [{ ...receipt.runs[0], exitCode: 0 }] }));
  const passedOff = await progress(root, "record", "refunds", "proved");
  assert.equal(passedOff.code, 1, passedOff.out);
  assert.match(passedOff.err, /the project's files changed since pdd-kit tool verus trust last passed/);
});

test("proved needs passing runs that checked each file the plan's formal specs link, and names the ones they didn't", native, async t => {
  const root = await project(t, true);
  await writeFile(join(root, "lib.ts"), "export const f = 1;\n");
  await writeFile(join(root, "other.ts"), "export const g = 2;\n");
  await writeFile(join(root, "lib.spec.lean"), "theorem t : True := trivial\n");
  await planLinking(root, "refunds", ["lib.ts", "lib.spec.lean", "other.ts"]);
  await seed(root, atAttack("refunds", ["lemmascript"]));
  // A run on lib.ts covers it and the spec beside it named like it, but not other.ts.
  assert.ok(await issueReceipt(root, "lemmascript", "trust", 0, [{ path: "lib.ts", folder: false }]));
  const refused = await progress(root, "record", "refunds", "proved");
  assert.equal(refused.code, 1, refused.out);
  assert.equal(refused.err, "proved wasn't recorded: proved needs a passing run of pdd-kit tool lemmascript trust covering: other.ts.\n");
  // A run on an unrelated file covers none of them.
  await writeFile(join(root, "unrelated.ts"), "export const h = 3;\n");
  assert.ok(await issueReceipt(root, "lemmascript", "trust", 0, [{ path: "unrelated.ts", folder: false }]));
  assert.match((await progress(root, "record", "refunds", "proved")).err, /covering: lib\.ts, lib\.spec\.lean, other\.ts\.\n$/);
  // The two files and the first file's Lean companion are now covered.
  assert.ok(await issueReceipt(root, "lemmascript", "trust", 0, [{ path: "lib.ts", folder: false }, { path: "other.ts", folder: false }]));
  const proved = await progress(root, "record", "refunds", "proved");
  assert.equal(proved.code, 0, proved.err);
});

test("proved for TLA+ needs a passing TLC verdict on the model, not a receipt from before verdicts were recorded", native, async t => {
  const root = await project(t, true);
  await mkdir(join(root, "models", "tla", "Handshake"), { recursive: true });
  await writeFile(join(root, "models", "tla", "Handshake", "HandshakeSpec.tla"), "---- MODULE HandshakeSpec ----\n====\n");
  await writeFile(join(root, "models", "tla", "Handshake", "Run.tla"), "---- MODULE Run ----\n====\n");
  await writeFile(join(root, "models", "tla", "Handshake", "Run.cfg"), "INIT Init\n");
  await planLinking(root, "refunds", ["models/tla/Handshake/HandshakeSpec.tla"]);
  await seed(root, atAttack("refunds", ["tla"]));
  const receipt = join(root, ".pdd-kit", "state", "receipts", "tla-tlc.json");
  // A receipt as pdd-kit wrote one before a TLC run's exit code was its verdict: exit 0 whatever TLC found.
  await mkdir(dirname(receipt), { recursive: true });
  await writeFile(receipt, JSON.stringify({ backend: "tla", tool: "tlc", exitCode: 0, worktree: await worktreeState(root), targets: [{ path: "models/tla/Handshake", folder: true }], at }));
  assert.match((await progress(root, "record", "refunds", "proved")).err, /no run of pdd-kit tool tla tlc is recorded/);
  assert.ok(await issueReceipt(root, "tla", "tlc", 1, [{ path: "models/tla/Handshake/Run.tla", folder: false }, { path: "models/tla/Handshake/Run.cfg", folder: false }]));
  assert.match((await progress(root, "record", "refunds", "proved")).err, /the last run of pdd-kit tool tla tlc failed \(exit 1\)/);
  assert.ok(await issueReceipt(root, "tla", "tlc", 0, [{ path: "models/tla/Handshake/Run.tla", folder: false }, { path: "models/tla/Handshake/Run.cfg", folder: false }]));
  const proved = await progress(root, "record", "refunds", "proved");
  assert.equal(proved.code, 0, proved.err);
});

test("proved takes the passing runs of each set of targets together, and a later run of the same targets replaces the earlier", native, async t => {
  const root = await project(t, true);
  for (const crate of ["a", "b"]) {
    await mkdir(join(root, "crates", crate, "src"), { recursive: true });
    await writeFile(join(root, "crates", crate, "src", "lib.rs"), `fn ${crate}() {}\n`);
  }
  await planLinking(root, "refunds", ["crates/a/src/lib.rs", "crates/b/src/lib.rs"]);
  await seed(root, atAttack("refunds"));
  assert.ok(await issueReceipt(root, "verus", "trust", 0, [{ path: "crates/a", folder: true }]));
  assert.ok(await issueReceipt(root, "verus", "trust", 0, [{ path: "crates/b", folder: true }]));
  assert.ok(await issueReceipt(root, "verus", "trust", 1, [{ path: "crates/b", folder: true }]));
  const refused = await progress(root, "record", "refunds", "proved");
  assert.equal(refused.code, 1, refused.out);
  assert.equal(refused.err, "proved wasn't recorded: proved needs a passing run of pdd-kit tool verus trust covering: crates/b/src/lib.rs.\n");
  // The same targets named twice are the same set, whose run replaces the earlier one.
  assert.ok(await issueReceipt(root, "verus", "trust", 0, [{ path: "crates/b", folder: true }, { path: "crates/b", folder: true }]));
  assert.equal((await readReceipt(root, "verus", "trust"))!.runs.length, 2);
  const proved = await progress(root, "record", "refunds", "proved");
  assert.equal(proved.code, 0, proved.err);
});

test("proved needs a plan whose formal specs link the files it proves", native, async t => {
  const root = await project(t, true);
  await seed(root, atAttack("refunds"));
  assert.ok(await issueReceipt(root, "verus", "trust", 0, [{ path: "", folder: true }]));
  const missing = await progress(root, "record", "refunds", "proved");
  assert.equal(missing.code, 1);
  assert.match(missing.err, /pdd-kit can't read plans\/refunds\.md, whose formal specs link the files the proof is of/);
  await planLinking(root, "refunds", []);
  assert.match((await progress(root, "record", "refunds", "proved")).err, /refunds\.md's formal specs link no file of the project, so pdd-kit can't tell which files the proof ran on: link each file the plan proves/);
});

function helpOf(backend: string, tool: string): ToolHelp {
  const help = (registry.find(entry => entry.id === backend)!.tools as Record<string, { help?: ToolHelp | ((backendId: string) => ToolHelp) }>)[tool]!.help!;
  return typeof help === "function" ? help(backend) : help;
}

test("a gate's run is bound to what it was given to check: its files, Verus's crate, TLC's module and configuration, and nothing outside the project", () => {
  const root = resolve("/p");
  const src = join(root, "src");
  assert.deepEqual(checkedTargets("lemmascript", "trust", ["--root", "x", "a.ts", "b.test.ts"], helpOf("lemmascript", "trust"), src, root),
    [{ path: "src/a.ts", folder: false }, { path: "src/b.test.ts", folder: false }], "the files, never an option's value");
  assert.deepEqual(checkedTargets("lemmascript", "trust", ["../../etc/a.ts", resolve("/elsewhere/b.ts"), "."], helpOf("lemmascript", "trust"), root, root), [], "nothing outside the project, and no file at its top");
  assert.deepEqual(checkedTargets("pulse-c", "trust", ["--run", "out", "ring.c", "--spec", "pal_specs.h", "--spec-out", "specifications"], helpOf("pulse-c", "trust"), root, root), [{ path: "ring.c", folder: false }, { path: "pal_specs.h", folder: false }]);
  assert.deepEqual(checkedTargets("verus", "trust", ["--crate", "crates/k", "--files", "src/a.rs"], helpOf("verus", "trust"), root, root), [{ path: "crates/k/src/a.rs", folder: false }]);
  assert.deepEqual(checkedTargets("verus", "trust", ["--crate", "crates/k", "--files", "../sibling/src/a.rs"], helpOf("verus", "trust"), root, root), []);
  assert.deepEqual(checkedTargets("verus", "trust", ["--crate", "crates/k", "--crate", "."], helpOf("verus", "trust"), root, root), [{ path: "crates/k", folder: true }], "Verus reads the first --crate, never the last");
  assert.deepEqual(checkedTargets("verus", "trust", [], helpOf("verus", "trust"), src, root), [{ path: "src", folder: true }], "the crate it ran in");
  assert.deepEqual(checkedTargets("verus", "trust", [], helpOf("verus", "trust"), root, root), [{ path: "", folder: true }], "the project's top");
  assert.deepEqual(checkedTargets("tla", "tlc", ["models/tla/H/MCH.tla", "-workers", "2"], helpOf("tla", "tlc"), root, root), [{ path: "models/tla/H/MCH.tla", folder: false }, { path: "models/tla/H/MCH.cfg", folder: false }]);
  // TLC's own reading of its arguments names the spec, never --config's value, and the run is bound only when the
  // configuration TLC read is the project's too, so the files' fingerprint covers it.
  assert.deepEqual(checkedTargets("tla", "tlc", ["--config", "other/MC.tla", "models/tla/H/MCH.tla"], helpOf("tla", "tlc"), root, root), [], "a module is not a configuration");
  assert.deepEqual(checkedTargets("tla", "tlc", ["--config", "models/tla/cfg/MCH.cfg", "models/tla/H/MCH.tla"], helpOf("tla", "tlc"), root, root), [{ path: "models/tla/H/MCH.tla", folder: false }, { path: "models/tla/cfg/MCH.cfg", folder: false }], "a configuration of the project elsewhere");
  assert.deepEqual(checkedTargets("tla", "tlc", ["--config", resolve("/elsewhere/MCH.cfg"), "models/tla/H/MCH.tla"], helpOf("tla", "tlc"), root, root), [], "a configuration outside the project binds nothing");
  assert.deepEqual(checkedTargets("tla", "tlc", ["--config", "../MCH.cfg", "models/tla/H/MCH.tla"], helpOf("tla", "tlc"), root, root), [], "nor one just above it");
});

test("a new ignored Go sibling invalidates a passing package receipt even when Git sees no change", native, async t => {
  const root = await project(t, true);
  await writeFile(join(root, ".gitignore"), "generated.go\n");
  await writeFile(join(root, "fees.go"), "package fees\n");
  await planLinking(root, "fees", ["fees.go"]);
  await seed(root, atAttack("fees", ["gobra"]));
  assert.ok(await issueReceipt(root, "gobra", "trust", 0, [{ path: "fees.go", folder: false }]));
  await writeFile(join(root, "generated.go"), "package fees\n");
  const refused = await progress(root, "record", "fees", "proved");
  assert.equal(refused.code, 1, refused.out);
  assert.match(refused.err, /gobra trust/);
  await rm(join(root, "generated.go"));
  const accepted = await progress(root, "record", "fees", "proved");
  assert.equal(accepted.code, 0, accepted.err);
});

test("a Gobra receipt credits the named file only when the fingerprint covers its package and refutations", native, async t => {
  const root = await project(t, true);
  const pkg = join(root, "fees");
  await mkdir(pkg);
  const dependencies = ["go.mod", "fees/other.go", "fees/spec.gobra", "fees/fees_spots_test.go", "fees/fees_refute_wrong.go"];
  for (const path of ["fees/fees.go", ...dependencies]) await writeFile(join(root, path), "");
  const targets = await receiptTargets("gobra", "trust", ["fees.go"], helpOf("gobra", "trust"), pkg, root);
  assert.deepEqual(targets, [{ path: "fees/fees.go", folder: false }]);
  assert.deepEqual(await unboundFilesIn(root)("gobra", targets), []);
  for (const path of dependencies) {
    await writeFile(join(root, ".gitignore"), path + "\n");
    assert.deepEqual(await unboundFilesIn(root)("gobra", targets), [path]);
  }
});

test("a receipt binds targets through a link above the project, never through one inside it", async t => {
  const linked = await project(t, true);
  const root = await realpath(linked);
  assert.notEqual(root, linked);
  assert.deepEqual(await receiptTargets("verus", "trust", [], helpOf("verus", "trust"), linked, root), [{ path: "", folder: true }]);
  const model = join(linked, "model");
  await mkdir(model);
  await writeFile(join(model, "Main.tla"), "---- MODULE Main ----\n====\n");
  await writeFile(join(model, "Main.cfg"), "INIT Init\n");
  assert.deepEqual(await receiptTargets("tla", "tlc", ["Main.tla"], helpOf("tla", "tlc"), model, root), [{ path: "model/Main.tla", folder: false }, { path: "model/Main.cfg", folder: false }]);
  await symlink(model, join(linked, "alias"), "junction");
  const bound = async (...files: string[]) => unboundFilesIn(root)("pulse-c", await receiptTargets("pulse-c", "trust", files, helpOf("pulse-c", "trust"), linked, root));
  assert.deepEqual(await bound(join(linked, "lib.rs")), []);
  assert.deepEqual(await bound(join(linked, "lib.rs"), "alias/Main.tla"), ["alias/Main.tla"]);
});

test("a run's targets bind only files the fingerprint reads: a TLC run's spec and configuration, and a file given to check, that git reads as files", { skip: needsNativeAddon || process.platform === "win32" }, async t => {
  const root = await project(t, true);
  const model = join(root, "models", "tla", "H");
  await mkdir(model, { recursive: true });
  await writeFile(join(model, "MCH.tla"), "---- MODULE MCH ----\n====\n");
  await writeFile(join(model, "MCH.cfg"), "INIT Init\n");
  const targets = await receiptTargets("tla", "tlc", ["models/tla/H/MCH.tla"], helpOf("tla", "tlc"), root, root);
  assert.deepEqual(targets, [{ path: "models/tla/H/MCH.tla", folder: false }, { path: "models/tla/H/MCH.cfg", folder: false }]);
  const unbound = () => unboundFilesIn(root)("tla", targets);
  assert.deepEqual(await unbound(), [], "both files git reads");
  assert.deepEqual(await receiptTargets("tla", "tlc", ["models/tla/H/MCH.tla", "-config", "models/tla/H/MCH.cfg"], helpOf("tla", "tlc"), root, root), [], "TLC's own -config, which tla tlc refuses, binds nothing");
  await writeFile(join(root, ".gitignore"), "*.cfg\n");
  assert.deepEqual(await unbound(), ["models/tla/H/MCH.cfg"], "a configuration git ignores isn't bound");
  await writeFile(join(root, ".gitignore"), "");
  await writeFile(join(root, "real.cfg"), "INIT Init\n");
  await rm(join(model, "MCH.cfg"));
  await symlink(join(root, "real.cfg"), join(model, "MCH.cfg"));
  assert.deepEqual(await unbound(), ["models/tla/H/MCH.cfg"], "nor a configuration that is a link, whose target the fingerprint doesn't read");
  await writeFile(join(root, "kept.ts"), "export const a = 1;\n");
  await writeFile(join(root, "ignored.ts"), "export const b = 1;\n");
  await writeFile(join(root, ".gitignore"), "ignored.ts\n");
  assert.deepEqual(await unboundFilesIn(root)("lemmascript", [{ path: "kept.ts", folder: false }, { path: "ignored.ts", folder: false }]), ["ignored.ts"], "nor a file git ignores");
});

test("a file reached through a folder that is a link binds nothing, though git still lists it", { skip: needsNativeAddon || process.platform === "win32" }, async t => {
  const root = await project(t, true);
  const model = join(root, "models", "tla", "H");
  await mkdir(model, { recursive: true });
  await writeFile(join(model, "Main.tla"), "---- MODULE Main ----\n====\n");
  await writeFile(join(model, "Main.cfg"), "INIT Init\n");
  execFileSync("git", ["-C", root, "add", "models"]);
  const targets = await receiptTargets("tla", "tlc", ["models/tla/H/Main.tla"], helpOf("tla", "tlc"), root, root);
  assert.deepEqual(await unboundFilesIn(root)("tla", targets), []);
  // The tracked folder becomes a link to a folder outside the project: git's index still lists its files, but the
  // fingerprint reads only the link's text, so what TLC reads there could change unseen.
  const outside = temporary("pdd-kit-outside-model-");
  t.after(() => rm(outside, { recursive: true, force: true }));
  await writeFile(join(outside, "Main.tla"), "---- MODULE Main ----\n====\n");
  await writeFile(join(outside, "Main.cfg"), "INIT Init\n");
  await rm(model, { recursive: true });
  await symlink(outside, model, "dir");
  assert.deepEqual(await unboundFilesIn(root)("tla", targets), ["models/tla/H/Main.cfg", "models/tla/H/Main.tla"], "a folder that is a link binds nothing");
});

test("a passing run leaves no receipt when git ignores a file of its unit, and says which file and what to do", native, async t => {
  const cases: { backend: string; files: Record<string, string>; ignored: string; args: string[] }[] = [
    { backend: "lemmascript", files: { "src/fees.ts": "export const a = 1;\n", "src/fees.proof.lean": "" }, ignored: "src/fees.proof.lean", args: ["src/fees.ts"] },
    { backend: "lemmascript", files: { "src/fees.ts": "//@ lean-module Named\n", "src/Named.spec.lean": "" }, ignored: "src/Named.spec.lean", args: ["src/fees.ts"] },
    { backend: "lemmascript", files: { "src/fees.ts": "", "src/fees.test.ts": "" }, ignored: "src/fees.ts", args: ["src/fees.test.ts"] },
    { backend: "lemmascript", files: { "src/fees.ts": "", "src/tax.ts": "" }, ignored: "src/tax.ts", args: ["src/fees.ts", "src/tax.ts"] },
    { backend: "verus", files: { "k/Cargo.toml": "", "k/src/lib.rs": "mod made;\n", "k/src/made.rs": "" }, ignored: "k/src/made.rs", args: ["--crate", "k"] },
    { backend: "verus", files: { "k/Cargo.toml": "", "k/src/lib.rs": "mod made;\n", "k/src/made.rs": "" }, ignored: "k/src/made.rs", args: ["--crate", "k", "--files", "src/lib.rs"] },
  ];
  for (const { backend, files, ignored, args } of cases) {
    const root = await project(t, true);
    await seed(root, atAttack("refunds", [backend]));
    for (const [file, text] of Object.entries({ ...files, "k/target/debug/out.rs": "", ".gitignore": "target/\n" })) {
      await mkdir(dirname(join(root, file)), { recursive: true });
      await writeFile(join(root, file), text);
    }
    const passing = [withFakeGates(backend, { trust: 0, ready: 0 })];
    const kept = await tool(root, passing, backend, "trust", ...args);
    assert.equal(kept.err, "", `${ignored}: with every file read by git, the run is recorded and nothing is said`);
    const receipt = await readReceipt(root, backend, "trust");
    assert.equal(receipt?.runs.length, 1, ignored);
    await writeFile(join(root, ".gitignore"), `target/\n${ignored}\n`);
    const passed = await tool(root, passing, backend, "trust", ...args);
    assert.deepEqual({ code: passed.code, out: passed.out }, { code: kept.code, out: kept.out }, "the gate's output and exit code are its own");
    assert.equal(passed.err, `pdd-kit didn't record this run for the progress record: git doesn't read ${ignored}, a file of the unit, as a file of the project (git ignores it, or it is a link or outside the project), so a later change to it couldn't be seen.\n${backend} trust ran, and its output and exit code stand, but the run can't count toward proved. Let git track the file, or take it out of the unit, then run the check again.\n`);
    const unbound = (await readReceipt(root, backend, "trust"))!.runs;
    assert.deepEqual(unbound.map(run => [run.exitCode, run.worktree, run.targets]), [[0, undefined, receipt!.runs[0]!.targets]], "a receipt with no fingerprint, which shows nothing proven");
    const failed = await tool(root, [withFakeGates(backend, { trust: 1, ready: 0 })], backend, "trust", ...args);
    assert.equal(failed.err, "", "a failed run needs no fingerprint");
    const runs = (await readReceipt(root, backend, "trust"))!.runs;
    assert.deepEqual(runs.map(run => run.exitCode), [1], "and replaces the earlier pass on the same files");
  }
});

test("a Verus crate's receipt needs git to read every Rust file of the crate as a file, not those of a package inside it", { skip: noLinks }, async t => {
  const root = await project(t, true);
  for (const file of ["k/Cargo.toml", "k/src/lib.rs", "k/fuzz/Cargo.toml", "k/fuzz/made.rs", "real.rs"]) {
    await mkdir(dirname(join(root, file)), { recursive: true });
    await writeFile(join(root, file), "");
  }
  await writeFile(join(root, ".gitignore"), "k/fuzz/made.rs\n");
  const crate = [{ path: "k", folder: true }];
  assert.deepEqual(await unboundFilesIn(root)("verus", crate), []);
  assert.deepEqual(await unboundFilesIn(root)("verus", [{ path: "k/fuzz", folder: true }]), ["k/fuzz/made.rs"]);
  await symlink(join(root, "real.rs"), join(root, "k", "src", "linked.rs"));
  assert.deepEqual(await unboundFilesIn(root)("verus", crate), ["k/src/linked.rs"]);
  execFileSync("git", ["-C", root, "add", "k/src/linked.rs"]);
  assert.deepEqual(await unboundFilesIn(root)("verus", crate), ["k/src/linked.rs"]);
  await rm(join(root, "k", "src", "linked.rs"));
  await writeFile(join(root, ".gitignore"), "k/src/made.rs\n");
  await writeFile(join(root, "k", "src", "made.rs"), "");
  for (const target of [{ path: "k/src", folder: true }, { path: "k/src/lib.rs", folder: false }]) {
    assert.deepEqual(await unboundFilesIn(root)("verus", [target]), ["k/src/made.rs"], "a target below the crate's top is of the whole crate");
  }
});

test("a folder in a Verus crate counts by where its Rust files are: linked from outside the project, in a repository of its own, in the project, or built by Cargo", { skip: noLinks }, async t => {
  const root = await project(t, true);
  const outside = await project(t);
  const write = async (file: string) => {
    await mkdir(dirname(file), { recursive: true });
    await writeFile(file, "");
  };
  for (const file of ["k/Cargo.toml", "k/src/lib.rs", "shared/used.rs"]) await write(join(root, file));
  await write(join(outside, "code", "deep", "made.rs"));
  await write(join(outside, "notes", "read.md"));
  const unbound = async () => await unboundFilesIn(root)("verus", [{ path: "k", folder: true }]);
  await symlink(join(root, "shared"), join(root, "k", "src", "shared"), "junction");
  await symlink(join(outside, "notes"), join(root, "k", "notes"), "junction");
  assert.deepEqual(await unbound(), [], "a link to a folder git reads, and one to a folder with no Rust file");
  await symlink(join(outside, "code"), join(root, "k", "src", "made"), "junction");
  assert.deepEqual(await unbound(), ["k/src/made"]);
  await rm(join(root, "k", "src", "made"));
  execFileSync("git", ["init", "-q", join(root, "k", "src", "nested")]);
  await write(join(root, "k", "src", "nested", "mod.rs"));
  assert.deepEqual(await unbound(), ["k/src/nested/mod.rs"]);
  await rm(join(root, "k", "src", "nested"), { recursive: true });
  await writeFile(join(root, ".gitignore"), "/k/build\n");
  await write(join(root, "k", "build", "debug", "out", "private.rs"));
  assert.deepEqual(await unbound(), ["k/build/debug/out/private.rs"]);
  await write(join(root, "k", "build", ".rustc_info.json"));
  assert.deepEqual(await unbound(), [], "the build folder a project's Cargo settings name holds no source");
  await symlink(join(root, "k", "Cargo.toml"), join(root, "shared", "Cargo.toml"));
  assert.deepEqual(await unbound(), [], "a linked manifest elsewhere is no part of this crate");
});

test("a crate's file counts as read under any spelling that opens it, and a hidden folder, or one that can't be entered, holds none of its modules", { skip: noLinks }, async t => {
  const root = await project(t, true);
  const outside = await project(t);
  await writeFile(join(outside, "made.rs"), "");
  await writeFile(join(root, "caf\u00e9.rs"), "");
  execFileSync("git", ["-C", root, "add", "."]);
  const unbound = async () => await unboundFilesIn(root)("verus", [{ path: "", folder: true }]);
  await rename(join(root, "lib.rs"), join(root, "Lib.rs"));
  await rename(join(root, "caf\u00e9.rs"), join(root, "cafe\u0301.rs"));
  const oneName = existsSync(join(root, "lib.rs"));
  if (oneName) assert.deepEqual(await unbound(), []);
  await writeFile(join(root, ".gitignore"), "/data\n/.direnv\n");
  await mkdir(join(root, ".direnv"));
  await symlink(outside, join(root, ".direnv", "inputs"), "junction");
  await mkdir(join(root, "data"));
  await writeFile(join(root, "data", "row.rs"), "");
  assert.deepEqual(await unbound(), ["data/row.rs"]);
  if (process.platform === "win32" || process.getuid?.() === 0) return;
  try {
    await chmod(join(root, "data"), 0o000);
    assert.deepEqual(await unbound(), []);
    await chmod(join(root, "data"), 0o100);
    assert.deepEqual(await unbound(), ["data"], "a build can open a module by name in a folder it can enter");
  } finally {
    await chmod(join(root, "data"), 0o700);
  }
});

test("a LemmaScript file that isn't text can't tell which Lean files it names, so its run isn't recorded as proven", native, async t => {
  const root = await project(t, true);
  await seed(root, atAttack("fees", ["lemmascript"]));
  await writeFile(join(root, "fees.ts"), Buffer.from("//@ lean-module Named\n// caf\xe9\n", "latin1"));
  await writeFile(join(root, "Named.proof.lean"), "");
  await writeFile(join(root, ".gitignore"), "Named.proof.lean\n");
  const passed = await tool(root, [withFakeGates("lemmascript", { trust: 0, ready: 0 })], "lemmascript", "trust", "fees.ts");
  assert.equal(passed.code, 0);
  assert.match(passed.err, /^pdd-kit couldn't record this run for the progress record: fees\.ts can't be read as text, so which Lean files it names can't be told\n/);
  assert.equal(await readReceipt(root, "lemmascript", "trust"), undefined);
});

test("proved reads the project once however many runs its receipt keeps, and names the file after a failed run and an unrecorded pass", native, async t => {
  const root = await project(t, true);
  await planLinking(root, "fees", ["lib.rs"]);
  let starts = 0;
  const count = () => { starts++; };
  subscribe("child_process", count);
  t.after(() => { unsubscribe("child_process", count); });
  const startsToProve = async (files: number) => {
    await seed(root, atAttack("fees"));
    for (let at = 0; at < files; at++) {
      await writeFile(join(root, `m${at}.rs`), "");
      await writeFile(join(root, `made${at}.rs`), "");
    }
    await writeFile(join(root, ".gitignore"), "");
    for (let at = 0; at < files; at++) assert.ok(await issueReceipt(root, "verus", "trust", 0, [{ path: `m${at}.rs`, folder: false }]));
    assert.ok(await issueReceipt(root, "verus", "trust", 0, [{ path: "", folder: true }]));
    starts = 0;
    await recordStep(root, "fees", "proved");
    return starts;
  };
  const one = await startsToProve(1);
  assert.equal(await startsToProve(30), one, "no git process for each run or file, since the record's lock is held meanwhile");
  await seed(root, atAttack("fees"));
  await rm(join(root, ".pdd-kit", "state", "receipts"), { recursive: true });
  await tool(root, [withFakeGates("verus", { trust: 1, ready: 0 })], "verus", "trust");
  await writeFile(join(root, ".gitignore"), "m7.rs\n");
  await tool(root, [withFakeGates("verus", { trust: 0, ready: 0 })], "verus", "trust");
  await expectRefusal(root, "fees", "proved", /pdd-kit tool verus trust passed, but git doesn't read m7\.rs, a file of the unit/);
});

test("a passing run given a file outside the project leaves no receipt that leaves the file out", native, async t => {
  const root = await project(t, true);
  const outside = await project(t, true);
  await seed(root, atAttack("fees", ["lemmascript"]));
  await writeFile(join(root, "fees.ts"), "");
  const passed = await tool(root, [withFakeGates("lemmascript", { trust: 0, ready: 0 })], "lemmascript", "trust", "fees.ts", join(outside, "tax.ts"));
  assert.equal(passed.code, 0);
  assert.match(passed.err, /^pdd-kit didn't record this run for the progress record: git doesn't read \S*tax\.ts, a file of the unit, /);
  assert.equal((await readReceipt(root, "lemmascript", "trust"))?.runs[0]?.worktree, undefined);
  const only = await tool(root, [withFakeGates("lemmascript", { trust: 0, ready: 0 })], "lemmascript", "trust", join(outside, "tax.ts"));
  assert.match(only.err, /^pdd-kit didn't record this run/);
});

test("the fix for a file git doesn't read never has git track a secret or one person's settings, and has it track any other", native, async t => {
  const root = await project(t, true);
  await seed(root, atAttack("fees"));
  await writeFile(join(root, ".gitignore"), ".env\n*.user\nmade.txt\n");
  for (const file of [".env", "app.csproj.user", "made.txt"]) await writeFile(join(root, file), "");
  const fixFor = async (...files: string[]) => (await tool(root, [withFakeGates("verus", { trust: 0, ready: 0 }, () => files.map(file => join(root, file)))], "verus", "trust")).err.split("the run can't count toward proved. ")[1];
  assert.equal(await fixFor(".env"), "Take .env out of what the unit reads, and don't let git track it, since it can hold secrets, then run the check again.\n");
  assert.equal(await fixFor("app.csproj.user"), "Move what the build needs from app.csproj.user, one person's Visual Studio settings, which MSBuild reads, into the project file, and remove it, then run the check again.\n");
  assert.equal(await fixFor("made.txt"), "Let git track the file, or take it out of the unit, then run the check again.\n");
  assert.match((await fixFor(".env", "made.txt"))!, /^Take \.env out of .*\. Let git track the file, or take it out of the unit, then run the check again\.\n$/);
  await writeFile(join(root, ".gitignore"), "");
  assert.equal(await fixFor("app.csproj.user"), undefined, "one git reads is bound");
});

test("a passing run binds what its gate read outside the unit: a file git ignores there leaves nothing proven, and one it reads makes a later change stale", native, async t => {
  const root = await project(t, true);
  await planLinking(root, "fees", ["k/src/lib.rs"]);
  await seed(root, atAttack("fees"));
  for (const file of ["k/Cargo.toml", "k/src/lib.rs", "shared/out.rs"]) {
    await mkdir(dirname(join(root, file)), { recursive: true });
    await writeFile(join(root, file), "");
  }
  const outside = await project(t);
  await writeFile(join(outside, "far.rs"), "");
  const run = (...read: string[]) => tool(root, [withFakeGates("verus", { trust: 0, ready: 0 }, () => read)], "verus", "trust", "--crate", "k");
  await writeFile(join(root, ".gitignore"), "shared/\n");
  const ignored = await run(join(root, "k", "src", "lib.rs"), join(root, "shared", "out.rs"));
  assert.equal(ignored.code, 0);
  assert.match(ignored.err, /^pdd-kit didn't record this run for the progress record: git doesn't read shared\/out\.rs, a file of the unit/);
  await expectRefusal(root, "fees", "proved", /pdd-kit tool verus trust passed, but git doesn't read shared\/out\.rs, a file of the unit/);
  await writeFile(join(root, ".gitignore"), "");
  assert.match((await run(join(outside, "far.rs"))).err, /git doesn't read \S*far\.rs, a file of the unit/, "a file outside the project");
  assert.equal((await run(join(root, "k", "src", "lib.rs"), join(root, "shared", "out.rs"))).err, "");
  assert.deepEqual((await readReceipt(root, "verus", "trust"))?.runs[0]?.files?.read, ["k/src/lib.rs", "shared/out.rs"]);
  await writeFile(join(root, "shared", "out.rs"), "fn changed() {}\n");
  await expectRefusal(root, "fees", "proved", /the project's files changed/);
  await writeFile(join(root, "shared", "out.rs"), "");
  await recordStep(root, "fees", "proved");
});

test("a compile_commands.json git ignores neither stops a passing C run's receipt nor blocks proved, and one git reads makes a later change stale", { skip: noLinks }, async t => {
  const root = await project(t, true);
  const outside = await project(t);
  await writeFile(join(outside, "compile_commands.json"), "[]");
  await writeFile(join(root, "ring.c"), "");
  await planLinking(root, "ring", ["ring.c"]);
  const fake = withFakeGates("pulse-c", { trust: 0, ready: 0 }, () => [join(root, "ring.c")]);
  const real = fake.tools.trust as BackendGate;
  const database = join(root, "compile_commands.json");
  const trust: BackendGate = { ...real, run: async (args, signal) => ({ ...await real.run(args, signal), generated: [database] }) };
  const run = () => tool(root, [{ ...fake, tools: { ...fake.tools, trust } }], "pulse-c", "trust", "--run", "out", "ring.c");
  const bound = async () => (await readReceipt(root, "pulse-c", "trust"))?.runs[0]?.files?.read;
  await writeFile(join(root, ".gitignore"), "compile_commands.json\n");
  for (const place of ["a file", "a link out of the project"]) {
    await seed(root, atAttack("ring", ["pulse-c"]));
    await rm(database, { force: true });
    if (place === "a file") await writeFile(database, "[]");
    else await symlink(join(outside, "compile_commands.json"), database);
    assert.equal((await run()).err, "", place);
    assert.deepEqual(await bound(), ["ring.c"], place);
    await recordStep(root, "ring", "proved");
  }
  await seed(root, atAttack("ring", ["pulse-c"]));
  await rm(database);
  await writeFile(database, "[]");
  await writeFile(join(root, ".gitignore"), "");
  assert.equal((await run()).err, "");
  assert.deepEqual(await bound(), ["ring.c", "compile_commands.json"]);
  await writeFile(database, "[{}]");
  await expectRefusal(root, "ring", "proved", /the project's files changed/);
  await writeFile(database, "[]");
  await recordStep(root, "ring", "proved");
});

test("a place a passing run found nothing at blocks proved once a file git ignores is there, and a file git reads there makes the run stale", native, async t => {
  const root = await project(t, true);
  await planLinking(root, "fees", ["lib.rs"]);
  await seed(root, atAttack("fees"));
  await writeFile(join(root, ".gitignore"), ".cargo/\n");
  const settings = join(root, ".cargo", "config.toml");
  const run = () => tool(root, [withFakeGates("verus", { trust: 0, ready: 0 }, () => [join(root, "lib.rs")], [settings, join(root, "rust-toolchain.toml")])], "verus", "trust");
  assert.equal((await run()).err, "");
  assert.deepEqual((await readReceipt(root, "verus", "trust"))?.runs[0]?.files, { read: ["lib.rs"], absent: [".cargo/config.toml", "rust-toolchain.toml"] });
  await mkdir(dirname(settings));
  await writeFile(settings, "");
  await expectRefusal(root, "fees", "proved", /git doesn't read \.cargo\/config\.toml, a file of the unit/);
  assert.match((await run()).err, /git doesn't read \.cargo\/config\.toml, a file of the unit/, "nor is a new run recorded with it");
  await rm(settings);
  assert.equal((await run()).err, "");
  await writeFile(join(root, "rust-toolchain.toml"), "");
  await expectRefusal(root, "fees", "proved", /the project's files changed/);
  await rm(join(root, "rust-toolchain.toml"));
  await recordStep(root, "fees", "proved");
});

test("a receipt keeps one list for the runs that read the same files, and gives each run its own", native, async t => {
  const root = await project(t, true);
  await seed(root, atAttack("fees"));
  for (const file of ["a.rs", "b.rs", "c.rs"]) assert.ok(await issueReceipt(root, "verus", "trust", 0, [{ path: file, folder: false }], undefined, undefined, file === "c.rs" ? ["c.rs"] : ["lib.rs", "b.rs"], ["build.rs"]));
  const kept = JSON.parse(await readFile(join(root, ".pdd-kit", "state", "receipts", "verus-trust.json"), "utf8")) as { files: unknown[] };
  assert.equal(kept.files.length, 2);
  assert.deepEqual((await readReceipt(root, "verus", "trust"))?.runs.map(run => [run.targets[0]!.path, run.files]), [
    ["c.rs", { read: ["c.rs"], absent: ["build.rs"] }], ["b.rs", { read: ["lib.rs", "b.rs"], absent: ["build.rs"] }], ["a.rs", { read: ["lib.rs", "b.rs"], absent: ["build.rs"] }],
  ]);
});

test("a passing receipt that doesn't say which files its run read, as an earlier pdd-kit left it, shows nothing proven until the run is made again", native, async t => {
  const root = await project(t, true);
  await planLinking(root, "fees", ["lib.rs"]);
  await seed(root, atAttack("fees"));
  assert.ok(await leaveReceipt(root, "verus", "trust", 0, [{ path: "", folder: true }]));
  assert.equal((await readReceipt(root, "verus", "trust"))?.runs[0]?.files, undefined);
  await expectRefusal(root, "fees", "proved", /pdd-kit tool verus trust passed, but its receipt doesn't say which files it read, as an earlier pdd-kit's doesn't, .*run it again/);
  assert.equal((await tool(root, [withFakeGates("verus", { trust: 0, ready: 0 })], "verus", "trust")).err, "");
  await recordStep(root, "fees", "proved");
});

test("a gate that can't tell which files it read leaves its verdict standing and no receipt that shows a proof", native, async t => {
  const root = await project(t, true);
  await seed(root, atAttack("fees"));
  const ran = await tool(root, [withFakeGates("verus", { trust: 0, ready: 0 }, () => { throw new Error("rustc left no dependency file"); })], "verus", "trust");
  assert.equal(ran.code, 0);
  assert.match(ran.err, /^pdd-kit couldn't record this run for the progress record: rustc left no dependency file\nverus trust ran, and its output and exit code stand/);
  assert.equal(await readReceipt(root, "verus", "trust"), undefined);
});

test("proved names an unbound file only of a run on this plan's files, never of an unrelated crate's", native, async t => {
  const root = await project(t, true);
  for (const file of ["k/Cargo.toml", "k/src/lib.rs", "j/Cargo.toml", "j/src/lib.rs", "j/src/made.rs"]) {
    await mkdir(dirname(join(root, file)), { recursive: true });
    await writeFile(join(root, file), "");
  }
  await writeFile(join(root, ".gitignore"), "made.rs\n");
  await planLinking(root, "k", ["k/src/lib.rs"]);
  await seed(root, atAttack("k"));
  const passing = [withFakeGates("verus", { trust: 0, ready: 0 })];
  assert.equal((await tool(root, passing, "verus", "trust", "--crate", "k")).err, "");
  assert.match((await tool(root, passing, "verus", "trust", "--crate", "j")).err, /j\/src\/made\.rs/);
  await writeFile(join(root, "k", "src", "lib.rs"), "fn changed() {}\n");
  await expectRefusal(root, "k", "proved", /the project's files changed since pdd-kit tool verus trust last passed/);
  await writeFile(join(root, "k", "src", "made.rs"), "");
  assert.match((await tool(root, passing, "verus", "trust", "--crate", "k")).err, /k\/src\/made\.rs/);
  await expectRefusal(root, "k", "proved", /git doesn't read k\/src\/made\.rs, a file of the unit/);
  await rm(join(root, "k", "src", "made.rs"));
  assert.equal((await tool(root, passing, "verus", "trust", "--crate", "k")).err, "");
  await recordStep(root, "k", "proved");
});

test("a passing run on a configuration outside the project, or on a crate named through a link or elsewhere, says why it isn't recorded", { skip: noLinks }, async t => {
  const root = await project(t, true);
  const outside = await project(t);
  await seed(root, atAttack("fees", ["verus", "tla"]));
  for (const file of ["k/Cargo.toml", "k/src/lib.rs", "m/Main.tla", "m/Main.cfg"]) {
    await mkdir(dirname(join(root, file)), { recursive: true });
    await writeFile(join(root, file), "");
  }
  await writeFile(join(outside, "Main.cfg"), "");
  await symlink(join(root, "k"), join(root, "linked"), "junction");
  const tla = registry.find(entry => entry.id === "tla")!;
  const tlc: BackendGate = { describe: "Checks nothing.", help: helpOf("tla", "tlc"), run: async () => ({ text: "PASS", exitCode: 0, read: async () => ({ read: [], sought: [] }) }) };
  const gates = [withFakeGates("verus", { trust: 0, ready: 0 }), { ...tla, tools: { ...tla.tools, tlc } }];
  const said = async (...words: string[]) => (await tool(root, gates, ...words)).err;
  assert.match(await said("tla", "tlc", "--config", join(outside, "Main.cfg"), "m/Main.tla"), /^pdd-kit didn't record this run for the progress record: git doesn't read \S*Main\.cfg, a file of the unit, .* outside the project/);
  assert.equal(await said("tla", "tlc", "--config", "m/Main.cfg", "m/Main.tla"), "");
  assert.match(await said("verus", "trust", "--crate", "linked"), /^pdd-kit didn't record this run for the progress record: the crate linked is reached through a link, .*\n.* Name the crate by its own folder, k from the project's top\.\n$/);
  assert.match(await said("verus", "trust", "--crate", outside), /the crate \S+ is outside the project/);
  assert.match(await said("verus", "trust", "--crate", "k", "--files", "src/lib.md"), /--files names something other than a Rust file or a folder of the crate k/);
  assert.equal(await readReceipt(root, "verus", "trust"), undefined);
  assert.equal(await said("verus", "trust", "--crate", "k"), "");
  assert.equal((await readReceipt(root, "verus", "trust"))?.runs.length, 1);
});

test("a link in a crate to a package outside the project is another crate's, as a package inside the crate is", { skip: noLinks }, async t => {
  const root = await project(t, true);
  const outside = await project(t);
  for (const file of [join(root, "k", "Cargo.toml"), join(root, "k", "src", "lib.rs"), join(outside, "dep", "Cargo.toml"), join(outside, "dep", "src", "lib.rs"), join(outside, "code", "made.rs"), join(outside, "code", "dep", "Cargo.toml")]) {
    await mkdir(dirname(file), { recursive: true });
    await writeFile(file, "");
  }
  const unbound = async () => await unboundFilesIn(root)("verus", [{ path: "k", folder: true }]);
  await symlink(join(outside, "dep"), join(root, "k", "dep"), "junction");
  assert.deepEqual(await unbound(), []);
  await symlink(join(outside, "code"), join(root, "k", "code"), "junction");
  assert.deepEqual(await unbound(), ["k/code"], "a folder that only holds a package has files of its own");
});

test("proved refuses a receipt that doesn't bind a file of its unit, and takes it once git reads the file", native, async t => {
  const root = await project(t, true);
  await writeFile(join(root, ".gitignore"), "*.proof.lean\n");
  await writeFile(join(root, "fees.ts"), "export const a = 1;\n");
  await writeFile(join(root, "fees.proof.lean"), "");
  await planLinking(root, "fees", ["fees.ts"]);
  await seed(root, atAttack("fees", ["lemmascript"]));
  // As an earlier pdd-kit left it: the receipt names fees.ts alone, and its fingerprint doesn't read the proof.
  const issue = () => issueReceipt(root, "lemmascript", "trust", 0, [{ path: "fees.ts", folder: false }]);
  assert.ok(await issue());
  await expectRefusal(root, "fees", "proved", /pdd-kit tool lemmascript trust passed, but git doesn't read fees\.proof\.lean, a file of the unit,.*let git track the file, or take it out of the unit, then run the check again/);
  await writeFile(join(root, ".gitignore"), "");
  assert.ok(await issue());
  await recordStep(root, "fees", "proved");
});

test("proved needs each file the plan proves to be one the fingerprint reads, never a link", { skip: needsNativeAddon || process.platform === "win32" }, async t => {
  const root = await project(t, true);
  // A file git ignores is no file of the project the plan's links name; a link is one, whose target the fingerprint doesn't read.
  await writeFile(join(root, "real.rs"), "fn f() {}\n");
  await rm(join(root, "lib.rs"));
  await symlink("real.rs", join(root, "lib.rs"));
  await planLinking(root, "refunds", ["lib.rs"]);
  await seed(root, atAttack("refunds"));
  assert.ok(await issueReceipt(root, "verus", "trust", 0, [{ path: "", folder: true }]));
  const refused = await progress(root, "record", "refunds", "proved");
  assert.equal(refused.code, 1, refused.out);
  assert.match(refused.err, /lib\.rs isn't among the files whose fingerprint shows a run current \(git ignores it, or it is a link\)/);
});

test("a receipt is left only in a project that keeps a progress record", native, async t => {
  const root = await project(t, true);
  assert.equal(await issueReceipt(root, "verus", "trust", 0), false);
});

test("setup.ready needs a passing ready check through pdd-kit", native, async t => {
  const root = await project(t, true);
  assert.equal((await progress(root, "record", "--setup", "verus", "setup.install")).out, "⊢ PDD · Setting up Verus: installing it\n");
  const refused = await progress(root, "record", "--setup", "verus", "setup.ready");
  assert.match(refused.err, /run pdd-kit tool verus ready, and record setup\.ready once it passes/);
  await issueReceipt(root, "verus", "ready", 0);
  assert.equal((await progress(root, "record", "--setup", "verus", "setup.ready")).out, "⊢ PDD · Verus is set up\n");
  assert.equal((await progress(root, "record", "--setup", "nope", "setup.ready")).code, 2);
});

test("a step whose evidence code can't be loaded isn't recorded, by record or by a gate, and a step that needs no evidence doesn't load it", native, async t => {
  const root = await project(t, true);
  const record = { ...atAttack("refunds"), setup: [{ backend: "verus", step: "setup.connect" as const, at }] };
  await seed(root, record);
  const before = await readFile(progressFile(root), "utf8");
  // Fails every import of evidence.ts, the way a missing or broken file would.
  const blocker = `data:text/javascript,${encodeURIComponent(`import { registerHooks } from "node:module";
registerHooks({ resolve(specifier, context, next) {
  const found = next(specifier, context);
  if (found.url.endsWith("/progress/evidence.ts")) throw new Error("evidence.ts can't be loaded");
  return found;
} });`)}`;
  const cli = (...words: string[]) => spawnProgramSync(thisNode, ["--import", blocker, join(import.meta.dirname, "..", "bin", "pdd-kit.mjs"), "tool", "progress", ...words], { cwd: root, encoding: "utf8", timeout: 60_000 });
  for (const words of [["record", "refunds", "proved"], ["record", "--setup", "verus", "setup.ready"]]) {
    const refused = cli(...words);
    assert.equal(refused.status, 1, refused.stdout);
    assert.equal(refused.stderr, "pdd-kit tool progress couldn't run: evidence.ts can't be loaded\n");
    assert.equal(await readFile(progressFile(root), "utf8"), before);
  }
  const gate = spawnProgramSync(thisNode, ["--import", pathToFileURL(join(import.meta.dirname, "..", "bin", "load-typescript.mjs")).href, "--import", blocker, "--input-type=module", "-e", `
    const { recordGateSteps } = await import(${JSON.stringify(pathToFileURL(join(import.meta.dirname, "..", "src", "progress", "record-steps.ts")).href)});
    await recordGateSteps(${JSON.stringify(root)}, { gate: "ready", backend: "verus" }).then(() => console.log("recorded"), error => console.log(error.message));`], { encoding: "utf8", timeout: 60_000 });
  assert.equal(gate.stdout, "evidence.ts can't be loaded\n", gate.stderr);
  assert.equal(await readFile(progressFile(root), "utf8"), before);
  const repaired = cli("record", "refunds", "prove.repair");
  assert.equal(repaired.status, 0, repaired.stderr);
  assert.equal((await readProgress(root)).plans[0]!.step, "prove.repair");
});

test("record loads a step's evidence code before it takes the record's lock, so another record needn't wait for it", native, async t => {
  const root = await project(t);
  await seed(root, { version: 1, plans: [], setup: [{ backend: "verus", step: "setup.connect", at }] });
  const bin = join(import.meta.dirname, "..", "bin", "pdd-kit.mjs");
  // While evidence.ts loads, records another step from another process, which waits for the lock if this one holds it.
  const meanwhile = `data:text/javascript,${encodeURIComponent(`import { spawnSync } from "node:child_process";
import { registerHooks } from "node:module";
let first = true;
registerHooks({ resolve(specifier, context, next) {
  const found = next(specifier, context);
  if (first && found.url.endsWith("/progress/evidence.ts")) {
    first = false;
    const other = spawnSync(process.execPath, [${JSON.stringify(bin)}, "tool", "progress", "record", "charges", "plan.intent"], { cwd: process.cwd(), encoding: "utf8" });
    process.stderr.write("other: " + other.status + " " + other.stderr);
  }
  return found;
} });`)}`;
  const ran = spawnProgramSync(thisNode, ["--import", meanwhile, bin, "tool", "progress", "record", "--setup", "verus", "setup.ready"], { cwd: root, encoding: "utf8", timeout: 60_000 });
  assert.match(ran.stderr, /^other: 0 setup\.ready wasn't recorded: no ready check of verus is recorded/);
  assert.equal(ran.status, 1);
  assert.equal((await readProgress(root)).plans[0]!.step, "plan.intent");
});

test("inline work shows as a quick check until it is done", native, async t => {
  const root = await project(t);
  assert.equal((await progress(root, "record", "--quick", "quick.checking", "--note", "proving clamp()")).out, "⊢ PDD · quick check · proving clamp()\n");
  assert.equal((await progress(root, "record", "--quick", "quick.done")).out, "⊢ PDD · No verification in progress\n");
});

test("declared plans keep their order, and the line counts them", native, async t => {
  const root = await project(t);
  assert.equal((await progress(root, "plans", "refunds", "ledger", "payouts")).out, "⊢ PDD refunds (1 of 3) ░░░░░░░░░░░░ 0% · Not started\n");
  assert.equal((await progress(root, "record", "ledger", "plan.spec")).out, "⊢ PDD ledger (2 of 3) ▓▓░░░░░░░░░░ 19% · Writing and checking the contracts · Next: reviewers check them\n");
});

test("plan keys preserve the owning path and casing, but exclude traversal, indexes and extensions", native, async t => {
  const root = await project(t);
  const key = "packages/Arcade/PrizeBooth/sell_ticket";
  const other = "packages/Arcade/Toy-Shelf/sell_ticket";
  const declared = await progress(root, "plans", key, other);
  assert.equal(declared.code, 0, declared.err);
  assert.equal((await progress(root, "record", key, "plan.spec")).code, 0);
  const record = await readProgress(root);
  assert.deepEqual(record.plans.map(plan => [plan.slug, plan.step]), [[key, "plan.spec"], [other, undefined]]);
  for (const bad of ["../entry", "a/../entry", "a/./entry", "/entry", "a//entry", "a/", "a\\entry", "C:/entry", "a/\nentry", "a/__plan__", "__research__", "x/refund.md", "a/\u202erefund", "a/".repeat(2048) + "refund"]) {
    assert.equal((await progress(root, "plans", bad)).code, 2, bad);
    assert.equal((await progress(root, "record", bad, "plan.spec")).code, 1, bad);
    assert.throws(() => parseRecord(JSON.stringify(planAt(bad, "plan.spec")), "progress.json"), RecordUnreadable, bad);
  }
  assert.deepEqual(await readProgress(root), record);
});

test("show --format json carries the line, the checklist, who the run waits on and the record", native, async t => {
  const root = await project(t);
  await seed(root, planAt("refunds", "plan.intent-review"));
  const shown = JSON.parse((await progress(root, "show", "--format", "json")).out) as { line: string; waitingOn: string; checklist: string[] };
  assert.equal(shown.waitingOn, "you");
  assert.equal(shown.line, "⊢ PDD refunds ▓▓▓▓▓░░░░░░░ 44% · Clarifying your intent");
  assert.equal(shown.checklist[0], "refunds · 44% done");
  assert.ok(shown.checklist.includes("Now:  Clarifying your intent"));
});

test("show's checklist ends by saying it is what pdd-kit recorded on this machine, and that CI's trust gate decides", native, async t => {
  const root = await project(t);
  await seed(root, planAt("refunds", "plan.intent-review"));
  const lines = (await progress(root, "show", "--format", "checklist", "--width", "60")).out.split("\n");
  assert.deepEqual(lines.slice(-4), ["", "Recorded by pdd-kit on this machine. CI's trust gate decides", "what's proven.", ""]);
  assert.equal((await progress(root, "show")).out.split("\n").length, 2, "the status line stays one line");
  assert.equal(JSON.parse((await progress(root, "show", "--format", "json")).out).checklist.at(-1), "  ○ Build and CI check the proof             to do", "JSON carries the checklist alone");
});

test("a command or a backend named like one of every object's own properties is no command and has no title", native, async t => {
  const root = await project(t);
  for (const name of ["constructor", "toString", "__proto__", "hasOwnProperty"]) {
    for (const args of [[name], [name, "--help"]]) {
      const ran = await progress(root, ...args);
      assert.equal(ran.code, 2, `${args.join(" ")}: ${ran.out}${ran.err}`);
      assert.equal(ran.err, `pdd-kit tool progress has no command "${name}": its commands are record, ref, plans, show, watch, open, status-line and hook.\nRun pdd-kit tool progress --help for what each does.\n`);
    }
  }
  await seed(root, { version: 1, setup: [{ backend: "constructor", step: "setup.install", at }], plans: [], active: { kind: "setup", backend: "constructor" } });
  assert.equal((await progress(root, "show")).out, "⊢ PDD · Setting up constructor: installing it\n");
});

test("progress and ready can't be shadowed: no backend is named for a pdd-kit tool command, and none has a ready tool", () => {
  for (const backend of registry) {
    assert.ok(!["backend", "plan", "env", "progress"].includes(backend.id), backend.id);
    assert.ok(!Object.hasOwn(backend.tools, "ready") && !Object.hasOwn(backend.tools, "knowledge"), backend.id);
  }
});

test("ship.done needs each gate backend's trust gate to be current", native, async t => {
  const root = await project(t, true);
  await seed(root, planAt("refunds", "ship.ci"));
  const refused = await progress(root, "record", "refunds", "ship.done");
  assert.equal(refused.code, 1);
  assert.match(refused.err, /the project's trust gate for verus is missing: run pdd-kit tool verus trust-gate --check for what to do/);
  assert.equal((await tool(root, registry, "verus", "trust-gate")).code, 0);
  const shipped = await progress(root, "record", "refunds", "ship.done");
  assert.equal(shipped.code, 0, shipped.err);
});

test("a display draws the record's line, redraws it when the record changes with no tool event, and clears it when stopped", native, async t => {
  const root = await project(t);
  const status: (string | undefined)[] = [];
  let drawn: () => void = () => {};
  const firstLine = new Promise<void>(done => void (drawn = done));
  const display = progressDisplay();
  t.after(() => display.stop());
  await display.start(root, { setStatus: (_key, text) => { status.push(text); if (text !== undefined) drawn(); } });
  assert.equal(status.at(-1), undefined, "a project with no record shows nothing");
  await progress(root, "record", "refunds", "plan.intent");
  await firstLine;
  assert.equal(status.at(-1), "⊢ PDD refunds ▓░░░░░░░░░░░ 6% · Working out what it should do · Next: choose how to check it");
  display.stop();
  assert.equal(status.at(-1), undefined);
});

const plainHost = { measure: (text: string) => [...text].length, fit: (text: string, width: number) => [...text].slice(0, width).join("") };

test("the panel follows the record while open and closes on Esc, and only on Esc", native, async t => {
  const root = await project(t);
  await progress(root, "record", "refunds", "plan.spec");
  let renders = 0;
  let wake: () => void = () => {};
  const rendered = () => new Promise<void>(done => void (wake = done));
  let closed = false;
  let first = rendered();
  const panel = progressPanel(root, { ...plainHost, ascii: false, requestRender: () => { renders++; wake(); }, close: () => void (closed = true), isClose: data => data === "\x1b" });
  t.after(() => panel.dispose());
  await first;
  assert.ok(panel.render(80).some(line => line.includes("● Contracts written and checked")));
  assert.match(panel.render(80)[0]!, /^╭─ PDD Kit · refunds · 19% ─+╮$/);
  first = rendered();
  await progress(root, "record", "refunds", "plan.check");
  await first;
  assert.ok(renders >= 2);
  assert.equal(panel.handleInput("q"), false);
  assert.equal(closed, false);
  assert.equal(panel.handleInput("\x1b"), true);
  assert.equal(closed, true);
});

test("Tab moves to the next plan while a plan is shown, and leaves a quick check alone", native, async t => {
  const root = await project(t);
  const at = "2026-12-15T12:00:00.000Z";
  const plans = [{ slug: "refunds", step: "plan.spec", tries: { review: 0, attack: 0 }, backends: [], history: [{ step: "plan.spec", at }] }, { slug: "payouts", step: "plan.intent", tries: { review: 0, attack: 0 }, backends: [], history: [{ step: "plan.intent", at }] }];
  const write = (active: object, extra: object = {}) => writeFile(join(root, ".pdd-kit", "state", "progress.json"), JSON.stringify({ version: 1, setup: [], plans, active, ...extra }));
  await mkdir(join(root, ".pdd-kit", "state"), { recursive: true });
  await write({ kind: "plan", slug: "refunds" });
  let wake: () => void = () => {};
  const rendered = () => new Promise<void>(done => void (wake = done));
  let next = rendered();
  const panel = progressPanel(root, { ...plainHost, requestRender: () => wake(), close: () => {}, isClose: data => data === "\x1b" });
  t.after(() => panel.dispose());
  await next;
  assert.match(panel.render(80)[0]!, /refunds/);
  next = rendered();
  assert.equal(panel.handleInput("\t"), true);
  await next;
  assert.match(panel.render(80)[0]!, /payouts/);
  next = rendered();
  await write({ kind: "quick" }, { quick: { step: "quick.checking", at, note: "first" } });
  await next;
  assert.equal(panel.handleInput("\t"), false);
  assert.ok(panel.render(80).every(line => !/plans +●/.test(line)), panel.render(80).join("\n"));
});

test("each Tab moves one plan on, even when the panel hasn't yet shown the plan the last one chose", native, async t => {
  const root = await project(t);
  const at = "2026-12-15T12:00:00.000Z";
  const plan = (slug: string) => ({ slug, step: "plan.spec", tries: { review: 0, attack: 0 }, backends: [], history: [{ step: "plan.spec", at }] });
  await mkdir(join(root, ".pdd-kit", "state"), { recursive: true });
  await writeFile(join(root, ".pdd-kit", "state", "progress.json"), JSON.stringify({ version: 1, setup: [], plans: [plan("alpha"), plan("beta"), plan("gamma")], active: { kind: "plan", slug: "alpha" } }));
  let wake: () => void = () => {};
  const shownAs = (slug: string) => new Promise<void>(done => void (wake = () => { if (panel.render(80)[0]!.includes(slug)) done(); }));
  let next = shownAs("alpha");
  const panel = progressPanel(root, { ...plainHost, requestRender: () => wake(), close: () => {}, isClose: data => data === "\x1b" });
  t.after(() => panel.dispose());
  await next;
  next = shownAs("gamma");
  assert.equal(panel.handleInput("\t"), true);
  assert.equal(panel.handleInput("\t"), true);
  await next;
  assert.match(panel.render(80)[0]!, /gamma/);
});

test("when an earlier Tab's load finishes after a later one's, the panel stays on the plan the later Tab chose, and the next Tab moves on from it", native, async t => {
  const root = await project(t);
  const at = "2026-12-15T12:00:00.000Z";
  const plan = (slug: string) => ({ slug, step: "plan.spec", tries: { review: 0, attack: 0 }, backends: [], history: [{ step: "plan.spec", at }] });
  await mkdir(join(root, ".pdd-kit", "state"), { recursive: true });
  await writeFile(join(root, ".pdd-kit", "state", "progress.json"), JSON.stringify({ version: 1, setup: [], plans: [plan("alpha"), plan("beta"), plan("gamma")], active: { kind: "plan", slug: "alpha" } }));
  // Each load's read of the plan's answered questions waits until the test lets it finish, so the loads finish in the order the test picks.
  const view = new URL("../src/progress/view.ts?reversed", import.meta.url).href;
  const url = `data:text/javascript,${encodeURIComponent(`
    export const requests = [];
    export function planDecisions(root, slug) {
      const request = Promise.withResolvers();
      requests.push({ slug, finish: () => request.resolve([]) });
      return request.promise;
    }
  `)}`;
  const hooks = registerHooks({
    resolve(name, context, next) {
      return context.parentURL === view && name === "./decisions.ts" ? { shortCircuit: true, url } : next(name, context);
    },
  });
  t.after(() => hooks.deregister());
  const { requests }: { requests: { slug: string; finish: () => void }[] } = await import(url);
  const { progressPanel: create } = await import(view) as typeof import("../src/progress/view.ts");
  const panel = create(root, { ...plainHost, requestRender: () => {}, close: () => {}, isClose: data => data === "\x1b" });
  t.after(() => panel.dispose());
  const shown = (slug: string) => eventually(() => panel.render(80)[0]!.includes(slug) || undefined, { signal: t.signal });
  const asked = (slug: string) => eventually(() => requests.find(request => request.slug === slug), { signal: t.signal });
  (await asked("alpha")).finish();
  await shown("alpha");
  assert.equal(panel.handleInput("\t"), true);
  const beta = await asked("beta");
  assert.equal(panel.handleInput("\t"), true);
  (await asked("gamma")).finish();
  await shown("gamma");
  beta.finish();
  await settle();
  assert.match(panel.render(80)[0]!, /gamma/, "the load the first Tab started finished last, and is dropped");
  requests.length = 0;
  assert.equal(panel.handleInput("\t"), true);
  (await asked("alpha")).finish();
  await shown("alpha");
});

test("Tab moves on from the plan shown when the plan the last Tab chose has left the record", native, async t => {
  const root = await project(t);
  const at = "2026-12-15T12:00:00.000Z";
  const plan = (slug: string) => ({ slug, step: "plan.spec", tries: { review: 0, attack: 0 }, backends: [], history: [{ step: "plan.spec", at }] });
  const write = (slugs: string[]) => writeFile(join(root, ".pdd-kit", "state", "progress.json"), JSON.stringify({ version: 1, setup: [], plans: slugs.map(plan), active: { kind: "plan", slug: "alpha" } }));
  await mkdir(join(root, ".pdd-kit", "state"), { recursive: true });
  await write(["alpha", "beta", "gamma"]);
  let wake: () => void = () => {};
  const shownAs = (slug: string) => new Promise<void>(done => void (wake = () => { if (panel.render(80)[0]!.includes(slug)) done(); }));
  let next = shownAs("alpha");
  const panel = progressPanel(root, { ...plainHost, requestRender: () => wake(), close: () => {}, isClose: data => data === "\x1b" });
  t.after(() => panel.dispose());
  await next;
  next = shownAs("beta");
  assert.equal(panel.handleInput("\t"), true);
  await next;
  next = shownAs("alpha");
  await write(["alpha", "gamma"]);
  await next;
  next = shownAs("gamma");
  assert.equal(panel.handleInput("\t"), true);
  await next;
  assert.match(panel.render(80)[0]!, /gamma/);
});

test("a record edited to hold two plans with one slug keeps the last, and Tab goes through every plan left", native, async t => {
  const root = await project(t);
  const at = "2026-12-15T12:00:00.000Z";
  const plan = (slug: string, step: string) => ({ slug, step, tries: { review: 0, attack: 0 }, backends: [], history: [{ step, at }] });
  await mkdir(join(root, ".pdd-kit", "state"), { recursive: true });
  await writeFile(join(root, ".pdd-kit", "state", "progress.json"), JSON.stringify({ version: 1, setup: [], active: { kind: "plan", slug: "refunds" },
    plans: [plan("refunds", "plan.spec"), plan("refunds", "prove.implement"), plan("ledger", "plan.write")] }));
  assert.deepEqual((await readProgress(root)).plans.map(kept => `${kept.slug} ${kept.step}`), ["refunds prove.implement", "ledger plan.write"]);
  let wake: () => void = () => {};
  const shownAs = (heading: string) => new Promise<void>(done => void (wake = () => { if (panel.render(80)[0]!.includes(heading)) done(); }));
  let next = shownAs("refunds (1 of 2)");
  const panel = progressPanel(root, { ...plainHost, requestRender: () => wake(), close: () => {}, isClose: data => data === "\x1b" });
  t.after(() => panel.dispose());
  await next;
  const first = panel.render(80)[0]!;
  next = shownAs("ledger (2 of 2)");
  assert.equal(panel.handleInput("\t"), true);
  await next;
  next = shownAs("refunds (1 of 2)");
  assert.equal(panel.handleInput("\t"), true);
  await next;
  assert.equal(panel.render(80)[0], first, "Tab comes back to the refunds plan kept");
});

test("the files' fingerprint follows their content: a touched file keeps it; an edit, a new file or a removed one changes it; .pdd-kit never does", native, async t => {
  const root = await project(t, true);
  execFileSync("git", ["-C", root, "add", "."]);
  execFileSync("git", ["-C", root, "-c", "user.name=t", "-c", "user.email=t@t", "commit", "-qm", "base"]);
  const base = await worktreeState(root);
  assert.match(base ?? "", /^[0-9a-f]{64}$/);
  await utimes(join(root, "lib.rs"), new Date(2001, 1, 1), new Date(2001, 1, 1));
  assert.equal(await worktreeState(root), base, "a new timestamp on the same content");
  await mkdir(join(root, "plans", "p"), { recursive: true });
  await writeFile(join(root, "plans", "__plan__.md"), "# Plans\n");
  await writeFile(join(root, "plans", "p", "entry.md"), "# a plan\n");
  await seed(root, planAt("p/entry", "plan.write"));
  assert.equal(await worktreeState(root), base, "Markdown plans and local state are left out");
  await mkdir(join(root, "research"));
  for (const file of ["plans/p/lib.rs", "research/entry.md"]) {
    await writeFile(join(root, file), "contents");
    assert.notEqual(await worktreeState(root), base, file);
    await rm(join(root, file));
  }
  await writeFile(join(root, "lib.rs"), "fn f() { 1 }\n");
  const edited = await worktreeState(root);
  assert.notEqual(edited, base);
  await writeFile(join(root, "lib.rs"), "fn f() {}\n");
  assert.equal(await worktreeState(root), base, "the same content again");
  await writeFile(join(root, "new.rs"), "fn g() {}\n");
  assert.notEqual(await worktreeState(root), base);
  await rm(join(root, "new.rs"));
  await rm(join(root, "lib.rs"));
  assert.notEqual(await worktreeState(root), base);
  assert.equal(await worktreeState(await project(t)), undefined, "a folder outside git has none");
});

test("an edit to a file git marks assume-unchanged changes the fingerprint", native, async t => {
  const root = await project(t, true);
  execFileSync("git", ["-C", root, "add", "."]);
  execFileSync("git", ["-C", root, "-c", "user.name=t", "-c", "user.email=t@t", "commit", "-qm", "base"]);
  const base = await worktreeState(root);
  execFileSync("git", ["-C", root, "update-index", "--assume-unchanged", "lib.rs"]);
  assert.equal(await worktreeState(root), base, "marking it changes nothing by itself");
  await writeFile(join(root, "lib.rs"), "fn f() { 1 }\n");
  assert.notEqual(await worktreeState(root), base, "an edit git doesn't list");
  await writeFile(join(root, "lib.rs"), "fn f() {}\n");
  assert.equal(await worktreeState(root), base, "the same content again");
});

test("a link to a folder that git doesn't track, a Windows junction too, keeps the fingerprint readable, leading it elsewhere changes it, and no file is shown read through it", { skip: noLinks }, async t => {
  const root = await project(t, true);
  for (const folder of ["one", "two"]) {
    await mkdir(join(root, folder));
    await writeFile(join(root, folder, "lib.rs"), "");
  }
  const base = await worktreeState(root);
  await symlink(join(root, "one"), join(root, "k"), "junction");
  const linked = await worktreeState(root);
  assert.ok(linked, "git lists what is in a junction as if it were a folder");
  assert.notEqual(linked, base);
  assert.deepEqual(await unboundFilesIn(root)("pulse-c", [{ path: "k/lib.rs", folder: false }]), ["k/lib.rs"]);
  assert.deepEqual(await unboundFilesIn(root)("pulse-c", [{ path: "one/lib.rs", folder: false }]), []);
  await rm(join(root, "k"));
  await symlink(join(root, "two"), join(root, "k"), "junction");
  assert.notEqual(await worktreeState(root), linked);
});

test("an edit to a file git was told to skip changes the fingerprint, and one a sparse checkout leaves out keeps it readable", native, async t => {
  const root = await project(t, true);
  await mkdir(join(root, "docs"));
  await writeFile(join(root, "docs", "a.md"), "a\n");
  execFileSync("git", ["-C", root, "add", "."]);
  const base = await worktreeState(root);
  execFileSync("git", ["-C", root, "update-index", "--skip-worktree", "lib.rs"]);
  assert.equal(await worktreeState(root), base);
  await writeFile(join(root, "lib.rs"), "fn f() { 1 }\n");
  assert.notEqual(await worktreeState(root), base);
  await writeFile(join(root, "lib.rs"), "fn f() {}\n");
  execFileSync("git", ["-C", root, "update-index", "--assume-unchanged", "lib.rs"]);
  assert.equal(await worktreeState(root), base, "both marks at once");
  await rm(join(root, "docs"), { recursive: true });
  execFileSync("git", ["-C", root, "update-index", "--skip-worktree", "docs/a.md"]);
  const sparse = await worktreeState(root);
  assert.ok(sparse, "a file left out is no file that can't be read");
  await writeFile(join(root, "lib.rs"), "fn f() { 2 }\n");
  assert.notEqual(await worktreeState(root), sparse, "and the others are still read");
});

test("proved holds on a file git was told to assume unchanged until it changes", native, async t => {
  const root = await project(t, true);
  await planLinking(root, "fees", ["lib.rs"]);
  await seed(root, atAttack("fees"));
  execFileSync("git", ["-C", root, "add", "."]);
  execFileSync("git", ["-C", root, "update-index", "--assume-unchanged", "lib.rs"]);
  assert.ok(await issueReceipt(root, "verus", "trust", 0, [{ path: "", folder: true }], undefined, undefined, ["lib.rs"]));
  await writeFile(join(root, "lib.rs"), "fn changed() {}\n");
  await expectRefusal(root, "fees", "proved", /the project's files changed/);
  await writeFile(join(root, "lib.rs"), "fn f() {}\n");
  await recordStep(root, "fees", "proved");
});

test("a link is fingerprinted as git stores it, by its target's text, and a link put where a file was changes the fingerprint", { skip: needsNativeAddon || process.platform === "win32" }, async t => {
  const root = await project(t, true);
  await symlink("lib.rs", join(root, "link"));
  execFileSync("git", ["-C", root, "add", "."]);
  execFileSync("git", ["-C", root, "-c", "user.name=t", "-c", "user.email=t@t", "commit", "-qm", "base"]);
  const base = await worktreeState(root);
  await rm(join(root, "link"));
  await symlink("elsewhere", join(root, "link"));
  assert.notEqual(await worktreeState(root), base);
  await rm(join(root, "link"));
  await symlink("lib.rs", join(root, "link"));
  assert.equal(await worktreeState(root), base, "the restored link hashes to the id git stored for it");
  await rm(join(root, "lib.rs"));
  await symlink("/etc/hostname", join(root, "lib.rs"));
  assert.notEqual(await worktreeState(root), base, "a link where a file was is read as a link, never followed");
});

test("a link put where a file was, whose target's text is the file's content, changes the fingerprint: each entry is named with its mode", { skip: needsNativeAddon || process.platform === "win32" }, async t => {
  const root = await project(t, true);
  await writeFile(join(root, "named"), "lib.rs");
  execFileSync("git", ["-C", root, "add", "."]);
  execFileSync("git", ["-C", root, "-c", "user.name=t", "-c", "user.email=t@t", "commit", "-qm", "base"]);
  const base = await worktreeState(root);
  await rm(join(root, "named"));
  await symlink("lib.rs", join(root, "named"));
  assert.notEqual(await worktreeState(root), base, "a link and a file holding its target's text are told apart");
  await rm(join(root, "named"));
  await writeFile(join(root, "named"), "lib.rs");
  await chmod(join(root, "named"), 0o755);
  assert.notEqual(await worktreeState(root), base, "so are a file and the same file made executable");
});

test("a changed file that can't be read leaves the files with no fingerprint, never one that hides its content", { skip: needsNativeAddon || process.platform === "win32" || process.getuid?.() === 0 }, async t => {
  const root = await project(t, true);
  execFileSync("git", ["-C", root, "add", "."]);
  execFileSync("git", ["-C", root, "-c", "user.name=t", "-c", "user.email=t@t", "commit", "-qm", "base"]);
  await writeFile(join(root, "lib.rs"), "fn f() { 1 }\n");
  await chmod(join(root, "lib.rs"), 0o000);
  assert.equal(await worktreeState(root), undefined);
});

test("a changed file reached through a link to a folder elsewhere is never read: the files then have no fingerprint", { skip: needsNativeAddon || process.platform === "win32" }, async t => {
  const root = await project(t, true);
  await mkdir(join(root, "src"));
  await writeFile(join(root, "src", "a.rs"), "fn a() {}\n");
  execFileSync("git", ["-C", root, "add", "."]);
  execFileSync("git", ["-C", root, "-c", "user.name=t", "-c", "user.email=t@t", "commit", "-qm", "base"]);
  const elsewhere = temporary("pdd-kit-progress-elsewhere-");
  t.after(() => rm(elsewhere, { recursive: true, force: true }));
  await writeFile(join(elsewhere, "a.rs"), "fn elsewhere() {}\n");
  await rm(join(root, "src"), { recursive: true });
  await symlink(elsewhere, join(root, "src"));
  // git lists src/a.rs as changed, comparing through the link; reading it would read the file elsewhere.
  assert.equal(await worktreeState(root), undefined);
});

test("the fingerprint is the project's own: git's repository variables and its file monitor are never taken from the caller", native, async t => {
  const root = await project(t, true);
  execFileSync("git", ["-C", root, "add", "."]);
  execFileSync("git", ["-C", root, "-c", "user.name=t", "-c", "user.email=t@t", "commit", "-qm", "base"]);
  const base = await worktreeState(root);
  const other = await project(t, true);
  await writeFile(join(other, "lib.rs"), "fn other() {}\n");
  await writeFile(join(other, "extra.rs"), "fn extra() {}\n");
  execFileSync("git", ["-C", other, "add", "."]);
  execFileSync("git", ["-C", other, "-c", "user.name=t", "-c", "user.email=t@t", "commit", "-qm", "other"]);
  const saved = { dir: process.env.GIT_DIR, index: process.env.GIT_INDEX_FILE };
  t.after(() => {
    for (const [name, value] of [["GIT_DIR", saved.dir], ["GIT_INDEX_FILE", saved.index]] as const) {
      if (value === undefined) delete process.env[name];
      else process.env[name] = value;
    }
  });
  process.env.GIT_DIR = join(other, ".git");
  assert.equal(await worktreeState(root), base, "GIT_DIR naming another repository");
  delete process.env.GIT_DIR;
  process.env.GIT_INDEX_FILE = join(other, ".git", "index");
  assert.equal(await worktreeState(root), base, "GIT_INDEX_FILE naming another index");
  delete process.env.GIT_INDEX_FILE;
  const marker = join(other, "fsmonitor-ran");
  const hook = join(other, "fsmonitor.sh");
  await writeFile(hook, `#!/bin/sh\ntouch '${marker}'\nexit 1\n`, { mode: 0o755 });
  if (process.platform !== "win32") {
    execFileSync("git", ["-C", root, "config", "core.fsmonitor", hook]);
    await writeFile(join(root, "lib.rs"), "fn f() { 2 }\n");
    await worktreeState(root);
    assert.ok(!existsSync(marker), "the repository's file monitor never runs");
  }
});

test("a project reached through a link above it, as macOS's /var is, reads its record; a link at .pdd-kit is still refused", { skip: noLinks }, async t => {
  const outer = temporary("pdd-kit-progress-linked-parent-");
  t.after(() => rm(outer, { recursive: true, force: true }));
  const root = join(outer, "real", "project");
  await mkdir(join(root, ".pdd-kit", "state"), { recursive: true });
  await writeFile(progressFile(root), JSON.stringify(planAt("refunds", "plan.spec")));
  await symlink(join(outer, "real"), join(outer, "linked"), "dir");
  const linked = join(outer, "linked", "project");
  assert.deepEqual((await readProgress(linked)).plans.map(plan => plan.slug), ["refunds"]);
  assert.equal(await keepsProgress(linked), true);
  const shown = await progress(linked, "show");
  assert.equal(shown.code, 0, shown.err);
  assert.match(shown.out, /refunds/);
  await rm(join(root, ".pdd-kit"), { recursive: true });
  await mkdir(join(outer, "elsewhere", "state"), { recursive: true });
  await writeFile(join(outer, "elsewhere", "state", "progress.json"), JSON.stringify(planAt("refunds", "plan.spec")));
  await symlink(join(outer, "elsewhere"), join(root, ".pdd-kit"), "dir");
  await assert.rejects(readProgress(linked), RecordUnreadable, "a link at .pdd-kit, below the project's root");
});

test("a record, a receipt or a plan file reached through a link is never read: each read takes the project's own files only", { skip: noLinks }, async t => {
  const root = await project(t, true);
  const elsewhere = temporary("pdd-kit-progress-elsewhere-");
  t.after(() => rm(elsewhere, { recursive: true, force: true }));
  // A record and a passing receipt elsewhere, as one committed in the project could point at.
  await mkdir(join(elsewhere, "state", "receipts"), { recursive: true });
  await writeFile(join(elsewhere, "state", "progress.json"), JSON.stringify({ version: 1, setup: [], plans: [] }));
  await writeFile(join(elsewhere, "state", "receipts", "verus-trust.json"), JSON.stringify({ backend: "verus", tool: "trust", exitCode: 0, worktree: await worktreeState(root), at }));
  await mkdir(join(root, ".pdd-kit", "state", "receipts"), { recursive: true });
  await symlink(join(elsewhere, "state", "progress.json"), progressFile(root), "file");
  await assert.rejects(readProgress(root), RecordUnreadable, "a record that is a link");
  await rm(progressFile(root));
  await symlink(join(elsewhere, "state", "receipts", "verus-trust.json"), join(root, ".pdd-kit", "state", "receipts", "verus-trust.json"), "file");
  assert.equal(await readReceipt(root, "verus", "trust"), undefined, "a receipt that is a link");
  assert.equal(await readReceipt(root, "../../../elsewhere", "trust"), undefined, "a receipt named outside the receipts folder");
  // The whole .pdd-kit folder a link: no record, no receipt, and the project keeps no progress.
  await rm(join(root, ".pdd-kit"), { recursive: true });
  await mkdir(join(elsewhere, "plans"), { recursive: true });
  await writeFile(join(elsewhere, "plans", "refunds.md"), "# a plan elsewhere\n");
  await symlink(elsewhere, join(root, ".pdd-kit"), "dir");
  await assert.rejects(readProgress(root), RecordUnreadable, "a record behind a linked .pdd-kit");
  assert.equal(await readReceipt(root, "verus", "trust"), undefined, "a receipt behind a linked .pdd-kit");
  assert.equal(await keepsProgress(root), false, "a linked .pdd-kit keeps no progress");
  // A plan file that is a link is no plan to approve.
  await rm(join(root, ".pdd-kit"));
  await mkdir(join(root, "plans"), { recursive: true });
  await symlink(join(elsewhere, "plans", "refunds.md"), join(root, "plans", "refunds.md"), "file");
  await progress(root, "record", "refunds", "plan.write");
  const linked = await progress(root, "record", "refunds", "plan.ready");
  assert.equal(linked.code, 1);
  assert.match(linked.err, /refunds\.md (can't be read|to approve)/);
});

test("the state folder takes a write only at a name of its own, and ignores everything in it in git whatever its .gitignore held", native, async t => {
  const root = await project(t, true);
  await mkdir(join(root, ".pdd-kit", "state"), { recursive: true });
  await assert.rejects(writeState(root, join("..", "..", "pwned.txt"), "hijacked\n"), /isn't a name in the state folder/);
  await assert.rejects(writeState(root, join(root, "pwned.txt"), "hijacked\n"), /isn't a name in the state folder/);
  assert.ok(!existsSync(join(root, "pwned.txt")), "nothing is written outside the state folder");
  // A write there makes the folder ignore itself, as a record does.
  assert.equal(await writeState(root, join("receipts", "verus-trust.json"), "{}\n"), true);
  assert.equal(await readFile(join(root, ".pdd-kit", "state", ".gitignore"), "utf8"), "*\n");
  // A .gitignore that ignores less, or nothing, is made to ignore everything again.
  for (const held of ["", "!*\n", "progress.json\n"]) {
    await writeFile(join(root, ".pdd-kit", "state", ".gitignore"), held);
    await progress(root, "record", "refunds", "plan.spec");
    assert.equal(await readFile(join(root, ".pdd-kit", "state", ".gitignore"), "utf8"), "*\n", JSON.stringify(held));
    assert.equal(execFileSync("git", ["-C", root, "status", "--porcelain", "--", ".pdd-kit"], { encoding: "utf8" }), "", `${JSON.stringify(held)}: nothing in the state folder shows in git`);
  }
});

test("git's index reads entry by entry, and an entry of another shape is unread", () => {
  const sha = "a".repeat(40);
  assert.deepEqual(readIndexEntries(`100644 ${sha} 0\tsrc/a b.rs\u0000120000 ${"b".repeat(64)} 2\tlink\0`).records, [
    { mode: "100644", object: sha, stage: "0", path: "src/a b.rs" },
    { mode: "120000", object: "b".repeat(64), stage: "2", path: "link" },
  ]);
  assert.equal(readIndexEntries(`100644 ${sha} 0 no tab\0`).unread.length, 1);
  assert.equal(readIndexEntries(`100644 ${sha} 0\tcut`).unread.length, 1);
});

/** A plan that passes pdd-kit tool plan check in a project whose tests/loans.rs holds its one SPOT. */
const passingPlan = join(import.meta.dirname, "fixtures", "progress", "passing-plan.md");

async function planPassing(root: string, slug: string): Promise<string> {
  const plan = join(root, "plans", `${slug}.md`);
  await mkdir(dirname(plan), { recursive: true });
  await writeFile(plan, await readFile(passingPlan, "utf8"));
  await mkdir(join(root, "tests"), { recursive: true });
  await writeFile(join(root, "tests", "loans.rs"), "verus! {\nproof fn spot_renew_on_day_3() {}\n}\n");
  return plan;
}

/** What a gate does in these tests: its exit code, which a test may change between runs. */
type Exits = { trust: number; ready: number };

/**
 * The registered backend `id`, with a trust account that exits as `exits.trust` says when it runs and a ready check that
 * exits as `exits.ready` said when it was made. Its trust gate is the real one. The trust account says it read the files
 * `read` gives and looked at the places `sought`, by their full paths.
 */
function withFakeGates(id: string, exits: Exits, read: () => readonly string[] = () => [], sought: readonly string[] = []): ProofBackend {
  const real = registry.find(entry => entry.id === id)!;
  const trust: BackendGate = { describe: "Checks the files it is given.", help: helpOf(id, "trust"), run: async args => ({ text: `checked ${args.join(" ")}`, exitCode: exits.trust, read: async () => ({ read: read(), sought }) }) };
  return { ...real, setup: { ...real.setup, ready: { argv: [process.execPath, "-e", `process.exit(${exits.ready})`] } }, tools: { ...real.tools, trust } };
}

/** Runs `pdd-kit tool WORDS…` in the folder `cwd`, as a skill runs it there, with `backends`. */
async function tool(cwd: string, backends: readonly ProofBackend[], ...words: string[]): Promise<{ code: number; out: string; err: string }> {
  const [backendId, name, ...args] = words;
  const out: string[] = [];
  const err: string[] = [];
  const before = process.cwd();
  process.chdir(cwd);
  try {
    const code = await runTool(backendId, name, args, { out: text => void out.push(text), err: text => void err.push(text) }, new AbortController().signal, backends);
    return { code, out: out.join(""), err: err.join("") };
  } finally {
    process.chdir(before);
  }
}

/** Every file below `root` but git's own, with its content: what a run left in the project. */
async function filesIn(root: string): Promise<Map<string, string>> {
  const found = new Map<string, string>();
  for (const entry of await readdir(root, { recursive: true, withFileTypes: true })) {
    const path = join(entry.parentPath, entry.name);
    if (entry.isFile() && !path.startsWith(join(root, ".git"))) found.set(path, await readFile(path, "utf8"));
  }
  return found;
}

const stepOf = async (root: string, slug: string) => (await readProgress(root)).plans.find(plan => plan.slug === slug)?.step;

async function recordStep(root: string, slug: string, step: string, ...args: string[]): Promise<void> {
  const result = await progress(root, "record", slug, step, ...args);
  assert.equal(result.code, 0, result.err);
  assert.equal(await stepOf(root, slug), step);
}

async function expectRefusal(root: string, slug: string, step: string, reason: RegExp): Promise<void> {
  const before = await readProgress(root);
  const result = await progress(root, "record", slug, step);
  assert.equal(result.code, 1, result.out);
  assert.match(result.err, reason);
  assert.deepEqual(await readProgress(root), before);
}

test("intent review hands work back to the agent before the separate approval step", native, async t => {
  const root = await project(t, true);
  const plan = await planPassing(root, "store");
  const draft = await readFile(plan, "utf8");
  const show = async () => JSON.parse((await progress(root, "show", "--format", "json")).out) as { waitingOn: string; line: string };
  assert.equal((await progress(root, "record", "store", "plan.intent-review")).code, 0);
  assert.equal((await show()).waitingOn, "you");
  await writeFile(plan, draft.replace("## Decisions", "## Decisions\n\n- **Review.** **Answer:** Explain the refund limit."));
  assert.equal((await progress(root, "record", "store", "plan.write")).code, 0);
  const revising = await show();
  assert.equal(revising.waitingOn, "agent");
  assert.match(revising.line, /44% · Writing the plan/);
  assert.equal((await progress(root, "record", "store", "plan.intent-review")).code, 0);
  const confirmed = draft.replace("## Decisions", "## Decisions\n\n- **Review.** **Answer:** Matches my intent.");
  await writeFile(plan, confirmed);
  assert.equal((await tool(root, registry, "plan", "check", plan)).code, 0);
  assert.equal(await stepOf(root, "store"), "plan.intent-review");
  assert.equal((await progress(root, "record", "store", "plan.ready")).code, 1);
  await writeFile(plan, confirmed.replace("Status: draft", "Status: ready to prove"));
  const ready = await progress(root, "record", "store", "plan.ready");
  assert.equal(ready.code, 0, ready.err);
  assert.match(ready.out, /56% · Waiting for you: approve the plan/);
  assert.equal((await progress(root, "record", "store", "prove.implement")).code, 1);
  assert.equal(await stepOf(root, "store"), "plan.ready");
});

test("a confirmed draft with local links can return to writing without skipping proof approval", native, async t => {
  const root = await project(t, true);
  const plan = await planPassing(root, "shopping");
  const pinned = (await readFile(plan, "utf8")).replace("## Decisions", "## Decisions\n\n- **Review.** **Answer:** Matches my intent.");
  const fixtureRoot = "https://github.com/example/loans/blob/4b1d2c3e5f60718293a4b5c6d7e8f9012a3b4c5d/";
  await writeFile(plan, pinned.replaceAll(fixtureRoot, "../"));
  assert.equal((await progress(root, "record", "shopping", "plan.intent-review")).code, 0);
  const checked = await tool(root, registry, "plan", "check", plan);
  assert.equal(checked.code, 1);
  assert.match(checked.out, /permalink/);
  const resumed = await progress(root, "record", "shopping", "plan.write");
  assert.equal(resumed.code, 0, resumed.err);
  assert.equal((await progress(root, "record", "shopping", "plan.ready")).code, 1);
  const draft = JSON.parse((await progress(root, "show", "--format", "json")).out) as { waitingOn: string; line: string };
  assert.equal(draft.waitingOn, "agent");
  assert.match(draft.line, /44% · Writing the plan/);
  await writeFile(plan, pinned);
  assert.equal((await tool(root, registry, "plan", "check", plan)).code, 0);
  await writeFile(plan, pinned.replace("Status: draft", "Status: ready to prove"));
  for (const step of ["plan.ready", "approved", "prove.implement"]) {
    const recorded = await progress(root, "record", "shopping", step);
    assert.equal(recorded.code, 0, recorded.err);
    assert.equal(await stepOf(root, "shopping"), step);
  }
});

test("a plan check that passes records plan.check for a plan whose contracts are being written, and never moves a plan that is proving back", native, async t => {
  const root = await project(t, true);
  const slug = "packages/Loans/renew_loan";
  const plan = await planPassing(root, slug);
  await seed(root, planAt(slug, "plan.spec"));
  const checked = await tool(root, registry, "plan", "check", "plans/packages/Loans/renew_loan.md");
  assert.equal(checked.code, 0, checked.out);
  assert.equal(checked.err, "");
  assert.match(checked.out, /^plans\/packages\/Loans\/renew_loan\.md: it has create-plan-artifact's shape/);
  assert.equal(await stepOf(root, slug), "plan.check");
  assert.equal((await readProgress(root)).plans[0]!.history.at(-1)!.chat, undefined, "a step a gate records names no place in the chat, since it printed no chat mark");
  await seed(root, planAt(slug, "prove.implement"));
  const before = await readFile(progressFile(root), "utf8");
  assert.equal((await tool(root, registry, "plan", "check", plan)).code, 0);
  assert.equal(await readFile(progressFile(root), "utf8"), before, "a plan that is proving stays where it is");
  await seed(root, planAt(slug, "plan.spec"));
  await writeFile(join(root, "renew_loan.md"), await readFile(plan, "utf8"));
  assert.equal((await tool(root, registry, "plan", "check", "renew_loan.md")).code, 0);
  assert.equal(await stepOf(root, slug), "plan.spec");
});

test("plan check accepts a link above the project, but a link inside it cannot name the plan to advance", native, async t => {
  const root = await project(t, true);
  const plan = await planPassing(root, "refunds");
  await seed(root, planAt("refunds", "plan.spec"));
  const alias = join(root, "alias");
  await symlink(dirname(plan), alias, "junction");
  assert.equal((await tool(root, registry, "plan", "check", join(alias, "refunds.md"))).code, 0);
  assert.equal(await stepOf(root, "refunds"), "plan.spec");
  assert.equal((await tool(root, registry, "plan", "check", plan)).code, 0);
  assert.equal(await stepOf(root, "refunds"), "plan.check");
});

test("checking through an alias above the project resolves the module glossary and advances only that operation", { skip: noLinks }, async t => {
  const root = await project(t, true);
  const alias = join(await project(t), "alias");
  await symlink(root, alias, "junction");
  const key = "Library/Loans/renew_loan";
  const plan = await planPassing(root, key);
  const draft = await readFile(plan, "utf8");
  const split = draft.indexOf("# Glossary");
  await writeFile(join(root, "plans", "Library", "glossary.md"), draft.slice(split));
  const linked = `${draft.slice(0, split)}# Glossary\n\n[Glossary](../glossary.md)\n`;
  await writeFile(plan, linked);
  await seed(root, { version: 1, setup: [], plans: [key, "Other/renew_loan"].flatMap(slug => planAt(slug, "plan.spec").plans) });
  const result = await tool(root, registry, "plan", "check", join(alias, "plans", `${key}.md`));
  assert.equal(result.code, 0, result.out + result.err);
  assert.equal(await stepOf(root, key), "plan.check");
  assert.equal(await stepOf(root, "Other/renew_loan"), "plan.spec");
  await writeFile(plan, linked.replace("Status: draft", "Status: ready to prove"));
  const ready = await progress(root, "record", key, "plan.ready");
  assert.equal(ready.code, 0, ready.err);
  assert.ok(ready.out.includes("(plans/Library/Loans/renew_loan.md)"));
});

test("a passing check of a linked plan or with another project's tests cannot advance the plan", native, async t => {
  const root = await project(t, true);
  const other = await project(t, true);
  const plan = await planPassing(root, "refunds");
  const outside = await planPassing(other, "refunds");
  await seed(root, planAt("refunds", "plan.spec"));
  assert.equal((await tool(root, registry, "plan", "check", "--repo", other, plan)).code, 0);
  assert.equal(await stepOf(root, "refunds"), "plan.spec");
  await rm(dirname(plan), { recursive: true });
  await symlink(dirname(outside), dirname(plan), "junction");
  assert.equal((await tool(root, registry, "plan", "check", plan)).code, 0);
  assert.equal(await stepOf(root, "refunds"), "plan.spec");
});

test("outside Git a passing plan check records its own plan with an explicit matching --repo", native, async t => {
  const root = await project(t);
  const plan = await planPassing(root, "refunds");
  await seed(root, planAt("refunds", "plan.spec"));
  const result = await tool(root, registry, "plan", "check", "--repo", ".", plan);
  assert.equal(result.code, 0, result.err);
  assert.equal(await stepOf(root, "refunds"), "plan.check");
});

test("a plan check that fails on a later plan records none of them", native, async t => {
  const root = await project(t, true);
  const first = await planPassing(root, "first");
  const last = await planPassing(root, "last");
  await seed(root, { version: 1, setup: [], plans: ["first", "last", "another"].flatMap(slug => planAt(slug, "plan.spec").plans) });
  await writeFile(last, "not a plan");
  assert.equal((await tool(root, registry, "plan", "check", first, last)).code, 1);
  assert.equal(await stepOf(root, "first"), "plan.spec");
  await planPassing(root, "last");
  assert.equal((await tool(root, registry, "plan", "check", "--repo", root, first, last)).code, 0);
  assert.deepEqual((await readProgress(root)).plans.map(plan => plan.step), ["plan.check", "plan.check", "plan.spec"]);
});

test("passing checks leave room for review and repair; only an explicit proved after review unlocks shipping", native, async t => {
  const root = await project(t, true);
  const key = "Loans/renew_loan";
  const plan = await planPassing(root, key);
  await writeFile(plan, (await readFile(plan, "utf8")).replace("Status: draft", "Status: ready to prove"));
  await mkdir(join(root, "src"));
  await mkdir(join(root, "spec"));
  await writeFile(join(root, "spec", "loans.rs"), "fn renew_post() {}\n");
  const source = join(root, "src", "loans.rs");
  await writeFile(source, "fn renew_loan() {}\n");
  const backends = [withFakeGates("verus", { trust: 0, ready: 0 })];
  const check = async (step: string) => {
    const ran = await tool(root, backends, "verus", "trust");
    assert.equal(ran.code, 0, ran.err);
    const run = (await readReceipt(root, "verus", "trust"))?.runs[0];
    assert.equal(run?.exitCode, 0);
    assert.ok(run.worktree);
    assert.equal(run.worktree, await worktreeState(root));
    assert.equal(await stepOf(root, key), step);
  };

  await recordStep(root, key, "plan.backend", "--backend", "verus");
  await recordStep(root, key, "plan.ready");
  await recordStep(root, key, "approved");
  await recordStep(root, key, "prove.implement");
  await check("prove.implement");
  await expectRefusal(root, key, "proved", /prove\.attack/);
  await expectRefusal(root, key, "ship.build", /record proved first/);

  await expectRefusal(root, key, "prove.attack", /--try/);
  await recordStep(root, key, "prove.attack", "--try", "1");
  await recordStep(root, key, "prove.repair");
  await writeFile(source, "fn renew_loan(due: u32) -> u32 { due + 14 }\n");
  await check("prove.repair");
  await expectRefusal(root, key, "proved", /prove\.attack/);

  await recordStep(root, key, "prove.attack", "--try", "2");
  await expectRefusal(root, key, "ship.build", /record proved first/);
  await recordStep(root, key, "proved");
  await recordStep(root, key, "ship.build");
  await recordStep(root, key, "ship.ci");
  assert.equal((await tool(root, registry, "verus", "trust-gate")).code, 0);
  assert.equal((await tool(root, registry, "verus", "trust-gate", "--check")).code, 0);
  assert.equal(await stepOf(root, key), "ship.done");
});

test("Verus credits only its crate-relative --files, never an outside crate or an unchecked Rust file", native, async t => {
  const root = await project(t, true);
  const outside = await project(t, true);
  const backends = [withFakeGates("verus", { trust: 0, ready: 0 })];
  await mkdir(join(root, "crate", "src"), { recursive: true });
  await mkdir(join(root, "crate", "tests"));
  for (const file of ["src/a.rs", "src/b.rs", "src/c.rs", "tests/case.rs"]) await writeFile(join(root, "crate", file), "fn f() {}\n");
  await planLinking(root, "refunds", ["crate/src/a.rs", "crate/src/b.rs", "crate/src/c.rs", "crate/tests/case.rs"]);
  await seed(root, atAttack("refunds"));
  const check = (...args: string[]) => tool(root, backends, "verus", "trust", "--crate", "crate", ...args);
  assert.equal((await tool(root, backends, "verus", "trust", "--crate", outside)).code, 0);
  assert.equal(await readReceipt(root, "verus", "trust"), undefined);
  assert.equal((await check("--files", "src/a.rs,src/b.rs", "--files", "tests/")).code, 0);
  await expectRefusal(root, "refunds", "proved", /covering: crate\/src\/c\.rs\./);
  assert.equal((await check("--files", "src/c.rs")).code, 0);
  await recordStep(root, "refunds", "proved");
});

test("LemmaScript credits the checked module's own generated names, not arbitrary same-stem files", native, async t => {
  const root = await project(t, true);
  await writeFile(join(root, "a.ts"), "//@ lean-module Renamed\nexport const a = 1;\n");
  await writeFile(join(root, "b.mts"), "export const b = 2;\n");
  for (const file of ["Renamed.spec.lean", "b.mts.def.lean", "a.spec.lean", "b.test.ts"]) await writeFile(join(root, file), "");
  await planLinking(root, "actual", ["a.ts", "Renamed.spec.lean", "b.mts.def.lean"]);
  await planLinking(root, "unrelated", ["a.spec.lean", "b.test.ts"]);
  await seed(root, { version: 1, setup: [], plans: ["actual", "unrelated"].flatMap(slug => atAttack(slug, ["lemmascript"]).plans) });
  const backends = [withFakeGates("lemmascript", { trust: 0, ready: 0 })];
  assert.equal((await tool(root, backends, "lemmascript", "trust", "a.ts", "b.mts")).code, 0);
  await recordStep(root, "actual", "proved");
  await expectRefusal(root, "unrelated", "proved", /covering: a\.spec\.lean, b\.test\.ts\./);
});

test("a parent crate never checks a nested crate, other languages, or files of unknown kind", native, async t => {
  const root = await project(t, true);
  await mkdir(join(root, "nested"));
  await writeFile(join(root, "Cargo.toml"), "[package]\nname='parent'\n");
  await writeFile(join(root, "nested", "Cargo.toml"), "[package]\nname='nested'\n");
  const paths = ["nested/lib.rs", "lib.ts", "lib.cs", "lib.c", "lib.tla", "lib.unknown"];
  for (const [index, file] of paths.entries()) {
    await writeFile(join(root, file), "");
    await planLinking(root, `unit-${index}`, [file]);
  }
  await seed(root, { version: 1, setup: [], plans: paths.flatMap((_, index) => atAttack(`unit-${index}`).plans) });
  const backends = [withFakeGates("verus", { trust: 0, ready: 0 })];
  assert.equal((await tool(root, backends, "verus", "trust")).code, 0);
  for (const index of paths.keys()) await expectRefusal(root, `unit-${index}`, "proved", /covering:/);
  assert.equal((await tool(root, backends, "verus", "trust", "--files", "nested/lib.rs")).code, 0);
  await expectRefusal(root, "unit-0", "proved", /covering: nested\/lib\.rs\./);
  assert.equal((await tool(root, backends, "verus", "trust", "--crate", "nested")).code, 0);
  await recordStep(root, "unit-0", "proved");
});

test("trust leaves receipts without recording proved, and each plan needs coverage from all its backends", native, async t => {
  const root = await project(t, true);
  await planLinking(root, "refunds", ["lib.rs"]);
  await writeFile(join(root, "a.ts"), "export const a = 1;\n");
  await writeFile(join(root, "b.ts"), "export const b = 2;\n");
  await planLinking(root, "payouts", ["lib.rs", "a.ts", "b.ts"]);
  const refunds = atAttack("refunds");
  const payouts = atAttack("payouts", ["verus", "lemmascript"]);
  await seed(root, { ...refunds, plans: [...refunds.plans, ...payouts.plans] });
  const exits: Exits = { trust: 1, ready: 0 };
  const backends = [withFakeGates("verus", exits), withFakeGates("lemmascript", exits)];
  const failing = await tool(root, backends, "verus", "trust");
  assert.deepEqual(failing, { code: 1, out: "checked \n", err: "" });
  await expectRefusal(root, "refunds", "proved", /the last run of pdd-kit tool verus trust failed \(exit 1\)/);
  exits.trust = 0;
  const passing = await tool(root, backends, "verus", "trust");
  assert.deepEqual(passing, { code: 0, out: "checked \n", err: "" });
  assert.equal(await stepOf(root, "refunds"), "prove.attack");
  await recordStep(root, "refunds", "proved");
  await expectRefusal(root, "payouts", "proved", /covering: a\.ts, b\.ts\./);
  assert.deepEqual(await tool(root, backends, "lemmascript", "trust", "a.ts"), { code: 0, out: "checked a.ts\n", err: "" });
  await expectRefusal(root, "payouts", "proved", /covering: b\.ts\./);
  assert.equal((await tool(root, backends, "lemmascript", "trust", "b.ts")).code, 0);
  assert.equal(await stepOf(root, "payouts"), "prove.attack");
  await recordStep(root, "payouts", "proved");
});

test("a passing TLC verdict supplies evidence without ending review, and a repeat adds no history", native, async t => {
  const root = await project(t, true);
  await mkdir(join(root, "model"));
  await writeFile(join(root, "model", "Safety.tla"), "---- MODULE Safety ----\n====\n");
  await writeFile(join(root, "model", "Safety.cfg"), "INIT Init\n");
  await planLinking(root, "refunds", ["model/Safety.tla"]);
  await seed(root, atAttack("refunds", ["tla"]));
  const tla = registry.find(entry => entry.id === "tla")!;
  let exitCode = 1;
  const tlc: BackendGate = { describe: "Checks the model.", run: async () => ({ text: exitCode === 0 ? "PASS" : "FAIL", exitCode, read: async () => ({ read: [], sought: [] }) }) };
  const check = () => tool(root, [{ ...tla, tools: { ...tla.tools, tlc } }], "tla", "tlc", "model/Safety.tla");
  assert.equal((await check()).code, 1);
  await expectRefusal(root, "refunds", "proved", /the last run of pdd-kit tool tla tlc failed \(exit 1\)/);
  exitCode = 0;
  assert.deepEqual(await check(), { code: 0, out: "PASS\n", err: "" });
  assert.equal(await stepOf(root, "refunds"), "prove.attack");
  await recordStep(root, "refunds", "proved");
  const before = await readFile(progressFile(root), "utf8");
  assert.equal((await check()).code, 0);
  assert.equal(await readFile(progressFile(root), "utf8"), before);
});

test("TLC needs every configuration beside a linked model to pass with its own module", native, async t => {
  const root = await project(t, true);
  const dir = "src/refunds/Example.model";
  await mkdir(join(root, dir, "crosscheck"), { recursive: true });
  await writeFile(join(root, dir, "crosscheck", "Ignored.cfg"), "");
  await writeFile(join(root, dir, "ExampleSpec.tla"), "---- MODULE ExampleSpec ----\n====\n");
  for (const name of ["Tiny", "Full", "Extra"]) {
    await writeFile(join(root, dir, `${name}.tla`), `---- MODULE ${name} ----\n====\n`);
    await writeFile(join(root, dir, `${name}.cfg`), "INIT Init\n");
  }
  await planLinking(root, "refunds", [`${dir}/ExampleSpec.tla`]);
  await seed(root, atAttack("refunds", ["tla"]));
  const tla = registry.find(entry => entry.id === "tla")!;
  let exitCode = 0;
  const tlc: BackendGate = { describe: "Checks the model.", help: helpOf("tla", "tlc"), run: async () => ({ text: exitCode === 0 ? "PASS" : "FAIL", exitCode, read: async () => ({ read: [], sought: [] }) }) };
  const check = async (spec: string, config?: string) => {
    const options = config === undefined ? [] : ["--config", `${dir}/${config}.cfg`];
    const result = await tool(root, [{ ...tla, tools: { ...tla.tools, tlc } }], "tla", "tlc", `${dir}/${spec}.tla`, ...options);
    assert.equal(result.code, exitCode, result.err);
  };
  await check("Tiny");
  await expectRefusal(root, "refunds", "proved", /covering: .*Extra\.cfg/);
  exitCode = 1;
  await check("Full");
  exitCode = 0;
  await check("Tiny", "Full");
  await check("Extra");
  await expectRefusal(root, "refunds", "proved", /covering: .*Full\.cfg\./);
  await check("Full", "Full");
  await recordStep(root, "refunds", "proved");
});

test("a passing proof cannot ignore a missing file among the files the plan links", native, async t => {
  const root = await project(t, true);
  await planLinking(root, "refunds", ["lib.rs", "missing.rs"]);
  await seed(root, atAttack("refunds"));
  const backends = [withFakeGates("verus", { trust: 0, ready: 0 })];
  assert.equal((await tool(root, backends, "verus", "trust")).code, 0);
  await expectRefusal(root, "refunds", "proved", /can't find in the project: missing\.rs/);
});

test("every backend must cover a file of the plan, not just have a passing run in the project", native, async t => {
  const root = await project(t, true);
  await writeFile(join(root, "refunds.ts"), "export const total = 1;\n");
  await writeFile(join(root, "other.ts"), "export const other = 2;\n");
  await planLinking(root, "refunds", ["lib.rs"]);
  await seed(root, atAttack("refunds", ["verus", "lemmascript"]));
  const exits = { trust: 0, ready: 0 };
  const backends = [withFakeGates("verus", exits), withFakeGates("lemmascript", exits)];
  assert.equal((await tool(root, backends, "verus", "trust")).code, 0);
  assert.equal((await tool(root, backends, "lemmascript", "trust", "other.ts")).code, 0);
  await expectRefusal(root, "refunds", "proved", /from each of: pdd-kit tool lemmascript trust/);
  await planLinking(root, "refunds", ["lib.rs", "refunds.ts"]);
  await expectRefusal(root, "refunds", "proved", /covering: refunds\.ts\./);
  assert.equal((await tool(root, backends, "lemmascript", "trust", "refunds.ts")).code, 0);
  await recordStep(root, "refunds", "proved");
});

test("a legacy whole-crate receipt cannot stand in for a scoped proof", native, async t => {
  const root = await project(t, true);
  await planLinking(root, "refunds", ["lib.rs"]);
  await seed(root, atAttack("refunds"));
  const receipts = join(root, ".pdd-kit", "state", "receipts");
  await mkdir(receipts);
  const runs = [{ exitCode: 0, worktree: await worktreeState(root), targets: [{ path: "", folder: true }], at }];
  await writeFile(join(receipts, "verus-trust.json"), JSON.stringify({ version: 2, backend: "verus", tool: "trust", runs }));
  await expectRefusal(root, "refunds", "proved", /no run of pdd-kit tool verus trust is recorded/);
});

test("a proof that finishes after its input changed cannot record proved or leave a current receipt", native, async t => {
  const root = await project(t, true);
  await planLinking(root, "refunds", ["lib.rs"]);
  await seed(root, atAttack("refunds"));
  const backend = withFakeGates("verus", { trust: 0, ready: 0 });
  const trust: BackendGate = {
    describe: "Checks lib.rs while it is edited.",
    run: async () => {
      await writeFile(join(root, "lib.rs"), "fn changed() {}\n");
      return { text: "checked", exitCode: 0, read: async () => ({ read: [], sought: [] }) };
    },
  };
  assert.deepEqual(await tool(root, [{ ...backend, tools: { ...backend.tools, trust } }], "verus", "trust"), { code: 0, out: "checked\n", err: "" });
  await expectRefusal(root, "refunds", "proved", /project's files changed/);
});

test("a successful ready preflight records setup without replacing the plan waiting for approval", native, async t => {
  const root = await project(t, true);
  await seed(root, planAt("refunds", "plan.ready"));
  const result = await tool(root, [withFakeGates("verus", { trust: 0, ready: 0 })], "verus", "ready");
  assert.equal(result.code, 0, result.err);
  const record = await readProgress(root);
  assert.equal(record.setup[0]!.step, "setup.ready");
  assert.deepEqual(record.active, { kind: "plan", slug: "refunds" });
  assert.equal(JSON.parse((await progress(root, "show", "--format", "json")).out).waitingOn, "you");
});

test("a passing ready check records the backend's setup.ready once, and a failing one records nothing", native, async t => {
  const root = await project(t, true);
  await seed(root, { version: 1, setup: [{ backend: "verus", step: "setup.install", at }], plans: [] });
  const failing = await tool(root, [withFakeGates("verus", { trust: 0, ready: 3 })], "verus", "ready");
  assert.deepEqual(failing, { code: 1, out: "", err: "" });
  assert.equal((await readProgress(root)).setup[0]!.step, "setup.install");
  const passing = await tool(root, [withFakeGates("verus", { trust: 0, ready: 0 })], "verus", "ready");
  assert.deepEqual(passing, { code: 0, out: "", err: "" });
  assert.equal((await readProgress(root)).setup[0]!.step, "setup.ready");
  const before = await readFile(progressFile(root), "utf8");
  assert.equal((await tool(root, [withFakeGates("verus", { trust: 0, ready: 0 })], "verus", "ready")).code, 0);
  assert.equal(await readFile(progressFile(root), "utf8"), before, "a setup that is ready is recorded once");
});

test("a current trust gate records ship.done for a plan whose CI is being wired, and only when its check passes", native, async t => {
  const root = await project(t, true);
  await seed(root, planAt("refunds", "ship.ci"));
  const missing = await tool(root, registry, "verus", "trust-gate", "--check");
  assert.equal(missing.code, 1);
  assert.equal(await stepOf(root, "refunds"), "ship.ci");
  assert.equal((await tool(root, registry, "verus", "trust-gate")).code, 0);
  assert.equal(await stepOf(root, "refunds"), "ship.ci", "writing the gate checks nothing");
  const other = await project(t, true);
  assert.equal((await tool(other, registry, "verus", "trust-gate")).code, 0);
  assert.equal((await tool(root, registry, "verus", "trust-gate", "--dir", join(other, ".github", "pdd-kit"), "--check")).code, 0);
  assert.equal(await stepOf(root, "refunds"), "ship.ci", "another project's current gate doesn't advance this one");
  assert.equal((await tool(root, registry, "verus", "trust-gate", "--dir", ".github/pdd-kit", "--dir", join(other, ".github", "pdd-kit"), "--check")).code, 0);
  assert.equal(await stepOf(root, "refunds"), "ship.ci", "two gate directories do not give unambiguous evidence");
  const current = await tool(root, registry, "verus", "trust-gate", "--check");
  assert.equal(current.code, 0, current.out);
  assert.equal(current.err, "");
  assert.equal(await stepOf(root, "refunds"), "ship.done");
});

test("in a project that keeps no progress record, the gates write nothing and print what they always have", native, async t => {
  const root = await project(t, true);
  const plan = await planPassing(root, "refunds");
  const before = await filesIn(root);
  const exits: Exits = { trust: 0, ready: 0 };
  const backends = [withFakeGates("verus", exits)];
  assert.deepEqual(await tool(root, backends, "verus", "trust", "lib.rs"), { code: 0, out: "checked lib.rs\n", err: "" });
  assert.deepEqual(await tool(root, backends, "verus", "ready"), { code: 0, out: "", err: "" });
  const checked = await tool(root, backends, "plan", "check", plan);
  assert.equal(checked.code, 0);
  assert.equal(checked.err, "");
  // The same plan's check outside a plan folder is a run no record could take.
  await writeFile(join(root, "elsewhere.md"), await readFile(plan, "utf8"));
  const elsewhere = await tool(root, backends, "plan", "check", "elsewhere.md");
  assert.equal(checked.out, elsewhere.out.replace("elsewhere.md", plan));
  await rm(join(root, "elsewhere.md"));
  assert.deepEqual(await filesIn(root), before);
  assert.ok(!existsSync(join(root, ".pdd-kit", "state")));
});

test("an unreadable progress record warns only gates that record steps, not trust writing its receipt", native, async t => {
  const root = await project(t, true);
  await planPassing(root, "refunds");
  await mkdir(join(root, ".pdd-kit", "state"), { recursive: true });
  await writeFile(progressFile(root), "{ not json");
  const backends = [withFakeGates("verus", { trust: 0, ready: 0 })];
  const line = /^pdd-kit couldn't record the step this run shows in the progress record: .*progress\.json isn't JSON .*\n$/;
  const trust = await tool(root, backends, "verus", "trust", "lib.rs");
  assert.equal(trust.code, 0);
  assert.equal(trust.out, "checked lib.rs\n");
  assert.equal(trust.err, "");
  assert.equal((await readReceipt(root, "verus", "trust"))?.runs[0]?.exitCode, 0);
  const ready = await tool(root, backends, "verus", "ready");
  assert.equal(ready.code, 0);
  assert.match(ready.err, line);
  const checked = await tool(root, backends, "plan", "check", "plans/refunds.md");
  assert.equal(checked.code, 0);
  assert.match(checked.err, line);
  assert.equal(await readFile(progressFile(root), "utf8"), "{ not json", "the record is left as it is");
});
