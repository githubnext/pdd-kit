import { temporary } from "./support/hermetic.ts";
import "./support/setup.ts";
import assert from "node:assert/strict";
import { execFileSync } from "node:child_process";
import { mkdir, readFile, rm, symlink, utimes, writeFile } from "node:fs/promises";
import { join } from "node:path";
import { test, type TestContext } from "node:test";

import { registry } from "../src/backends/registry.ts";
import { runTool } from "../src/backends/tool-cli.ts";
import { applyClaim, emptyRecord, progressFile, readProgress, type ProgressRecord } from "../src/progress/progress-record.ts";
import { issueReceipt, worktreeState } from "../src/progress/receipts.ts";
import { readIndexEntries } from "../src/readers/git-index.ts";
import { progressBar, progressChecklist, progressGroups, progressLine, progressPercent, progressTitle } from "../src/progress/render.ts";
import { panelRows, progressDisplay, progressPanel } from "../src/progress/view.ts";
import { needsNativeAddon } from "./support/native-addon.ts";

const native = { skip: needsNativeAddon };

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
  return { code, out: out.join(""), err: err.join("") };
}

async function seed(root: string, record: ProgressRecord): Promise<void> {
  await mkdir(join(root, ".pdd-kit", "state"), { recursive: true });
  await writeFile(progressFile(root), JSON.stringify(record));
}

const at = "2026-12-11T10:00:00.000Z";
const planAt = (slug: string, step: NonNullable<ProgressRecord["plans"][number]["step"]>, extra: Partial<ProgressRecord["plans"][number]> = {}): ProgressRecord => ({
  version: 1, setup: [], active: { kind: "plan", slug },
  plans: [{ slug, step, tries: { review: 0, attack: 0 }, backends: ["verus"], history: [{ step, at }], ...extra }],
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
  assert.match(missing.err, /there is no \.pdd-kit\/plans\/refunds\/plan\.md to approve/);
  await mkdir(join(root, ".pdd-kit", "plans", "refunds"), { recursive: true });
  await writeFile(join(root, ".pdd-kit", "plans", "refunds", "plan.md"), "# Not a plan\n");
  const failing = await progress(root, "record", "refunds", "plan.ready");
  assert.equal(failing.code, 1);
  assert.match(failing.err, /doesn't pass its check .*run pdd-kit tool plan check \.pdd-kit\/plans\/refunds\/plan\.md/);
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

test("records made at once each land, under the record's lock", native, async t => {
  const root = await project(t);
  const slugs = ["a", "b", "c", "d", "e", "f"];
  const results = await Promise.all(slugs.map(slug => progress(root, "record", slug, "plan.intent")));
  assert.deepEqual(results.map(result => result.code), slugs.map(() => 0), results.map(result => result.err).join(""));
  assert.deepEqual((await readProgress(root)).plans.map(plan => plan.slug).sort(), slugs);
});

test("proved needs the plan's backend to have passed its trust account on the files as they are now", native, async t => {
  const root = await project(t, true);
  await seed(root, planAt("refunds", "prove.repair"));
  const none = await progress(root, "record", "refunds", "proved");
  assert.equal(none.code, 1);
  assert.match(none.err, /no run of pdd-kit tool verus trust is recorded/);
  assert.ok(await issueReceipt(root, "verus", "trust", 1));
  assert.match((await progress(root, "record", "refunds", "proved")).err, /the last run of pdd-kit tool verus trust failed \(exit 1\)/);
  assert.ok(await issueReceipt(root, "verus", "trust", 0));
  await writeFile(join(root, "lib.rs"), "fn f() { g() }\n");
  assert.match((await progress(root, "record", "refunds", "proved")).err, /the project's files changed since pdd-kit tool verus trust last passed/);
  assert.ok(await issueReceipt(root, "verus", "trust", 0));
  const proved = await progress(root, "record", "refunds", "proved");
  assert.equal(proved.code, 0, proved.err);
  assert.equal(proved.out, "⊢ PDD refunds ▓▓▓▓▓▓▓▓▓▓▓░ 88% · Proved · Next: make the build and CI check the proof\n");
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

test("inline work shows as a quick check until it is done", native, async t => {
  const root = await project(t);
  assert.equal((await progress(root, "record", "--quick", "quick.checking", "--note", "proving clamp()")).out, "⊢ PDD · quick check · proving clamp()\n");
  assert.equal((await progress(root, "record", "--quick", "quick.done")).out, "⊢ PDD · No verification in progress\n");
});

test("declared plans keep their order, and the line counts them", native, async t => {
  const root = await project(t);
  assert.equal((await progress(root, "plans", "refunds", "ledger", "payouts")).out, "⊢ PDD refunds (1 of 3) ░░░░░░░░░░░░ 0% · Not started\n");
  assert.equal((await progress(root, "record", "ledger", "plan.spec")).out, "⊢ PDD ledger (2 of 3) ▓▓░░░░░░░░░░ 19% · Writing the contracts · Next: check them\n");
  assert.equal((await progress(root, "plans", "Bad Slug")).code, 2);
});

test("the checklist groups the steps under Set up, Plan, Prove and Ship, each stage with its mark and count, and the try on the current step", () => {
  let record = applyClaim(emptyRecord(), { target: { kind: "setup", backend: "verus" }, step: "setup.ready" }, at);
  record = applyClaim(record, { target: { kind: "plan", slug: "refunds" }, step: "plan.review", try: 2 }, at);
  assert.deepEqual(progressChecklist(record, { verus: "Verus" }), [
    "refunds",
    "✓ Set up",
    "    ✓ Verus",
    "● Plan (2 of 5)",
    "    ✓ What it should do, and how to check it",
    "    ✓ Contracts written and checked",
    "    ● Reviewers agree with the contracts (try 2 of 5)",
    "    ○ Plan written for you to read",
    "    ○ You approve the plan",
    "○ Prove (0 of 2)",
    "    ○ Code and its proof",
    "    ○ Proof survives attempts to break it",
    "○ Ship (0 of 1)",
    "    ○ Build and CI check the proof",
  ]);
  const blocked = applyClaim(planAt("refunds", "prove.attack"), { target: { kind: "plan", slug: "refunds" }, step: "blocked", note: "the spec needs a decision" }, at);
  const lines = progressChecklist(blocked);
  assert.ok(lines.includes("✗ Prove (1 of 2)") && lines.includes("    ✗ Proof survives attempts to break it"), lines.join("\n"));
  assert.equal(progressLine(blocked), "⊢ PDD refunds ▓▓▓▓▓▓▓▓▓▓░░ ✗ 81% · Blocked: the spec needs a decision");
});

test("the line waits on the person at approval, and fits a given width", () => {
  const ready = planAt("refunds", "plan.ready");
  assert.equal(progressLine(ready), "⊢ PDD refunds ▓▓▓▓▓▓▓░░░░░ 56% · Waiting for you: approve the plan to start proving (.pdd-kit/plans/refunds/plan.md)");
  assert.equal(progressLine(ready, {}, 20), "⊢ PDD refunds ▓▓▓▓▓…");
});

test("show --format json carries the line, the checklist, who the run waits on and the record", native, async t => {
  const root = await project(t);
  await seed(root, planAt("refunds", "plan.intent-review"));
  const shown = JSON.parse((await progress(root, "show", "--format", "json")).out) as { line: string; waitingOn: string; checklist: string[] };
  assert.equal(shown.waitingOn, "you");
  assert.equal(shown.line, "⊢ PDD refunds ▓▓▓▓▓░░░░░░░ 44% · Waiting for you: does the plan say what you meant?");
  assert.equal(shown.checklist[0], "refunds");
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

test("the panel boxes the stages under a title with the plan and how far it is, each stage's count at the right, and the cue to close it in its bottom edge", () => {
  let record = applyClaim(emptyRecord(), { target: { kind: "setup", backend: "verus" }, step: "setup.ready" }, at);
  record = { ...record, plans: [{ slug: "refundable", step: "prove.attack", tries: { review: 0, attack: 1 }, backends: ["verus"], history: [{ step: "prove.attack", at }] }], active: { kind: "plan", slug: "refundable" } };
  const groups = progressGroups(record, { verus: "Verus" });
  assert.deepEqual(panelRows(progressTitle(record), groups, 100, plainHost), [
    "╭─ PDD Kit · refundable · 81% ────────────────────────────╮",
    "│ ✓ Set up                                                │",
    "│     ✓ Verus                                             │",
    "│ ✓ Plan                                           5 of 5 │",
    "│     ✓ What it should do, and how to check it            │",
    "│     ✓ Contracts written and checked                     │",
    "│     ✓ Reviewers agree with the contracts                │",
    "│     ✓ Plan written for you to read                      │",
    "│     ✓ You approve the plan                              │",
    "│ ● Prove                                          1 of 2 │",
    "│     ✓ Code and its proof                                │",
    "│     ● Proof survives attempts to break it (try 1 of 10) │",
    "│ ○ Ship                                           0 of 1 │",
    "│     ○ Build and CI check the proof                      │",
    "╰─ Esc to close ──────────────────────────────────────────╯",
  ]);
  const narrow = panelRows(progressTitle(record), groups, 44, plainHost);
  assert.ok(narrow.every(line => plainHost.measure(line) <= 44), "no line is wider than the screen");
  assert.ok(narrow.includes("│         (try 1 of 10)                    │"), "a try that doesn't fit beside its step goes on a line of its own");
  assert.equal(panelRows(undefined, [], 80, plainHost)[1], "│ No verification in progress in this project. │");
});

test("a plan's percentage counts each of its eight milestones the same, the current one half, and tries not at all", () => {
  assert.equal(progressPercent(undefined), 0);
  assert.equal(progressPercent("plan.intent"), 6);
  assert.equal(progressPercent("plan.review"), 31);
  assert.equal(progressPercent("approved"), 63);
  assert.equal(progressPercent("prove.attack"), 81);
  assert.equal(progressPercent("proved"), 88);
  assert.equal(progressPercent("ship.done"), 100);
  assert.equal(progressBar("ship.done"), "▓▓▓▓▓▓▓▓▓▓▓▓ 100%");
  assert.equal(progressBar("failed"), "▓▓▓▓▓▓▓▓▓▓░░ ✗ 81%");
  const record = applyClaim(planAt("refunds", "plan.review"), { target: { kind: "plan", slug: "refunds" }, step: "plan.review", try: 4 }, at);
  assert.equal(progressTitle(record), "refunds · 31%");
});

test("the panel follows the record while open and closes on Esc, and only on Esc", native, async t => {
  const root = await project(t);
  await progress(root, "record", "refunds", "plan.spec");
  let renders = 0;
  let wake: () => void = () => {};
  const rendered = () => new Promise<void>(done => void (wake = done));
  let closed = false;
  let first = rendered();
  const panel = progressPanel(root, { ...plainHost, requestRender: () => { renders++; wake(); }, close: () => void (closed = true), isClose: data => data === "\x1b" });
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

test("the files' fingerprint follows their content: a touched file keeps it; an edit, a new file or a removed one changes it; .pdd-kit never does", native, async t => {
  const root = await project(t, true);
  execFileSync("git", ["-C", root, "add", "."]);
  execFileSync("git", ["-C", root, "-c", "user.name=t", "-c", "user.email=t@t", "commit", "-qm", "base"]);
  const base = await worktreeState(root);
  assert.match(base ?? "", /^[0-9a-f]{64}$/);
  await utimes(join(root, "lib.rs"), new Date(2001, 1, 1), new Date(2001, 1, 1));
  assert.equal(await worktreeState(root), base, "a new timestamp on the same content");
  await mkdir(join(root, ".pdd-kit", "plans", "p"), { recursive: true });
  await writeFile(join(root, ".pdd-kit", "plans", "p", "plan.md"), "# a plan\n");
  assert.equal(await worktreeState(root), base, "plans and state are left out");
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

test("git's index reads entry by entry, and an entry of another shape is unread", () => {
  const sha = "a".repeat(40);
  assert.deepEqual(readIndexEntries(`100644 ${sha} 0\tsrc/a b.rs\u0000120000 ${"b".repeat(64)} 2\tlink\0`).records, [
    { mode: "100644", object: sha, stage: "0", path: "src/a b.rs" },
    { mode: "120000", object: "b".repeat(64), stage: "2", path: "link" },
  ]);
  assert.equal(readIndexEntries(`100644 ${sha} 0 no tab\0`).unread.length, 1);
  assert.equal(readIndexEntries(`100644 ${sha} 0\tcut`).unread.length, 1);
});
