import "./support/setup.ts";
import { home, temporary } from "./support/hermetic.ts";
import { needsNativeAddon } from "./support/native-addon.ts";
import assert from "node:assert/strict";
import { closeSync, mkdirSync, openSync, readFileSync, writeFileSync } from "node:fs";
import { loadNativeBinding } from "@githubnext/pdd-kit-natives/binding";
import { join } from "node:path";
import { test } from "node:test";

import { progressHook } from "../src/progress/agent-progress.ts";
import { runUpdate, type UpdateCall } from "../src/update.ts";
import { compareVersions, latestStableRelease, refreshLatestRelease, updateNotice } from "../src/update-check.ts";

const day = 24 * 60 * 60 * 1000;
/** A fixed moment, so no assertion depends on the wall clock. */
const now = 1_800_000_000_000;
const notice = "PDD Kit 0.0.9 is available (installed: 0.0.8). Run `pdd-kit update` to update.";

/** A HOME whose update-check.json holds `state`. */
function homeWith(state?: object): NodeJS.ProcessEnv {
  const HOME = home();
  if (state) {
    mkdirSync(join(HOME, ".pdd-kit", "state"), { recursive: true });
    writeFileSync(join(HOME, ".pdd-kit", "state", "update-check.json"), JSON.stringify(state));
  }
  return { HOME, USERPROFILE: HOME };
}

const stateOf = (env: NodeJS.ProcessEnv) => JSON.parse(readFileSync(join(env.HOME!, ".pdd-kit", "state", "update-check.json"), "utf8"));

test("compareVersions orders releases by number, a prerelease before its release", () => {
  assert.equal(compareVersions("0.0.10", "0.0.9"), 1);
  assert.equal(compareVersions("v0.0.9", "0.0.9"), 0);
  assert.equal(compareVersions("0.0.9-rc.1", "0.0.9"), -1);
  assert.equal(compareVersions("0.0.9-rc.10", "0.0.9-rc.2"), 1);
  assert.equal(compareVersions("0.1.0", "0.0.99"), 1);
  assert.equal(compareVersions("latest", "0.0.9"), undefined);
  assert.equal(compareVersions("1.0.9007199254740993", "1.0.9007199254740992"), 1);
  assert.equal(compareVersions("1.0.0-rc.9007199254740992", "1.0.0-rc.9007199254740993"), -1);
  assert.equal(compareVersions("1.0.0-rc.1", "0.99.999"), 1);
});

const native = { skip: needsNativeAddon };

test("updateNotice shows a newer release once a day, and never for a source checkout or with checks off", native, () => {
  const refreshed: string[] = [];
  const refresh = () => void refreshed.push("looked up");
  const env = homeWith({ checkedAt: now - 1000, latest: "0.0.9" });
  assert.equal(updateNotice({ env, installed: "0.0.8", now, refresh }), notice);
  assert.equal(updateNotice({ env, installed: "0.0.8", now: now + 1000, refresh }), undefined, "again the same day");
  assert.deepEqual(refreshed, [], "the last lookup is under a day old");
  assert.equal(updateNotice({ env: homeWith({ checkedAt: now, latest: "0.0.9", shown: "0.0.9", shownAt: now - day }), installed: "0.0.8", now, refresh }), notice, "a day later");
  assert.equal(updateNotice({ env: homeWith({ checkedAt: now, latest: "0.0.8" }), installed: "0.0.8", now, refresh }), undefined, "up to date");
  assert.equal(updateNotice({ env: homeWith({ checkedAt: now, latest: "0.0.7" }), installed: "0.0.8", now, refresh }), undefined, "never older");
  assert.equal(updateNotice({ env: homeWith({ checkedAt: now, latest: "0.0.9" }), installed: "0.0.0", now, refresh }), undefined, "a source checkout");
  for (const off of [{ PDD_KIT_NO_UPDATE_CHECK: "1" }, { PDD_KIT_OFFLINE: "1" }]) {
    assert.equal(updateNotice({ env: { ...homeWith({ checkedAt: now, latest: "0.0.9" }), ...off }, installed: "0.0.8", now, refresh }), undefined, JSON.stringify(off));
  }
  assert.deepEqual(refreshed, []);
});

test("updateNotice starts one lookup when the last is a day old, and doesn't wait for it", native, async () => {
  const env = homeWith({ checkedAt: now - day - 1 });
  let lookups = 0;
  const refresh = () => new Promise<void>(() => void lookups++);
  assert.equal(updateNotice({ env, installed: "0.0.8", now, refresh }), undefined, "nothing known yet");
  assert.equal(updateNotice({ env, installed: "0.0.8", now: now + 1, refresh }), undefined);
  await new Promise(done => setImmediate(done));
  assert.equal(lookups, 1, "the first claims the day's lookup");
  assert.equal(stateOf(env).checkedAt, now);
});

test("overlapping agents cannot both claim the notice or the lookup", native, async () => {
  const env = homeWith({ latest: "0.0.9" });
  const binding = await loadNativeBinding();
  const lock = openSync(join(env.HOME!, ".pdd-kit", "state", "update-check.json.lock"), "w");
  let lookups = 0;
  const options = { env, installed: "0.0.8", now, refresh: () => lookups++ };
  try {
    assert.ok(binding.installLockTry(lock));
    assert.equal(updateNotice(options), undefined);
    assert.deepEqual(stateOf(env), { latest: "0.0.9" });
  } finally {
    closeSync(lock);
  }
  assert.equal(updateNotice(options), notice);
  assert.equal(updateNotice({ ...options, now: now - 1 }), undefined, "a clock rollback doesn't renew either claim");
  await new Promise(done => setImmediate(done));
  assert.equal(lookups, 1);
  assert.deepEqual(stateOf(env), { latest: "0.0.9", shown: "0.0.9", checkedAt: now, shownAt: now });
});

test("GitHub CLI looks up the release without prompting and preserves a legacy tag", { skip: process.platform === "win32" }, async () => {
  const bin = temporary();
  writeFileSync(join(bin, "gh"), `#!/bin/sh
[ "$GH_PROMPT_DISABLED" = 1 ] && [ "$*" = 'api --hostname github.com repos/githubnext/pdd-kit/releases/latest --jq .tag_name' ] || exit 1
echo v0.0.10
`, { mode: 0o700 });
  assert.equal(await latestStableRelease(undefined, { ...homeWith(), PATH: bin }), "v0.0.10");
});

test("refreshLatestRelease keeps GitHub's latest stable release, and nothing when the lookup fails", native, async () => {
  const env = homeWith({ checkedAt: 1, shown: "0.0.8", shownAt: 2 });
  const answer = (status: number, body: object) => async () => new Response(JSON.stringify(body), { status });
  await refreshLatestRelease(env, answer(200, { tag_name: "0.0.9" }));
  assert.deepEqual(stateOf(env), { checkedAt: 1, shown: "0.0.8", shownAt: 2, latest: "0.0.9" });
  await assert.rejects(refreshLatestRelease(env, answer(500, {})));
  for (const tag_name of ["0.1.0-rc.1", "tools-1.0.0", "vv0.0.9", "v0.0.0", "0.0.0", "0.0.10\n", ["0.0.9"]]) {
    await assert.rejects(refreshLatestRelease(env, answer(200, { tag_name })), /no stable release tag/);
  }
  assert.equal(stateOf(env).latest, "0.0.9");
});

test("the hook shows the notice: alone at session start, above the progress line after a tool", async () => {
  const cwd = temporary();
  const call = (shown: string | undefined) => ({ input: Buffer.from(JSON.stringify({ session_id: "s", cwd })), env: homeWith(), cwd, updateNotice: () => shown });
  assert.equal(await progressHook("session-start", call(notice)), `${JSON.stringify({ systemMessage: notice })}\n`);
  assert.equal(await progressHook("session-start", call(undefined)), "", "plain stdout at session start would reach the model");
  assert.equal(await progressHook("gemini", call(notice)), `${JSON.stringify({ systemMessage: notice })}\n`);
  assert.equal(await progressHook("copilot", call(notice)), `${JSON.stringify({ type: "progress", message: notice })}\n`);
  assert.equal(await progressHook("copilot", call(undefined)), "");
});

/** An installer's copy of PDD Kit, and what runUpdate ran in it. */
function release(setup?: object) {
  const app = temporary();
  writeFileSync(join(app, ".pdd-kit-installer"), "");
  const env = homeWith();
  if (setup) {
    mkdirSync(join(env.HOME!, ".pdd-kit"), { recursive: true });
    writeFileSync(join(env.HOME!, ".pdd-kit", "setup.json"), JSON.stringify(setup));
  }
  const runs: { program: string; args: string[]; stdin?: string }[] = [];
  const lines: string[] = [];
  const io = { out: (text: string) => void lines.push(text), err: (text: string) => void lines.push(text) };
  const call = (latest: string | Error, status = 0): UpdateCall => ({
    env, app, installed: "0.0.8", platform: "linux",
    latest: async () => { if (latest instanceof Error) throw latest; return latest; },
    run: async (program, args, options) => { runs.push({ program, args, stdin: options.stdin }); return status; },
  });
  return { app, io, runs, lines, call };
}

test("pdd-kit update runs the installed installer for a newer release, for the agents setup last named", async () => {
  const r = release({ agents: ["claude", "codex"] });
  assert.equal(await runUpdate(r.io, r.call("0.0.10")), 0);
  assert.deepEqual(r.runs, [{ program: "bash", args: ["--norc", "--noprofile", "-s", "--", "--version", "0.0.10", "--agents", "claude,codex"], stdin: join(r.app, "scripts", "install.sh") }]);
  assert.match(r.lines.join(""), /Updated PDD Kit from 0\.0\.8 to 0\.0\.10\./);
});

test("pdd-kit update changes nothing when up to date, newer, offline, or a source checkout, and says why a failed update failed", async () => {
  for (const [latest, code, said] of [["0.0.8", 0, /is the latest stable release/], ["0.0.7", 0, /newer than the latest stable release, 0\.0\.7/], [new Error("offline"), 1, /Couldn't look up .*offline/]] as const) {
    const r = release();
    assert.equal(await runUpdate(r.io, r.call(latest)), code);
    assert.deepEqual(r.runs, []);
    assert.match(r.lines.join(""), said);
  }
  const checkout = release();
  assert.equal(await runUpdate(checkout.io, { ...checkout.call("0.0.9"), installed: "0.0.0" }), 1);
  assert.deepEqual(checkout.runs, []);
  assert.match(checkout.lines.join(""), /source checkout.*git pull/);
  const failing = release();
  assert.equal(await runUpdate(failing.io, failing.call("0.0.9", 1)), 1);
  assert.equal(failing.runs.length, 1);
  assert.match(failing.lines.join(""), /0\.0\.8 is still installed/);
});
