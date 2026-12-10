import assert from "node:assert/strict";
import { existsSync, mkdirSync, readFileSync, writeFileSync } from "node:fs";
import { join } from "node:path";
import { test } from "node:test";

import { skip, world } from "./world.ts";

// A run that is killed partway (a crash, a closed terminal) must leave what the next setup or uninstall finishes from.
// Each test kills a run in a child process right after a fake agent made its change, before setup saved its record.

const record = (w: ReturnType<typeof world>) => {
  const path = join(w.home, ".pdd-kit", "setup.json");
  return existsSync(path) ? (JSON.parse(readFileSync(path, "utf8")) as Record<string, unknown>) : {};
};
const power = (w: ReturnType<typeof world>) => join(w.home, ".kiro", "powers", "installed", "pdd-kit");
const ampSettings = (w: ReturnType<typeof world>) => join(w.home, ".config", "amp", "settings.json");
const hasPldb = (w: ReturnType<typeof world>) => existsSync(ampSettings(w)) && readFileSync(ampSettings(w), "utf8").includes("pldb");

test("a first setup killed right after Kiro CLI installed the power leaves a power the next setup and uninstall take as setup's", { skip }, async () => {
  const w = world(["kiro-cli"]);
  w.killAfter("powers-install");
  assert.equal(w.inChild("setup", "--agents", "kiro").signal, "SIGKILL");
  assert.ok(existsSync(power(w)));
  const again = await w.setup("--agents", "kiro");
  assert.equal(again.status, 0, again.out);
  assert.match(again.out, /Kiro CLI\s+installed/);
  const removed = await w.uninstall(["--yes"]);
  assert.equal(removed.status, 0, removed.out);
  assert.ok(w.calls().includes("kiro-cli powers uninstall pdd-kit"), w.calls().join("\n"));
  assert.ok(!existsSync(power(w)));
});

test("an uninstall after a first setup killed right after Kiro CLI installed the power removes it", { skip }, async () => {
  const w = world(["kiro-cli"]);
  w.killAfter("powers-install");
  assert.equal(w.inChild("setup", "--agents", "kiro").signal, "SIGKILL");
  const removed = await w.uninstall(["--yes"]);
  assert.equal(removed.status, 0, removed.out);
  assert.ok(!existsSync(power(w)), removed.out);
});

test("an update killed right after Kiro CLI installed the new power leaves a power the next setup and uninstall take as setup's", { skip }, async () => {
  const w = world(["kiro-cli"]);
  assert.equal((await w.setup("--agents", "kiro")).status, 0);
  writeFileSync(join(w.state, "kiro-version"), "2");
  w.killAfter("powers-install");
  assert.equal(w.inChild("setup", "--agents", "kiro").signal, "SIGKILL");
  assert.match(readFileSync(join(power(w), "plugin.json"), "utf8"), /"version":"2"/);
  const again = await w.setup("--agents", "kiro");
  assert.equal(again.status, 0, again.out);
  const removed = await w.uninstall(["--yes"]);
  assert.equal(removed.status, 0, removed.out);
  assert.ok(!existsSync(power(w)), removed.out);
});

test("a setup killed before Kiro CLI installed anything leaves a claim uninstall clears, so a power copied in by hand later stays someone else's", { skip }, async () => {
  const w = world(["kiro-cli"]);
  w.killAfter("before-powers-install");
  assert.equal(w.inChild("setup", "--agents", "kiro").signal, "SIGKILL");
  assert.ok(!existsSync(power(w)));
  assert.equal((await w.uninstall(["--yes"])).status, 0);
  assert.equal(record(w).kiroPending, undefined);
  mkdirSync(power(w), { recursive: true });
  writeFileSync(join(power(w), "plugin.json"), "{}\n");
  const setup = await w.setup("--agents", "kiro");
  assert.equal(setup.status, 1, setup.out);
  assert.match(setup.out, /setup didn't install/);
});

test("a setup killed right after Amp added pldb leaves a server the next uninstall removes", { skip }, async () => {
  const w = world(["amp"]);
  w.killAfter("mcp-add");
  assert.equal(w.inChild("setup", "--agents", "amp").signal, "SIGKILL");
  assert.ok(hasPldb(w));
  const again = await w.setup("--agents", "amp");
  assert.equal(again.status, 0, again.out);
  const removed = await w.uninstall(["--yes"]);
  assert.equal(removed.status, 0, removed.out);
  assert.ok(w.calls().includes("amp mcp remove pldb"), w.calls().join("\n"));
  assert.ok(!hasPldb(w));
  assert.equal(record(w).ampPldb, undefined);
});

test("a setup killed before Amp added pldb leaves a claim that uninstall clears, and a pldb added later by hand stays", { skip }, async () => {
  const w = world(["amp"]);
  w.killAfter("before-mcp-add");
  assert.equal(w.inChild("setup", "--agents", "amp").signal, "SIGKILL");
  assert.ok(!hasPldb(w));
  const removed = await w.uninstall(["--yes"]);
  assert.equal(removed.status, 0, removed.out);
  assert.ok(!w.calls().includes("amp mcp remove pldb"), w.calls().join("\n"));
  assert.equal(record(w).ampPldb, undefined);
  writeFileSync(ampSettings(w), JSON.stringify({ "amp.mcpServers": { pldb: { url: "https://pldb.kirancodes.me/mcp" } } }));
  assert.equal((await w.uninstall(["--yes"])).status, 0);
  assert.ok(!w.calls().includes("amp mcp remove pldb"), w.calls().join("\n"));
  assert.ok(hasPldb(w));
});
