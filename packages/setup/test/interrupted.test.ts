import assert from "node:assert/strict";
import { chmodSync, existsSync, mkdirSync, readFileSync, rmSync, writeFileSync } from "node:fs";
import { join } from "node:path";
import { test } from "node:test";

import { skip, world } from "./world.ts";

// A run that is killed partway (a crash, a closed terminal) must leave what the next setup or uninstall finishes from,
// and must never make setup take as its own what it can't tell it made. Each test kills a run in a child process at a
// step a fake agent names, then runs setup or uninstall again.

type World = ReturnType<typeof world>;
const record = (w: World) => {
  const path = join(w.home, ".pdd-kit", "setup.json");
  return existsSync(path) ? (JSON.parse(readFileSync(path, "utf8")) as Record<string, unknown>) : {};
};
const power = (w: World) => join(w.home, ".kiro", "powers", "installed", "pdd-kit");
const powerByHand = (w: World) => {
  mkdirSync(power(w), { recursive: true });
  writeFileSync(join(power(w), "plugin.json"), '{"name":"pdd-kit","by":"hand"}\n');
};
const exactCopies = (w: World) => writeFileSync(join(w.state, "kiro-exact"), "");
const ampSettings = (w: World) => join(w.home, ".config", "amp", "settings.json");
const pldbUrl = "https://pldb.kirancodes.me/mcp";
const pldbByHand = (w: World, server: Record<string, unknown>) => {
  mkdirSync(join(w.home, ".config", "amp"), { recursive: true });
  writeFileSync(ampSettings(w), JSON.stringify({ "amp.mcpServers": { pldb: server } }));
};
const hasPldb = (w: World) => existsSync(ampSettings(w)) && readFileSync(ampSettings(w), "utf8").includes("pldb");

test("a first setup killed right after Kiro CLI copied the power exactly leaves a power the next setup takes as setup's", { skip }, async () => {
  const w = world(["kiro-cli"]);
  exactCopies(w);
  w.killAfter("powers-install");
  assert.equal(w.inChild("setup", "--agents", "kiro").signal, "SIGKILL");
  assert.ok(existsSync(power(w)));
  const again = await w.setup("--agents", "kiro");
  assert.equal(again.status, 0, again.out);
  assert.match(again.out, /Kiro CLI\s+installed/);
  const removed = await w.uninstall(["--yes"]);
  assert.equal(removed.status, 0, removed.out);
  assert.ok(!existsSync(power(w)), removed.out);
});

test("an uninstall after a first setup killed right after Kiro CLI copied the power exactly removes it", { skip }, async () => {
  const w = world(["kiro-cli"]);
  exactCopies(w);
  w.killAfter("powers-install");
  assert.equal(w.inChild("setup", "--agents", "kiro").signal, "SIGKILL");
  const removed = await w.uninstall(["--yes"]);
  assert.equal(removed.status, 0, removed.out);
  assert.ok(!existsSync(power(w)), removed.out);
});

test("a power Kiro CLI left that isn't an exact copy, after a setup killed right after the install, stays, and setup says how to remove it", { skip }, async () => {
  const w = world(["kiro-cli"]);
  w.killAfter("powers-install");
  assert.equal(w.inChild("setup", "--agents", "kiro").signal, "SIGKILL");
  const again = await w.setup("--agents", "kiro");
  assert.equal(again.status, 1, again.out);
  assert.match(again.out, /stopped while it installed/);
  assert.match(again.out, /kiro-cli powers uninstall pdd-kit/);
  const removed = await w.uninstall(["--yes"]);
  assert.match(removed.out, /stopped while it installed/);
  assert.ok(existsSync(power(w)));
  assert.ok(!w.calls().includes("kiro-cli powers uninstall pdd-kit"), w.calls().join("\n"));
});

test("a power copied in by hand after a setup killed before Kiro CLI ran stays someone else's, for setup and for uninstall", { skip }, async () => {
  const w = world(["kiro-cli"]);
  w.killAfter("before-powers-install");
  assert.equal(w.inChild("setup", "--agents", "kiro").signal, "SIGKILL");
  assert.ok(!existsSync(power(w)));
  powerByHand(w);
  assert.equal((await w.setup("--agents", "kiro")).status, 1);
  assert.equal((await w.uninstall(["--yes"])).status, 0);
  assert.ok(existsSync(power(w)));
  assert.ok(!w.calls().includes("kiro-cli powers uninstall pdd-kit"), w.calls().join("\n"));
});

test("a setup killed before Kiro CLI ran leaves a claim the next uninstall drops when no power is there", { skip }, async () => {
  const w = world(["kiro-cli"]);
  w.killAfter("before-powers-install");
  assert.equal(w.inChild("setup", "--agents", "kiro").signal, "SIGKILL");
  assert.equal((await w.uninstall(["--yes"])).status, 0);
  assert.equal(record(w).kiroPending, undefined);
  powerByHand(w);
  assert.match((await w.setup("--agents", "kiro")).out, /setup didn't install/);
});

test("an uninstall killed right after Kiro CLI removed the power leaves a record the next uninstall clears", { skip }, async () => {
  const w = world(["kiro-cli"]);
  assert.equal((await w.setup("--agents", "kiro")).status, 0);
  w.killAfter("powers-uninstall");
  assert.equal(w.inChild("uninstall", "--yes").signal, "SIGKILL");
  assert.ok(!existsSync(power(w)));
  assert.equal((await w.uninstall(["--yes"])).status, 0);
  assert.equal(record(w).kiroPower, undefined);
});

test("a Kiro CLI install that fails leaves no claim, so a power copied in by hand later stays someone else's", { skip }, async () => {
  const w = world(["kiro-cli"]);
  writeFileSync(join(w.state, "fail-powers-install"), "");
  assert.equal((await w.setup("--agents", "kiro")).status, 1);
  assert.equal(record(w).kiroPending, undefined);
  rmSync(join(w.state, "fail-powers-install"));
  powerByHand(w);
  assert.match((await w.setup("--agents", "kiro")).out, /setup didn't install/);
});

test("an uninstall killed at a later agent keeps what it recorded for the agents before it", { skip }, async () => {
  const w = world(["kiro-cli", "amp"]);
  assert.equal((await w.setup()).status, 0);
  w.killAfter("before-mcp-remove");
  assert.equal(w.inChild("uninstall", "--yes").signal, "SIGKILL");
  assert.ok(!existsSync(power(w)));
  assert.equal(record(w).kiroPower, undefined);
});

test("a setup killed right after Amp added pldb leaves a server the next uninstall removes", { skip }, async () => {
  const w = world(["amp"]);
  w.killAfter("mcp-add");
  assert.equal(w.inChild("setup", "--agents", "amp").signal, "SIGKILL");
  assert.ok(hasPldb(w));
  assert.equal((await w.setup("--agents", "amp")).status, 0);
  const removed = await w.uninstall(["--yes"]);
  assert.equal(removed.status, 0, removed.out);
  assert.ok(w.calls().includes("amp mcp remove pldb"), w.calls().join("\n"));
  assert.ok(!hasPldb(w));
  assert.equal(record(w).ampPldb, undefined);
});

test("a pldb server with settings of its own, added by hand after a setup killed before Amp ran, stays", { skip }, async () => {
  const w = world(["amp"]);
  w.killAfter("before-mcp-add");
  assert.equal(w.inChild("setup", "--agents", "amp").signal, "SIGKILL");
  pldbByHand(w, { url: pldbUrl, headers: { Authorization: "Bearer mine" } });
  const removed = await w.uninstall(["--yes"]);
  assert.equal(removed.status, 0, removed.out);
  assert.match(removed.out, /Kept Amp's pldb server: its settings aren't exactly the ones setup adds/);
  assert.ok(!w.calls().includes("amp mcp remove pldb"), w.calls().join("\n"));
  assert.match(readFileSync(ampSettings(w), "utf8"), /Bearer mine/);
  assert.equal(record(w).ampPldb, undefined);
});

test("a setup killed before Amp added pldb leaves a claim that uninstall drops, and a pldb added later by hand stays", { skip }, async () => {
  const w = world(["amp"]);
  w.killAfter("before-mcp-add");
  assert.equal(w.inChild("setup", "--agents", "amp").signal, "SIGKILL");
  assert.ok(!hasPldb(w));
  assert.equal((await w.uninstall(["--yes"])).status, 0);
  assert.equal(record(w).ampPldb, undefined);
  pldbByHand(w, { url: pldbUrl });
  assert.equal((await w.uninstall(["--yes"])).status, 0);
  assert.ok(!w.calls().includes("amp mcp remove pldb"), w.calls().join("\n"));
  assert.ok(hasPldb(w));
});

test("a saved pldb claim is dropped when Amp holds a pldb server with another URL", { skip }, async () => {
  const w = world(["amp"]);
  w.killAfter("before-mcp-add");
  assert.equal(w.inChild("setup", "--agents", "amp").signal, "SIGKILL");
  pldbByHand(w, { url: "https://example.com/mcp" });
  assert.equal((await w.setup("--agents", "amp")).status, 0);
  assert.equal(record(w).ampPldb, undefined);
});

test("an uninstall that can't remove the pdd-kit command says so, and doesn't say to run the installer", { skip }, async () => {
  const w = world([]);
  const bin = join(w.home, ".local", "bin");
  writeFileSync(join(bin, "pdd-kit"), "#!/bin/sh\n# Installed by PDD Kit's installer.\n");
  chmodSync(bin, 0o555);
  try {
    const removed = await w.uninstall(["--yes"]);
    assert.equal(removed.status, 1, removed.out);
    assert.match(removed.out, /couldn't remove the pdd-kit command/);
    assert.doesNotMatch(removed.out, /after it removed the pdd-kit command/);
    assert.ok(existsSync(join(bin, "pdd-kit")));
  } finally {
    chmodSync(bin, 0o755);
  }
});
