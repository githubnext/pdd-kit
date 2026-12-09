import assert from "node:assert/strict";
import { execFileSync, spawnSync } from "node:child_process";
import { existsSync, readdirSync, statSync } from "node:fs";
import { createServer } from "node:net";
import { join } from "node:path";
import { test } from "node:test";

import { home, shortSocketFolder, temporary } from "./support/hermetic.ts";

const hermetic = new URL("./support/hermetic.ts", import.meta.url).href;
const windows = process.platform === "win32";

test("a test file's process gets a temporary folder of its own behind a link, beside its runner's, and removes it when it exits", () => {
  const script = [
    'const { execFileSync } = require("node:child_process");',
    'const { realpathSync } = require("node:fs");',
    'const { tmpdir } = require("node:os");',
    `const child = execFileSync(process.execPath, ["--import", ${JSON.stringify(hermetic)}, "-p", "require('node:os').tmpdir()"], { encoding: "utf8" }).trim();`,
    "console.log(JSON.stringify({ folder: tmpdir(), real: realpathSync(tmpdir()), child }));",
  ].join("\n");
  const { folder, real, child } = JSON.parse(execFileSync(process.execPath, ["--import", hermetic, "-e", script], { encoding: "utf8" })) as { folder: string; real: string; child: string };
  assert.notEqual(real, folder, "the folder's real path differs from the path it's reached by");
  assert.ok(!child.startsWith(folder), `${child} is beside ${folder}, not inside it`);
  assert.equal(child.length, folder.length, "a path doesn't grow at each level");
  assert.equal(existsSync(folder), false, "the process removed its folder when it exited");
  assert.equal(existsSync(child), false, "and so did its child");
});

test("temporary(t) makes a new, empty folder for each call, removed once the test and its after hooks are done", async t => {
  const made: string[] = [];
  const seenByHook: boolean[] = [];
  await t.test("a test that makes two, and a hook that looks in one after the test", inner => {
    made.push(temporary(inner), temporary(inner, "named-"));
    for (const folder of made) assert.deepEqual(readdirSync(folder), []);
    assert.notEqual(made[0], made[1]);
    // A hook added after the folders are made, as a helper's would be: Node runs after hooks in the order they were added.
    inner.after(() => { seenByHook.push(existsSync(made[0]!)); });
  });
  assert.deepEqual(seenByHook, [true], "the folder outlives the test's own after hooks");
  assert.deepEqual(made.filter(folder => existsSync(folder)), []);
});

test("home(t) is a home a git commit takes its author from, and bash started there runs no start-up file", t => {
  const folder = home(t);
  const env = { ...Object.fromEntries(Object.entries(process.env).filter(([name]) => !name.startsWith("GIT_"))), HOME: folder, USERPROFILE: folder, XDG_CONFIG_HOME: join(folder, ".config") };
  const repository = temporary(t);
  const git = (...args: string[]) => execFileSync("git", ["-C", repository, ...args], { env, encoding: "utf8" }).trim();
  git("init", "-q");
  git("commit", "-q", "--allow-empty", "-m", "first");
  assert.equal(git("log", "-1", "--format=%an <%ae>"), "pdd-kit tests <tests@example.com>");
  if (windows) return;
  // Node's default stdio gives bash a socket for stdin, which makes Debian's and Ubuntu's bash read ~/.bashrc.
  const shell = spawnSync("bash", ["-c", 'printf %s "$PATH"'], { env: { HOME: folder, PATH: "/usr/bin:/bin" }, encoding: "utf8" });
  assert.equal(shell.stdout, "/usr/bin:/bin");
});

test("shortSocketFolder(t) holds a Unix socket with an 80-byte name, however long the runner's temporary folder", { skip: windows && "Windows names its pipes, not folders" }, async t => {
  const folder = shortSocketFolder(t);
  assert.ok(statSync(folder).isDirectory());
  const server = createServer();
  await new Promise<void>((listening, failed) => server.once("error", failed).listen(join(folder, "s".repeat(80)), listening));
  await new Promise(closed => server.close(closed));
});
