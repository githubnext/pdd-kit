import "./support/setup.ts";
import assert from "node:assert/strict";
import { chmod, mkdir, mkdtemp, readFile, rm, writeFile } from "node:fs/promises";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { test } from "node:test";

import { dotnetProgram, dotnetSdk, projectSdk } from "../src/backends/pulse-csharp/dotnet.ts";
import { palcsSdkPin, sdkGlobalJson } from "../src/backends/pulse-csharp/setup.ts";

const skipOnWindows = process.platform === "win32" ? "the stand-in dotnet is a shell script" : false;

/**
 * A folder holding a stand-in `dotnet` whose `--version` prints FAKE_SDK, or fails with FAKE_SDK unset, and writes the
 * global.json it found in its folder to `<folder>/seen`; and a folder of its own to run from.
 */
async function standIn(t: { after(fn: () => Promise<void>): void }) {
  const root = await mkdtemp(join(tmpdir(), "pdd-kit-dotnet-"));
  t.after(() => rm(root, { recursive: true, force: true }));
  const bin = join(root, "bin");
  await mkdir(bin);
  await writeFile(join(bin, "dotnet"), [
    "#!/bin/sh",
    "PATH=/usr/bin:/bin",
    `cat global.json > "${join(root, "seen")}" 2>/dev/null || : > "${join(root, "seen")}"`,
    '[ "$1" = --version ] || exit 2',
    '[ -n "${FAKE_SDK:-}" ] || { echo "A compatible .NET SDK was not found." >&2; exit 155; }',
    'echo "$FAKE_SDK"',
    "",
  ].join("\n"));
  await chmod(join(bin, "dotnet"), 0o755);
  return { root, bin };
}

test("the pinned SDK is one version, and pdd-kit's own projects pin it with no roll-forward", () => {
  assert.equal(palcsSdkPin.version, "10.0.405");
  assert.deepEqual(JSON.parse(sdkGlobalJson), { sdk: { version: "10.0.405", rollForward: "disable" } });
});

test("dotnetSdk takes PATH's dotnet only when it runs exactly the pinned SDK under pdd-kit's global.json", { skip: skipOnWindows }, async t => {
  const { root, bin } = await standIn(t);
  const env = { ...process.env, PATH: bin, FAKE_SDK: "10.0.405" };
  assert.equal(await dotnetSdk(env), join(bin, "dotnet"));
  assert.deepEqual(JSON.parse(await readFile(join(root, "seen"), "utf8")), { sdk: { version: "10.0.405", rollForward: "disable" } }, "the check runs in a folder holding only pdd-kit's global.json");
});

test("dotnetSdk refuses another SDK, or a dotnet that can't run the pinned one, and says how to install it", { skip: skipOnWindows }, async t => {
  const { bin } = await standIn(t);
  await assert.rejects(dotnetSdk({ ...process.env, PATH: `${bin}/../bin`, FAKE_SDK: "10.0.300" }), /\.NET SDK 10\.0\.405 exactly.*runs SDK 10\.0\.300.*dotnet-install\.sh --version 10\.0\.405/);
  await assert.rejects(dotnetSdk({ ...process.env, PATH: `${bin}/./`, FAKE_SDK: "" }), /\.NET SDK 10\.0\.405 exactly.*can't run it: A compatible \.NET SDK was not found\./);
});

test("dotnet comes from PATH's absolute folders only: a relative entry names the folder a command runs in", { skip: skipOnWindows }, async t => {
  const { root } = await standIn(t);
  assert.throws(() => dotnetProgram({ PATH: "bin" }), /dotnet isn't on PATH: install \.NET SDK 10\.0\.405 exactly/);
  assert.equal(dotnetProgram({ PATH: `bin:${join(root, "bin")}` }), join(root, "bin", "dotnet"));
  await assert.rejects(dotnetSdk({ ...process.env, PATH: "bin" }), /dotnet isn't on PATH/);
});

test("projectSdk records what the project's own folder selects, and says so when dotnet can't tell", { skip: skipOnWindows }, async t => {
  const { root, bin } = await standIn(t);
  const project = join(root, "project");
  await mkdir(project);
  await writeFile(join(project, "global.json"), JSON.stringify({ sdk: { version: "9.0.100" } }));
  assert.equal(await projectSdk(join(bin, "dotnet"), project, { ...process.env, FAKE_SDK: "9.0.100" }), "9.0.100");
  assert.deepEqual(JSON.parse(await readFile(join(root, "seen"), "utf8")), { sdk: { version: "9.0.100" } }, "the project's own global.json, not pdd-kit's");
  assert.match(await projectSdk(join(bin, "dotnet"), project, { ...process.env, FAKE_SDK: "" }), /^unknown \(dotnet --version exited 155\)$/);
});
