import "./support/setup.ts";
import assert from "node:assert/strict";
import { execFile } from "node:child_process";
import { chmod, mkdir, mkdtemp, readdir, readFile, rm, stat, writeFile } from "node:fs/promises";
import { createHash } from "node:crypto";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { test } from "node:test";
import { promisify } from "node:util";

import { elanInstallLines, leanToolchainInstallLines, pinnedLeanEnvironment, pinnedLeanLines, pinnedLeanPackageLines } from "../src/backends/lean-kit/elan.ts";
import { elanPin, leanToolchainPin } from "../src/backends/lean-kit/pins.ts";
import { lscPin } from "../src/backends/lemmascript/lsc.ts";
import { lemmascript } from "../src/backends/lemmascript/index.ts";

const run = promisify(execFile);
const skipWithoutShell = process.platform === "win32" ? "the fake elan-init and its archive are a shell script and a tar.gz" : false;
const releases = `https://github.com/leanprover/elan/releases/download/v${elanPin.version}/`;

test("setup and CI install the pinned elan from its release archive, checked by SHA-256, before the Lean toolchain", () => {
  const script = lemmascript.setup.install[1]!.argv[2]!;
  assert.deepEqual(lemmascript.setup.install[1]!.argv.slice(0, 2), ["sh", "-c"]);
  for (const { file, sha256 } of Object.values(elanPin.archives)) {
    assert.ok(script.includes(`archive=${file} pinned=${sha256}`), `${file} is pinned with its SHA-256`);
  }
  assert.ok(script.includes(releases), "it downloads from the pinned release");
  assert.doesNotMatch(script, /elan-init\.sh|raw\.githubusercontent|master/, "never elan's unpinned installer script");
  assert.ok(script.indexOf("not the $pinned pdd-kit pins") < script.indexOf("tar -xzf"), "the checksum is checked before anything is unpacked");
  assert.match(script, /"\$curl" --disable --proto '=https' --tlsv1\.2 /, "curl reads no configuration file: --disable is its first argument");
  assert.deepEqual(lemmascript.ci.install.map(step => step.run.argv[0]), ["npm", "sh", "sh", "sh"]);
  assert.equal(lemmascript.ci.install[1]!.run, lemmascript.setup.install[1]);
  assert.match(lemmascript.ci.install[1]!.name, /pinned elan/);
  assert.ok(lemmascript.setup.pins.some(pin => pin.tool === "elan" && pin.version === elanPin.version));
});

test("setup and CI install the pinned Lean toolchain from its release zip, checked by SHA-256, where elan finds it, and never ask elan to download one", () => {
  assert.equal(leanToolchainPin.toolchain, lscPin.lean, "the toolchain installed is the one LemmaScript's lean-toolchain names");
  const script = lemmascript.setup.install[2]!.argv[2]!;
  assert.deepEqual(lemmascript.setup.install[2]!.argv.slice(0, 2), ["sh", "-c"]);
  for (const { file, sha256 } of Object.values(leanToolchainPin.archives)) {
    assert.ok(script.includes(`archive=${file} pinned=${sha256}`), `${file} is pinned with its SHA-256`);
  }
  assert.ok(script.includes(`https://github.com/leanprover/lean4/releases/download/v${leanToolchainPin.version}/$archive`));
  assert.ok(script.indexOf("not the $pinned pdd-kit pins") < script.indexOf("unzip"), "the checksum is checked before anything is unpacked");
  assert.equal(lemmascript.ci.install[2]!.run, lemmascript.setup.install[2]);
  for (const command of [...lemmascript.setup.install, ...lemmascript.ci.install.map(step => step.run)]) {
    assert.doesNotMatch(command.argv.join(" "), /elan toolchain install|elan-init\.sh/, "no unpinned download");
  }
});

/**
 * The install script with its download pointed at `folder`, a local copy of the release, and `machine` in place of what
 * `uname` says when given; nothing else in it changes, so its checksum and unpack steps are the ones setup and CI run.
 */
const localScript = (folder: string, replace: Readonly<Record<string, string>> = {}, lines = elanInstallLines(), release = releases) => {
  let script = lines.join("\n").replace(release, `file://${folder}/`).replace("--proto '=https'", "--proto '=https,file'");
  for (const [from, to] of Object.entries(replace)) script = script.replace(from, to);
  return script;
};

/** A release folder with a fake elan-init, packed the way elan packs it, under every tar.gz name the pin has. */
async function fakeRelease(root: string): Promise<{ folder: string; sha256: string; ran: string }> {
  const folder = join(root, "release");
  const pack = join(root, "pack");
  const ran = join(root, "ran");
  await mkdir(folder, { recursive: true });
  await mkdir(pack, { recursive: true });
  await writeFile(join(pack, "elan-init"), `#!/bin/sh\nprintf '%s\\n' "$@" > '${ran}'\n`);
  await chmod(join(pack, "elan-init"), 0o755);
  const archive = join(root, "elan.tar.gz");
  await run("tar", ["-czf", archive, "-C", pack, "elan-init"]);
  const bytes = await readFile(archive);
  for (const { file } of Object.values(elanPin.archives)) if (file.endsWith(".tar.gz")) await writeFile(join(folder, file), bytes);
  return { folder, sha256: createHash("sha256").update(bytes).digest("hex"), ran };
}

const exists = (path: string) => stat(path).then(() => true, () => false);

test("an archive whose SHA-256 isn't the pinned one stops the install before it is unpacked or run", { skip: skipWithoutShell }, async () => {
  const root = await mkdtemp(join(tmpdir(), "pdd-kit-elan-"));
  try {
    const { folder, ran } = await fakeRelease(root);
    const failed = await run("sh", ["-c", localScript(folder)], { env: { PATH: "/usr/bin:/bin", HOME: root } }).then(() => undefined, (error: { code: number; stderr: string }) => error);
    assert.equal(failed?.code, 1);
    assert.match(failed!.stderr, /^elan-[\w-]+\.tar\.gz has SHA-256 [0-9a-f]{64}, not the [0-9a-f]{64} pdd-kit pins, so nothing was installed$/m);
    assert.equal(await exists(ran), false, "elan-init never ran");
  } finally {
    await rm(root, { recursive: true, force: true });
  }
});

test("the pinned archive's elan-init runs as elan's own installer runs it, and GitHub Actions' later steps find elan", { skip: skipWithoutShell }, async () => {
  const root = await mkdtemp(join(tmpdir(), "pdd-kit-elan-"));
  try {
    const { folder, sha256, ran } = await fakeRelease(root);
    const pinned = Object.fromEntries(Object.values(elanPin.archives).map(({ sha256: pin }) => [`pinned=${pin}`, `pinned=${sha256}`]));
    let script = localScript(folder);
    for (const [from, to] of Object.entries(pinned)) script = script.replace(from, to);
    const githubPath = join(root, "github-path");
    await run("sh", ["-c", script], { env: { PATH: "/usr/bin:/bin", HOME: root, ELAN_HOME: join(root, "elan-home"), GITHUB_PATH: githubPath } });
    assert.equal(await readFile(ran, "utf8"), "-y\n--default-toolchain\nnone\n");
    assert.equal(await readFile(githubPath, "utf8"), `${join(root, "elan-home")}/bin\n`);
  } finally {
    await rm(root, { recursive: true, force: true });
  }
});

test("a machine the pin has no archive for stops before anything is downloaded, and an elan already on PATH is left as it is", { skip: skipWithoutShell }, async () => {
  const root = await mkdtemp(join(tmpdir(), "pdd-kit-elan-"));
  try {
    const { folder, ran } = await fakeRelease(root);
    const unknown = localScript(folder, { 'system="$(command -p uname -s)-$(command -p uname -m)"': 'system="Plan9-mips"' });
    const failed = await run("sh", ["-c", unknown], { env: { PATH: "/usr/bin:/bin", HOME: root } }).then(() => undefined, (error: { code: number; stderr: string }) => error);
    assert.equal(failed?.code, 1);
    assert.equal(failed!.stderr.trim(), `pdd-kit pins no archive of elan ${elanPin.version} for this machine (Plan9-mips), so nothing was installed`);
    const bin = join(root, "bin");
    await mkdir(bin);
    await writeFile(join(bin, "elan"), "#!/bin/sh\n");
    await chmod(join(bin, "elan"), 0o755);
    await run("sh", ["-c", localScript(folder)], { env: { PATH: `${bin}:/usr/bin:/bin`, HOME: root } });
    assert.equal(await exists(ran), false);
  } finally {
    await rm(root, { recursive: true, force: true });
  }
});

const leanReleases = `https://github.com/leanprover/lean4/releases/download/v${leanToolchainPin.version}/`;
const skipWithoutZip = skipWithoutShell || (process.platform === "win32" ? "zip" : false);

/** A release folder with a fake Lean toolchain zip, one `lean-<version>-<platform>` folder with `bin/lean`, under every zip name the pin has. */
async function fakeLeanRelease(root: string, withLean = true): Promise<{ folder: string; sha256: string }> {
  const folder = join(root, "lean-release");
  const pack = join(root, "lean-pack");
  await mkdir(folder, { recursive: true });
  await mkdir(join(pack, "lean-4.34.0-test", "bin"), { recursive: true });
  await writeFile(join(pack, "lean-4.34.0-test", "bin", withLean ? "lean" : "lake"), "#!/bin/sh\necho fake lean\n");
  await chmod(join(pack, "lean-4.34.0-test", "bin", withLean ? "lean" : "lake"), 0o755);
  const archive = join(root, "lean.zip");
  await run("zip", ["-qr", archive, "lean-4.34.0-test"], { cwd: pack });
  const bytes = await readFile(archive);
  for (const { file } of Object.values(leanToolchainPin.archives)) await writeFile(join(folder, file), bytes);
  return { folder, sha256: createHash("sha256").update(bytes).digest("hex") };
}

const leanScript = (folder: string, sha256?: string) => {
  let script = localScript(folder, {}, leanToolchainInstallLines(), leanReleases);
  if (sha256 !== undefined) for (const { sha256: pin } of Object.values(leanToolchainPin.archives)) script = script.replace(`pinned=${pin}`, `pinned=${sha256}`);
  return script;
};

test("a Lean zip whose SHA-256 isn't the pinned one stops the install before it is unpacked, and nothing lands in elan's toolchains", { skip: skipWithoutZip }, async () => {
  const root = await mkdtemp(join(tmpdir(), "pdd-kit-lean-"));
  try {
    const { folder } = await fakeLeanRelease(root);
    const elanHome = join(root, "elan-home");
    const failed = await run("sh", ["-c", leanScript(folder)], { env: { PATH: "/usr/bin:/bin", HOME: root, ELAN_HOME: elanHome } }).then(() => undefined, (error: { code: number; stderr: string }) => error);
    assert.equal(failed?.code, 1);
    assert.match(failed!.stderr, /^lean-4\.34\.0-[\w]+\.zip has SHA-256 [0-9a-f]{64}, not the [0-9a-f]{64} pdd-kit pins, so nothing was installed$/m);
    assert.deepEqual(await readdir(join(elanHome, "toolchains")), [], "the work folder is gone and no toolchain is there");
  } finally {
    await rm(root, { recursive: true, force: true });
  }
});

test("the pinned Lean zip's toolchain moves to the folder elan names leanprover/lean4:v4.34.0, with no elan on PATH, and a folder already there is left as it is", { skip: skipWithoutZip }, async () => {
  const root = await mkdtemp(join(tmpdir(), "pdd-kit-lean-"));
  try {
    const { folder, sha256 } = await fakeLeanRelease(root);
    const elanHome = join(root, "elan-home");
    const env = { PATH: "/usr/bin:/bin", HOME: root, ELAN_HOME: elanHome };
    await run("sh", ["-c", leanScript(folder, sha256)], { env });
    const toolchain = join(elanHome, "toolchains", "leanprover--lean4---v4.34.0");
    assert.equal(await readFile(join(toolchain, "bin", "lean"), "utf8"), "#!/bin/sh\necho fake lean\n");
    assert.deepEqual(await readdir(join(elanHome, "toolchains")), ["leanprover--lean4---v4.34.0"], "only the toolchain, no work folder");
    await writeFile(join(toolchain, "kept"), "");
    await run("sh", ["-c", leanScript(folder, sha256)], { env });
    assert.equal(await exists(join(toolchain, "kept")), true, "a toolchain folder already there is left as it is");
  } finally {
    await rm(root, { recursive: true, force: true });
  }
});

test("a checked Lean zip without one toolchain folder holding bin/lean installs nothing", { skip: skipWithoutZip }, async () => {
  const root = await mkdtemp(join(tmpdir(), "pdd-kit-lean-"));
  try {
    const { folder, sha256 } = await fakeLeanRelease(root, false);
    const elanHome = join(root, "elan-home");
    const failed = await run("sh", ["-c", leanScript(folder, sha256)], { env: { PATH: "/usr/bin:/bin", HOME: root, ELAN_HOME: elanHome } }).then(() => undefined, (error: { code: number; stderr: string }) => error);
    assert.equal(failed?.code, 1);
    assert.match(failed!.stderr, /holds no one toolchain folder with bin\/lean, so nothing was installed/);
    assert.deepEqual(await readdir(join(elanHome, "toolchains")), []);
  } finally {
    await rm(root, { recursive: true, force: true });
  }
});

/** A Lake package folder whose lean-toolchain says `named`, with a fake `lake` on PATH that records how it ran. */
async function guardedPackage(root: string, named: string | undefined): Promise<{ pkg: string; bin: string; ran: string }> {
  const pkg = join(root, "pkg");
  const bin = join(root, "bin");
  const ran = join(root, "lake-ran");
  await mkdir(pkg, { recursive: true });
  await mkdir(bin, { recursive: true });
  if (named !== undefined) await writeFile(join(pkg, "lean-toolchain"), named);
  await writeFile(join(bin, "lake"), `#!/bin/sh\nprintf '%s\\n' "$ELAN_TOOLCHAIN" > '${ran}'\n`);
  await chmod(join(bin, "lake"), 0o755);
  return { pkg, bin, ran };
}

const guardedBuild = [...pinnedLeanLines(), 'cd "$1"', ...pinnedLeanPackageLines(), "lake build"].join("\n");

test("a build runs lake only through the installed pinned toolchain, with ELAN_TOOLCHAIN naming it, so elan selects nothing it would download", { skip: skipWithoutShell }, async () => {
  const root = await mkdtemp(join(tmpdir(), "pdd-kit-lean-guard-"));
  try {
    const { pkg, bin, ran } = await guardedPackage(root, "leanprover/lean4:v4.34.0\r\n");
    const elanHome = join(root, "elan-home");
    await mkdir(join(elanHome, "toolchains", "leanprover--lean4---v4.34.0", "bin"), { recursive: true });
    await writeFile(join(elanHome, "toolchains", "leanprover--lean4---v4.34.0", "bin", "lean"), "");
    await run("sh", ["-c", guardedBuild, "guard", pkg], { env: { PATH: `${bin}:/usr/bin:/bin`, HOME: root, ELAN_HOME: elanHome, ELAN_TOOLCHAIN: "leanprover/lean4:v4.30.0" } });
    assert.equal(await readFile(ran, "utf8"), "leanprover/lean4:v4.34.0\n", "a lean-toolchain with a Windows line ending is the pinned one, and an ELAN_TOOLCHAIN set before is replaced");
  } finally {
    await rm(root, { recursive: true, force: true });
  }
});

test("a Lake package whose lean-toolchain names another toolchain, or none, stops before lake, and so does a machine without the pinned toolchain installed", { skip: skipWithoutShell }, async () => {
  const root = await mkdtemp(join(tmpdir(), "pdd-kit-lean-guard-"));
  try {
    const elanHome = join(root, "elan-home");
    await mkdir(join(elanHome, "toolchains", "leanprover--lean4---v4.34.0", "bin"), { recursive: true });
    await writeFile(join(elanHome, "toolchains", "leanprover--lean4---v4.34.0", "bin", "lean"), "");
    for (const [named, says] of [["leanprover/lean4:v4.30.0\n", "leanprover/lean4:v4.30.0"], ["leanprover/lean4:4.34.0\n", "leanprover/lean4:4.34.0"], [undefined, "no toolchain"]] as const) {
      const { pkg, bin, ran } = await guardedPackage(join(root, String(says).replace(/\W/g, "-")), named);
      const failed = await run("sh", ["-c", guardedBuild, "guard", pkg], { env: { PATH: `${bin}:/usr/bin:/bin`, HOME: root, ELAN_HOME: elanHome } }).then(() => undefined, (error: { code: number; stderr: string }) => error);
      assert.equal(failed?.code, 1, says);
      assert.equal(failed!.stderr.trim(), `${pkg}/lean-toolchain names ${says}, not leanprover/lean4:v4.34.0, the toolchain PDD Kit pins and checks, so elan didn't run and downloaded nothing: name leanprover/lean4:v4.34.0 there`);
      assert.equal(await exists(ran), false, "lake never ran");
    }
    const { pkg, bin, ran } = await guardedPackage(join(root, "missing"), "leanprover/lean4:v4.34.0\n");
    const failed = await run("sh", ["-c", guardedBuild, "guard", pkg], { env: { PATH: `${bin}:/usr/bin:/bin`, HOME: root, ELAN_HOME: join(root, "empty-elan") } }).then(() => undefined, (error: { code: number; stderr: string }) => error);
    assert.equal(failed?.code, 1);
    assert.match(failed!.stderr, /^Lean 4\.34\.0 isn't where elan finds it \(.*empty-elan\/toolchains\/leanprover--lean4---v4\.34\.0\), so elan didn't run and downloaded nothing/);
    assert.equal(await exists(ran), false, "lake never ran");
  } finally {
    await rm(root, { recursive: true, force: true });
  }
});

test("pdd-kit's own Lean runs get the same answer: ELAN_TOOLCHAIN naming the pinned toolchain, or why not", async () => {
  const root = await mkdtemp(join(tmpdir(), "pdd-kit-lean-guard-"));
  try {
    const elanHome = join(root, "elan-home");
    await mkdir(join(elanHome, "toolchains", "leanprover--lean4---v4.34.0", "bin"), { recursive: true });
    await writeFile(join(elanHome, "toolchains", "leanprover--lean4---v4.34.0", "bin", "lean"), "");
    await writeFile(join(root, "lean-toolchain"), "leanprover/lean4:v4.34.0\n");
    const ok = await pinnedLeanEnvironment(root, { ELAN_HOME: elanHome, ELAN_TOOLCHAIN: "other" });
    assert.ok("env" in ok && ok.env.ELAN_TOOLCHAIN === "leanprover/lean4:v4.34.0");
    const missing = await pinnedLeanEnvironment(root, { ELAN_HOME: join(root, "empty") });
    assert.ok("problem" in missing && missing.problem.startsWith("Lean 4.34.0 isn't where elan finds it"));
    await writeFile(join(root, "lean-toolchain"), "leanprover/lean4:v4.30.0\n");
    const other = await pinnedLeanEnvironment(root, { ELAN_HOME: elanHome });
    assert.ok("problem" in other && other.problem.includes("names leanprover/lean4:v4.30.0, not leanprover/lean4:v4.34.0"));
  } finally {
    await rm(root, { recursive: true, force: true });
  }
});
