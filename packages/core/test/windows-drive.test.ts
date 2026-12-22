import { temporary } from "./support/hermetic.ts";
import "./support/setup.ts";
import assert from "node:assert/strict";
import { execFileSync, spawnSync } from "node:child_process";
import { existsSync } from "node:fs";
import { mkdir, readFile, rm, symlink, writeFile } from "node:fs/promises";
import { join } from "node:path";
import { test } from "node:test";

import { registry } from "../src/backends/registry.ts";
import { runTool } from "../src/backends/tool-cli.ts";
import type { ProofBackend } from "../src/backends/types.ts";
import { readReceipt } from "../src/progress/receipts.ts";
import { needsNativeAddon } from "./support/native-addon.ts";
import { existingRealPath, mountLines, onWindowsDrives, readMountinfo, receiptDriveHint, unescapeField, windowsDriveWarning } from "../src/windows-drive.ts";

// Lines of /proc/self/mountinfo as WSL 2 writes them: the Linux disk, with optional fields before the separator, a tmpfs,
// WSL's own 9P drivers, drive C: (9P serving drvfs) without metadata as this machine mounts it, drive D: with metadata,
// and a drive whose mount point has a space.
/** mountinfo and the paths in it are Linux's: on Windows a path such as / resolves to a drive, and paths join with \\. */
const linuxOnly = { skip: process.platform === "win32" ? "mountinfo is Linux's" : false };

const mountinfo = [
  "64 1 8:48 / / rw,relatime shared:1 master:2 - ext4 /dev/sdd rw,discard,errors=remount-ro,data=ordered",
  "70 64 0:31 / /tmp rw,nosuid,nodev - tmpfs tmpfs rw,size=29000000k",
  "138 64 0:36 / /usr/lib/wsl/drivers ro,nosuid,nodev,noatime - 9p drivers ro,aname=drivers;fmask=222;dmask=222,cache=0x5,access=client,msize=65536,trans=fd,rfd=8,wfd=8",
  "83 64 0:46 / /mnt/c rw,noatime - 9p C:\\134 rw,aname=drvfs;path=C:\\;uid=1000;gid=1000;symlinkroot=/mnt/,cache=0x5,access=client,msize=65536,trans=fd,rfd=6,wfd=6",
  "84 64 0:47 / /mnt/d rw,noatime - 9p D:\\134 rw,aname=drvfs;path=D:\\;uid=1000;gid=1000;metadata;symlinkroot=/mnt/,cache=0x5,access=client,msize=65536,trans=fd,rfd=7,wfd=7",
  "96 64 0:59 / /mnt/my\\040drive rw,noatime - 9p E:\\134 rw,aname=drvfs;path=E:\\",
  "",
].join("\n");

test("mountinfo's fields are read past the optional ones, with their octal escapes undone", () => {
  assert.equal(unescapeField("/mnt/my\\040drive\\011x\\012y\\134z"), "/mnt/my drive\tx\ny\\z");
  const lines = mountLines(mountinfo);
  assert.deepEqual(lines.map(line => line.entry.mountPoint), ["/", "/tmp", "/usr/lib/wsl/drivers", "/mnt/c", "/mnt/d", "/mnt/my drive"]);
  assert.deepEqual(lines[0], { entry: { mountPoint: "/", fsType: "ext4", superOptions: "rw,discard,errors=remount-ro,data=ordered" }, source: "/dev/sdd" });
  assert.equal(lines[3]!.source, "C:\\");
  assert.deepEqual(mountLines("not a mountinfo line\n\n"), []);
});

test("a folder that doesn't exist yet is on the mount of the nearest folder above it that does", () => {
  const root = temporary("windows-drive-");
  assert.equal(existingRealPath(join(root, "not", "made", "yet")), existingRealPath(root));
});

test("the places on a Windows drive are found by mount, with or without metadata, and nothing else is", linuxOnly, async () => {
  const fake = (path: string) => ({ what: "project" as const, path });
  // Paths that exist on every Linux machine stand in for the real path's mount: / on the Linux disk, and the rest
  // checked through the lines above.
  assert.deepEqual(onWindowsDrives([fake("/")], mountinfo), []);
  assert.deepEqual(onWindowsDrives([fake("/")], undefined), []);
  const drive = mountinfo.replace(" / / rw,relatime", " / /x rw,relatime").replace("/mnt/c rw,noatime", "/ rw,noatime");
  const [found] = onWindowsDrives([fake("/")], drive);
  assert.deepEqual(found && { source: found.source, mountPoint: found.mountPoint, metadata: found.metadata }, { source: "C:\\", mountPoint: "/", metadata: false });
  const withMetadata = mountinfo.replace(" / / rw,relatime", " / /x rw,relatime").replace("/mnt/d rw,noatime", "/ rw,noatime");
  assert.equal(onWindowsDrives([fake("/")], withMetadata)[0]?.metadata, true);
});

test("a folder linked to a Windows drive is found where its link leads", linuxOnly, async () => {
  const root = temporary("windows-drive-");
  const target = join(root, "on-the-drive");
  await mkdir(target);
  await symlink(target, join(root, "project"));
  const real = existingRealPath(target)!;
  const bound = `${mountinfo}130 64 0:58 /Users/me/proj ${real.replaceAll(" ", "\\040")} rw,noatime - 9p C:\\134 rw,aname=drvfs;path=C:\\\n`;
  const [found] = onWindowsDrives([{ what: "project", path: join(root, "project") }], bound);
  assert.equal(found?.real, real);
  assert.equal(found?.mountPoint, real);
  assert.deepEqual(onWindowsDrives([{ what: "project", path: root }], bound), []);
});

test("the warning names each place, what the drive costs, and how to move each off it", linuxOnly, () => {
  const place = { real: "/mnt/c/Users/me/trial", source: "C:\\", mountPoint: "/mnt/c", metadata: false };
  assert.equal(windowsDriveWarning([]), undefined);
  const warning = windowsDriveWarning([
    { ...place, what: "project", path: place.real },
    { ...place, what: "lake", path: `${place.real}/.lake`, real: `${place.real}/.lake` },
    { ...place, what: "temp", path: "/mnt/c/Temp", real: "/mnt/c/Temp" },
  ], { WSL_DISTRO_NAME: "Ubuntu" })!;
  assert.match(warning, /these folders are on a Windows drive/);
  assert.match(warning, /the project: \/mnt\/c\/Users\/me\/trial \(C:\\ at \/mnt\/c\)/);
  assert.doesNotMatch(warning, /\.lake:/, "a .lake inside the project is there because the project is");
  assert.match(warning, /TMPDIR: \/mnt\/c\/Temp/);
  assert.match(warning, /mounted without metadata.*can't count toward proved/);
  assert.match(warning, /Clone the project into the Linux filesystem, such as ~\/trial, and open it from Windows as \\\\wsl\$\\Ubuntu\\.*\\trial\./);
  assert.match(warning, /Set TMPDIR to a folder in the Linux filesystem/);
  const metadata = windowsDriveWarning([{ ...place, metadata: true, what: "project", path: place.real }])!;
  assert.doesNotMatch(metadata, /without metadata/);
  assert.match(windowsDriveWarning([{ ...place, what: "work", path: place.real }])!, /Choose a --work in the Linux filesystem/);
  assert.match(windowsDriveWarning([{ ...place, what: "tools", path: place.real }])!, /^pdd-kit: this folder is on a Windows drive/);
  assert.match(windowsDriveWarning([{ ...place, what: "tools", path: place.real }])!, /Set PDD_KIT_TOOLS_HOME/);
});

const native = { skip: needsNativeAddon };

test("a receipt's likely cause is named only for a project on a Windows drive, and without metadata as the private folder it can't make", linuxOnly, () => {
  const atRoot = (line: string) => mountinfo.replace(" / / rw,relatime", " / /x rw,relatime").replace(`${line} rw,noatime`, "/ rw,noatime");
  assert.equal(receiptDriveHint("/", {}, mountinfo), undefined);
  assert.match(receiptDriveHint("/", { WSL_DISTRO_NAME: "Ubuntu" }, atRoot("/mnt/c"))!, /^The project is on a Windows drive \(C:\\ at \/\), mounted without metadata, where every folder shows every permission bit, so the folder a receipt is staged in can't be made private to you\. Clone the project into the Linux filesystem/);
  assert.match(receiptDriveHint("/", {}, atRoot("/mnt/d"))!, /^The project is on a Windows drive \(D:\\ at \/\), where folders may not keep the Linux permissions/);
});

// On WSL, the real drive C: and a folder in the Linux filesystem: the drive is found and the Linux folder isn't.
const drive = "/mnt/c/Users/disamhembere/AppData/Local/Temp";
test("on this machine's real drive C:, a scratch folder is on a Windows drive and a Linux folder isn't", { skip: !existsSync(drive) || readMountinfo() === undefined }, async () => {
  const scratch = join(drive, `pdd-kit-740-${process.pid}`);
  await mkdir(scratch);
  try {
    const live = await readFile("/proc/self/mountinfo", "utf8");
    const [found] = onWindowsDrives([{ what: "project", path: join(scratch, "not-made-yet") }], live);
    assert.equal(found?.mountPoint, "/mnt/c");
    assert.equal(found?.source, "C:\\");
    assert.deepEqual(onWindowsDrives([{ what: "project", path: temporary("windows-drive-") }], live), []);
  } finally {
    await rm(scratch, { recursive: true, force: true });
  }
});

/** The registered LemmaScript backend with a ready check that passes at once. */
const passingReady: ProofBackend = (() => {
  const real = registry.find(entry => entry.id === "lemmascript")!;
  return { ...real, setup: { ...real.setup, ready: { argv: [process.execPath, "-e", "process.exit(0)"] } } };
})();

/** Runs `pdd-kit tool lemmascript ready` in `cwd`, a project whose progress is kept, as a skill runs it there. */
async function ready(cwd: string): Promise<{ code: number; err: string }> {
  const err: string[] = [];
  const before = process.cwd();
  process.chdir(cwd);
  try {
    const code = await runTool("lemmascript", "ready", [], { out: () => {}, err: text => void err.push(text) }, new AbortController().signal, [passingReady]);
    return { code, err: err.join("") };
  } finally {
    process.chdir(before);
  }
}

async function keptProject(root: string): Promise<void> {
  execFileSync("git", ["init", "-q", root]);
  await mkdir(join(root, ".pdd-kit", "state"), { recursive: true });
}

test("a ready check whose receipt can't be written still passes, and says the progress record can't count it", native, async () => {
  const root = temporary("windows-drive-receipt-");
  await keptProject(root);
  const written = await ready(root);
  assert.equal(written.code, 0, written.err);
  assert.equal(written.err, "");
  assert.equal((await readReceipt(root, "lemmascript", "ready"))?.runs[0]?.exitCode, 0);
  await rm(join(root, ".pdd-kit", "state", "receipts"), { recursive: true });
  await writeFile(join(root, ".pdd-kit", "state", "receipts"), "not a folder\n");
  const refused = await ready(root);
  assert.equal(refused.code, 0, "the check's own exit code stands");
  assert.match(refused.err, /^pdd-kit couldn't record this run for the progress record: .*\nlemmascript ready ran, and its output and exit code stand, but no receipt of this run was written, so the progress record can't count it\.\n$/);
});

test("on this machine's real drive C:, ready warns once, names the drive as the receipt's likely cause, and a Linux copy keeps its receipt", { skip: needsNativeAddon || !existsSync(drive) || readMountinfo() === undefined }, async () => {
  const scratch = join(drive, `pdd-kit-740-${process.pid}`);
  await keptProject(scratch);
  try {
    const onDrive = await ready(scratch);
    assert.equal(onDrive.code, 0, onDrive.err);
    assert.equal(onDrive.err.match(/is on a Windows drive/g)?.length, 1, onDrive.err);
    assert.match(onDrive.err, /the project: .*pdd-kit-740-\d+ \(C:\\ at \/mnt\/c\)/);
    const metadata = mountLines(await readFile("/proc/self/mountinfo", "utf8")).find(line => line.entry.mountPoint === "/mnt/c")!.entry.superOptions.split(/[,;]/).includes("metadata");
    if (!metadata) {
      assert.match(onDrive.err, /\/mnt\/c is mounted without metadata/);
      assert.match(onDrive.err, /the folder made to stage it changed, so nothing was written to it/);
      assert.match(onDrive.err, /no receipt of this run was written/);
      assert.equal(await readReceipt(scratch, "lemmascript", "ready"), undefined);
    }
    assert.match(onDrive.err, /Clone the project into the Linux filesystem/);
    const linux = temporary("windows-drive-linux-");
    await keptProject(linux);
    const inLinux = await ready(linux);
    assert.equal(inLinux.err, "");
    assert.equal((await readReceipt(linux, "lemmascript", "ready"))?.runs[0]?.exitCode, 0);
  } finally {
    await rm(scratch, { recursive: true, force: true });
  }
});

test("on this machine's real drive C:, mutate warns about a --work there when it starts, and not about one in the Linux filesystem", { skip: !existsSync(drive) || readMountinfo() === undefined }, async () => {
  const root = temporary("windows-drive-mutate-");
  const mutate = (work: string) => spawnSync(process.execPath, [join(import.meta.dirname, "..", "bin", "pdd-kit.mjs"), "tool", "lemmascript", "mutate", "--kind", "spec", "--work", work, "--out", join(root, "report.json"), "missing.ts"], { cwd: root, encoding: "utf8" });
  const onDrive = mutate(join(drive, `pdd-kit-740-work-${process.pid}`));
  assert.equal(onDrive.status, 2, "the run itself still stops on the missing file");
  assert.match(onDrive.stderr, /^pdd-kit: this folder is on a Windows drive, which WSL reaches through its 9P file server:\n  mutate's --work: \/mnt\/c\/.* \(C:\\ at \/mnt\/c\)\n[^]*Choose a --work in the Linux filesystem, such as ~\/mutate-work\.\nmissing\.ts can't be read/);
  assert.equal(existsSync(join(drive, `pdd-kit-740-work-${process.pid}`)), false, "the warning makes nothing on the drive");
  const inLinux = mutate(temporary("windows-drive-work-"));
  assert.equal(inLinux.status, 2);
  assert.doesNotMatch(inLinux.stderr, /Windows drive/);
});
