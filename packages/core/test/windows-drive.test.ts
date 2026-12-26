import { temporary } from "./support/hermetic.ts";
import "./support/setup.ts";
import assert from "node:assert/strict";
import { execFileSync, spawnSync } from "node:child_process";
import { existsSync, mkdirSync, realpathSync, rmSync, symlinkSync, writeFileSync } from "node:fs";
import { mkdir, readFile, rm, symlink, writeFile } from "node:fs/promises";
import { join } from "node:path";
import { pathToFileURL } from "node:url";
import { after, test } from "node:test";

import { registry } from "../src/backends/registry.ts";
import { runTool } from "../src/backends/tool-cli.ts";
import type { ProofBackend } from "../src/backends/types.ts";
import { spawnProgramSync, thisNode } from "../src/program-launch.ts";
import { evidenceRefusal } from "../src/progress/evidence.ts";
import type { ProgressRecord } from "../src/progress/progress-record.ts";
import { issueReceipt, readReceipt } from "../src/progress/receipts.ts";
import { needsNativeAddon } from "./support/native-addon.ts";
import { windowsDriveFolder } from "./support/windows-drive.ts";
import { checkPlaces, existingRealPath, explainsReceipts, mountIdOf, mountLines, onWindowsDrives, readMountinfo, receiptDriveHint, receiptsRefusedBecause, temporaryFolder, unescapeField, windowsDriveWarning } from "../src/windows-drive.ts";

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
  assert.deepEqual(lines.map(line => [line.id, line.mountPoint]), [[64, "/"], [70, "/tmp"], [138, "/usr/lib/wsl/drivers"], [83, "/mnt/c"], [84, "/mnt/d"], [96, "/mnt/my drive"]]);
  assert.deepEqual(lines[0], { id: 64, mountPoint: "/", fsType: "ext4", superOptions: "rw,discard,errors=remount-ro,data=ordered", source: "/dev/sdd" });
  assert.equal(lines[3]!.source, "C:\\");
  assert.deepEqual(mountLines("not a mountinfo line\n\n"), []);
});

test("a folder that doesn't exist yet is on the mount of the nearest folder above it that does", () => {
  const root = temporary("windows-drive-");
  assert.equal(existingRealPath(join(root, "not", "made", "yet")), existingRealPath(root));
});

test("a path is read as the kernel reads it: a link is followed before the .. after it", linuxOnly, async () => {
  const root = temporary("windows-drive-");
  await mkdir(join(root, "far", "inner"), { recursive: true });
  await mkdir(join(root, "far", "tmp"));
  await mkdir(join(root, "tmp"));
  await symlink(join(root, "far", "inner"), join(root, "link"));
  assert.equal(existingRealPath(`${root}/link/../tmp`), existingRealPath(join(root, "far", "tmp")));
  assert.equal(existingRealPath(`${root}/link/../tmp/not-made-yet`), existingRealPath(join(root, "far", "tmp")));
});

test("the temporary folder is the one the environment given names, as Node reads it: TMPDIR, TMP, TEMP, else /tmp", () => {
  assert.equal(temporaryFolder({ TMPDIR: "/mnt/c/Temp/", TMP: "/a", TEMP: "/b" }), "/mnt/c/Temp");
  assert.equal(temporaryFolder({ TMP: "/a", TEMP: "/b" }), "/a");
  assert.equal(temporaryFolder({ TEMP: "/b" }), "/b");
  assert.equal(temporaryFolder({}), "/tmp");
  assert.equal(temporaryFolder({ TMPDIR: "/" }), "/");
  assert.deepEqual(checkPlaces(undefined, ["."], { TMPDIR: "/mnt/c/Temp", PDD_KIT_TOOLS_HOME: "/opt/tools" }).map(place => place.path), ["/opt/tools", "/mnt/c/Temp"]);
});

test("a place is on the mount whose line has the ID the kernel gives it, with or without metadata, and on none when that can't be read", linuxOnly, () => {
  const project = (path: string) => ({ what: "project" as const, path });
  const root = temporary("windows-drive-");
  const on = (id: number | undefined) => onWindowsDrives([project(root)], mountinfo, () => id);
  assert.deepEqual(on(64), [], "the Linux disk");
  assert.deepEqual(on(70), [], "a tmpfs");
  assert.deepEqual(on(138), [], "WSL's 9P drivers");
  const [found] = on(83);
  assert.deepEqual(found && { real: found.real, source: found.source, mountPoint: found.mountPoint, metadata: found.metadata }, { real: existingRealPath(root), source: "C:\\", mountPoint: "/mnt/c", metadata: false });
  assert.equal(on(84)[0]?.metadata, true);
  assert.equal(on(96)[0]?.mountPoint, "/mnt/my drive");
  assert.deepEqual(on(undefined), [], "a mount ID that can't be read is no answer");
  assert.deepEqual(on(999), [], "nor is one with no line");
  assert.deepEqual(onWindowsDrives([project(root)], "", () => 83), [], "nor is empty mountinfo");
  assert.equal(readMountinfo("win32"), undefined, "off Linux there is none to read");
});

test("of a mount over a folder that holds another mount, the kernel's ID names the one a path is on, not the longest mount point", linuxOnly, () => {
  // A tmpfs mounted at /a/b, then a drive's folder bound over /a, which hides it: mountinfo still lists /a/b.
  const hidden = `${mountinfo}686 64 0:98 / /a/b rw,relatime - tmpfs t rw\n687 64 0:58 /Users/me /a rw,noatime - 9p C:\\134 rw,aname=drvfs;path=C:\\\n`;
  const [found] = onWindowsDrives([{ what: "project", path: temporary("windows-drive-") }], hidden, () => 687);
  assert.equal(found?.mountPoint, "/a");
});

test("a folder linked onto a Windows drive is found where its link leads", linuxOnly, async () => {
  const root = temporary("windows-drive-");
  const target = join(root, "on-the-drive");
  await mkdir(target);
  await symlink(target, join(root, "project"));
  const seen: string[] = [];
  const found = onWindowsDrives([{ what: "project", path: join(root, "project") }], mountinfo, path => (seen.push(path), 83));
  assert.deepEqual(seen, [existingRealPath(target)], "the mount ID is read where the link leads");
  assert.equal(found[0]?.real, existingRealPath(target));
});

test("the kernel's mount ID of a real folder is the ID of its line in mountinfo", { skip: readMountinfo() === undefined }, () => {
  const live = readMountinfo()!;
  const root = temporary("windows-drive-");
  const id = mountIdOf(root);
  assert.ok(id !== undefined && mountLines(live).some(line => line.id === id), `${id}`);
  assert.equal(mountIdOf(join(root, "not-there")), undefined);
  writeFileSync(join(root, "file"), "");
  assert.equal(mountIdOf(join(root, "file")), id, "a file is on the mount of the folder that holds it");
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
  const root = temporary("windows-drive-");
  assert.equal(receiptDriveHint(root, {}, mountinfo, () => 64), undefined);
  assert.match(receiptDriveHint(root, { WSL_DISTRO_NAME: "Ubuntu" }, mountinfo, () => 83)!, /^The project is on a Windows drive \(C:\\ at \/mnt\/c\), mounted without metadata, where every folder shows every permission bit, so the folder a receipt is staged in can't be made private to you\. Clone the project into the Linux filesystem/);
  assert.match(receiptDriveHint(root, {}, mountinfo, () => 84)!, /^The project is on a Windows drive \(D:\\ at \/mnt\/d\), where folders may not keep the Linux permissions/);
});

test("ready's warning explains a receipt it can't write only for a project on a drive mounted without metadata", () => {
  const place = { real: "/mnt/c/me/trial", source: "C:\\", mountPoint: "/mnt/c", path: "/mnt/c/me/trial" };
  assert.equal(explainsReceipts([{ ...place, what: "project", metadata: false }]), true);
  assert.equal(explainsReceipts([{ ...place, what: "project", metadata: true }]), false, "with metadata, the warning names only the slowdown");
  assert.equal(explainsReceipts([{ ...place, what: "tools", metadata: false }, { ...place, what: "temp", metadata: false }]), false, "a receipt is written in the project");
  assert.match(windowsDriveWarning([{ ...place, what: "project", metadata: false }])!, /can't write the progress record's receipts/);
  assert.doesNotMatch(windowsDriveWarning([{ ...place, what: "project", metadata: true }])!, /receipts/);
});

// On WSL, a new folder on a real Windows drive (support/windows-drive.ts), removed after the tests, and the drive it is on.
const driveFolder = windowsDriveFolder();
after(() => driveFolder === undefined ? undefined : rm(driveFolder, { recursive: true, force: true }));
const onDriveOnly = { skip: driveFolder === undefined ? "no Windows drive under WSL takes a new folder here" : false };
const driveOf = (live: string) => mountLines(live).find(line => line.id === mountIdOf(driveFolder!))!;

test("on a real Windows drive, a folder is on the drive and a Linux folder isn't", onDriveOnly, async () => {
  const live = await readFile("/proc/self/mountinfo", "utf8");
  const [found] = onWindowsDrives([{ what: "project", path: join(driveFolder!, "not-made-yet") }], live);
  assert.equal(found?.mountPoint, driveOf(live).mountPoint);
  assert.match(found?.source ?? "", /^[A-Za-z]:\\$/);
  assert.deepEqual(onWindowsDrives([{ what: "project", path: temporary("windows-drive-") }], live), []);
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

/** A project whose plan `fees` proves lib.rs with Verus and is at its last review, and why its `proved` is refused, on the mount `id`. */
async function provenPlan(root: string): Promise<(id: number) => Promise<string | undefined>> {
  await keptProject(root);
  await mkdir(join(root, "plans"));
  await writeFile(join(root, "lib.rs"), "fn f() {}\n");
  await writeFile(join(root, "plans", "fees.md"), "# Fees\n\n# Entrypoints\n\n## 1. `f`\n\n<details>\n<summary>A fee is charged once</summary>\n\n**Formal spec**\n\n[`lib.rs`](../lib.rs)\n\n```rust\nfn f() {}\n```\n\n</details>\n");
  const at = "2026-12-22T10:00:00.000Z";
  const record: ProgressRecord = { version: 1, setup: [], active: { kind: "plan", slug: "fees" }, plans: [{ slug: "fees", step: "prove.attack", tries: { review: 0, attack: 1 }, backends: ["verus"], history: [{ step: "prove.attack", at, try: 1 }] }] };
  return id => evidenceRefusal(root, record, { target: { kind: "plan", slug: "fees" }, step: "proved" }, undefined, async project => receiptsRefusedBecause(project, { WSL_DISTRO_NAME: "Ubuntu" }, mountinfo, () => id));
}

test("proved's evidence names the receipt that can't be written on a Windows drive, never changed files, and elsewhere says what it always has", { skip: linuxOnly.skip || needsNativeAddon }, async () => {
  const [ext4, withoutMetadata, withMetadata] = [64, 83, 84];
  const root = temporary("windows-drive-proved-");
  const refusal = await provenPlan(root);
  const everywhereElse = async (expected: RegExp) => {
    for (const id of [ext4, withMetadata]) assert.match(await refusal(id) ?? "", expected);
  };
  const named = /^there is no receipt of a passing run of pdd-kit tool verus trust on the files as they are now, and none can be written here\. The project is on a Windows drive \(C:\\ at \/mnt\/c\), mounted without metadata, .*\. Clone the project into the Linux filesystem, such as ~\/.*\\\\wsl\$\\Ubuntu\\.*\. Then run it again there, and finish independent review before recording proved$/;
  assert.match(await refusal(withoutMetadata) ?? "", named, "no run is recorded");
  await everywhereElse(/^no run of pdd-kit tool verus trust is recorded for this project/);
  const crate = [{ path: "", folder: true }];
  await issueReceipt(root, "verus", "trust", 1, crate);
  assert.match(await refusal(withoutMetadata) ?? "", named, "a failed run from before can't be replaced");
  await everywhereElse(/^the last run of pdd-kit tool verus trust failed \(exit 1\)/);
  assert.ok(await issueReceipt(root, "verus", "trust", 0, crate, undefined, undefined, { read: [], absent: [] }));
  for (const id of [ext4, withoutMetadata, withMetadata]) assert.equal(await refusal(id), undefined, "a receipt that holds counts wherever the project is");
  await writeFile(join(root, "lib.rs"), "fn g() {}\n");
  assert.match(await refusal(withoutMetadata) ?? "", named, "the files changed");
  await everywhereElse(/^the project's files changed since pdd-kit tool verus trust last passed/);
});

test("on a real Windows drive, proved is refused for the receipt that can't be written, not for changed files", { skip: needsNativeAddon || onDriveOnly.skip }, async t => {
  const drive = driveOf(await readFile("/proc/self/mountinfo", "utf8"));
  if (drive.superOptions.split(/[,;]/).includes("metadata")) return t.skip("the drive keeps Linux permissions");
  const project = join(driveFolder!, "proved");
  await provenPlan(project);
  const at = "2026-12-22T10:00:00.000Z";
  await writeFile(join(project, ".pdd-kit", "state", "progress.json"), JSON.stringify({ version: 1, setup: [], active: { kind: "plan", slug: "fees" }, plans: [{ slug: "fees", step: "prove.attack", tries: { review: 0, attack: 1 }, backends: ["verus"], history: [{ step: "prove.attack", at, try: 1 }] }] }));
  const err: string[] = [];
  assert.equal(await runTool("progress", "record", ["fees", "proved", "--project", project], { out: () => {}, err: text => void err.push(text) }), 1);
  assert.match(err.join(""), /none can be written here\. The project is on a Windows drive/);
});

test("on a real Windows drive, ready warns once, names the drive as the receipt's likely cause, and a Linux copy keeps its receipt", { skip: needsNativeAddon || onDriveOnly.skip }, async () => {
  const live = await readFile("/proc/self/mountinfo", "utf8");
  const drive = driveOf(live);
  const project = join(driveFolder!, "ready");
  await keptProject(project);
  const onDrive = await ready(project);
  assert.equal(onDrive.code, 0, onDrive.err);
  assert.equal(onDrive.err.match(/is on a Windows drive/g)?.length, 1, onDrive.err);
  assert.ok(onDrive.err.includes(`  the project: ${existingRealPath(project)} (${drive.source} at ${drive.mountPoint})\n`), onDrive.err);
  if (!drive.superOptions.split(/[,;]/).includes("metadata")) {
    assert.ok(onDrive.err.includes(`${drive.mountPoint} is mounted without metadata`), onDrive.err);
    assert.match(onDrive.err, /the folder made to stage it changed, so nothing was written to it/);
    assert.match(onDrive.err, /no receipt of this run was written/);
    assert.equal(await readReceipt(project, "lemmascript", "ready"), undefined);
  }
  assert.match(onDrive.err, /Clone the project into the Linux filesystem/);
  const linux = temporary("windows-drive-linux-");
  await keptProject(linux);
  const inLinux = await ready(linux);
  assert.equal(inLinux.err, "");
  assert.equal((await readReceipt(linux, "lemmascript", "ready"))?.runs[0]?.exitCode, 0);
});

test("on a real Windows drive, ready warns about a Lake package's .lake linked there from a project in the Linux filesystem, and still keeps its receipt", { skip: needsNativeAddon || onDriveOnly.skip }, async () => {
  const project = temporary("windows-drive-lake-");
  await keptProject(project);
  await mkdir(join(project, "packages", "core"), { recursive: true });
  await writeFile(join(project, "packages", "core", "lakefile.lean"), "import Lake\n");
  execFileSync("git", ["-C", project, "add", "packages/core/lakefile.lean"]);
  const lake = join(driveFolder!, "lake");
  await mkdir(lake);
  await symlink(lake, join(project, "packages", "core", ".lake"));
  const warned = await ready(project);
  assert.equal(warned.code, 0, warned.err);
  assert.ok(warned.err.includes(`  a Lake package's .lake: ${existingRealPath(lake)} (`), warned.err);
  assert.doesNotMatch(warned.err, /the project:/);
  assert.match(warned.err, /Keep each \.lake in the Linux filesystem with its package/);
  assert.equal((await readReceipt(project, "lemmascript", "ready"))?.runs[0]?.exitCode, 0);
});

test("on a real Windows drive, mutate warns about a --work there when it starts, and not about one in the Linux filesystem", onDriveOnly, async () => {
  const root = temporary("windows-drive-mutate-");
  const mutate = (work: string) => spawnSync(process.execPath, [join(import.meta.dirname, "..", "bin", "pdd-kit.mjs"), "tool", "lemmascript", "mutate", "--kind", "spec", "--work", work, "--out", join(root, "report.json"), "missing.ts"], { cwd: root, encoding: "utf8" });
  const work = join(driveFolder!, "work");
  const onDrive = mutate(work);
  assert.equal(onDrive.status, 2, "the run itself still stops on the missing file");
  assert.match(onDrive.stderr, /^pdd-kit: this folder is on a Windows drive, which WSL reaches through its 9P file server:\n  mutate's --work: .* \([A-Za-z]:\\ at \/.*\)\n[^]*Choose a --work in the Linux filesystem, such as ~\/mutate-work\.\nmissing\.ts can't be read/);
  assert.equal(existsSync(work), false, "the warning makes nothing on the drive");
  const inLinux = mutate(temporary("windows-drive-work-"));
  assert.equal(inLinux.status, 2);
  assert.doesNotMatch(inLinux.stderr, /Windows drive/);
});

/** Whether this machine lets an unprivileged process mount in a user and mount namespace of its own. */
const namespaces = onDriveOnly.skip || spawnSync("unshare", ["-rm", "true"]).status === 0 ? false : "unshare -rm can't make a mount namespace here";

test("on a real Windows drive bound over a folder that holds another mount, the path below is found on the drive, as the kernel says", { skip: onDriveOnly.skip || namespaces }, async () => {
  // In a namespace of its own: a tmpfs at a/b, then the drive's folder bound over a, which hides a/b. mountinfo still
  // lists a/b, the longest mount point above a/b/project, but the path is on the drive.
  const root = temporary("windows-drive-overmount-");
  await mkdir(join(root, "a", "b"), { recursive: true });
  const over = existingRealPath(join(root, "a"))!;
  await mkdir(join(driveFolder!, "b"), { recursive: true });
  const script = 'import(process.argv[1]).then(m => process.stdout.write(JSON.stringify({ found: m.onWindowsDrives([{ what: "project", path: process.argv[2] }]).map(p => p.mountPoint), listed: m.mountLines(m.readMountinfo()).filter(l => l.mountPoint.startsWith(process.argv[3])).map(l => l.mountPoint) })))';
  const ran = spawnSync("unshare", ["-rm", "sh", "-c", 'mount -t tmpfs hidden "$1/b" && mount --bind "$2" "$1" && exec "$3" -e "$4" "$5" "$1/b/project" "$1"', "sh", over, driveFolder!, process.execPath, script, pathToFileURL(join(import.meta.dirname, "..", "src", "windows-drive.ts")).href], { encoding: "utf8" });
  assert.equal(ran.status, 0, ran.stderr);
  const { found, listed } = JSON.parse(ran.stdout) as { found: string[]; listed: string[] };
  assert.deepEqual(listed, [join(over, "b"), over], "mountinfo lists the hidden tmpfs and the drive bound over it");
  assert.deepEqual(found, [over]);
});

test("a folder that doesn't exist yet, below a link through another link and .., is found where the kernel puts it, without waiting", { skip: process.platform === "win32" ? "Windows resolves .. before it follows a link" : false }, () => {
  const folder = temporary("pdd-kit-drive-links-");
  try {
    mkdirSync(join(folder, "real", "inner"), { recursive: true });
    mkdirSync(join(folder, "real", "entry"));
    symlinkSync("real/inner", join(folder, "pivot"));
    symlinkSync("pivot/../entry", join(folder, "entry"));
    // In a process of its own, which a time limit stops: a lookup that never ends would hold this one.
    const read = `const { existingRealPath } = await import(${JSON.stringify(pathToFileURL(join(import.meta.dirname, "..", "src", "windows-drive.ts")).href)});
process.stdout.write(existingRealPath(process.argv[1]));`;
    const ran = spawnProgramSync(thisNode, ["--import", pathToFileURL(join(import.meta.dirname, "..", "bin", "load-typescript.mjs")).href, "--input-type=module", "-e", read, join(folder, "entry", "future")], { encoding: "utf8", timeout: 20_000 });
    assert.equal(ran.status, 0, ran.stderr || "it was stopped");
    assert.equal(ran.stdout, join(realpathSync(folder), "real", "entry"));
  } finally {
    rmSync(folder, { recursive: true, force: true });
  }
});
