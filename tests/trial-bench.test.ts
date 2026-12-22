import assert from "node:assert/strict";
import { existsSync, mkdirSync, readdirSync, readFileSync, rmSync, symlinkSync, writeFileSync } from "node:fs";
import { join } from "node:path";
import { pathToFileURL } from "node:url";
import { test } from "node:test";

import { programAt, spawnProgram, spawnProgramSync, thisNode } from "../packages/core/src/program-launch.ts";
import { eventually, untilExit } from "../packages/core/test/support/eventually.ts";
import { temporary } from "../packages/core/test/support/hermetic.ts";
import { needsNativeAddon } from "../packages/core/test/support/native-addon.ts";
import { benchTable, median, mountFrom, readGroups, temporaryFolder, type BenchResult } from "./support/trial-bench.ts";

// Lines of /proc/self/mountinfo as WSL 2 writes them: the Linux disk, with an optional field before the separator, a
// tmpfs, a Windows drive (9P serving drvfs), and one whose mount point has a space.
const mountinfo = [
  "64 1 8:48 / / rw,relatime shared:1 master:2 - ext4 /dev/sdd rw,discard,errors=remount-ro,data=ordered",
  "70 64 0:31 / /tmp rw,nosuid,nodev - tmpfs tmpfs rw,size=29000000k",
  "95 64 0:58 / /mnt/c rw,noatime - 9p C:\\134 rw,dirsync,aname=drvfs;path=C:\\;uid=1000;gid=1000;symlinkroot=/mnt/,mmap,access=client,msize=65536,trans=fd,rfd=5,wfd=5",
  "96 64 0:59 / /mnt/my\\040drive rw,noatime - 9p D:\\134 rw,aname=drvfs;path=D:\\",
  "",
].join("\n");

test("a mount is read from the mountinfo line with its ID: type, source with escapes unescaped, mount point, and a 9P mount's aname", () => {
  assert.deepEqual(mountFrom(mountinfo, 64), { type: "ext4", source: "/dev/sdd", mountPoint: "/" }, "optional fields before the separator");
  assert.deepEqual(mountFrom(mountinfo, 70), { type: "tmpfs", source: "tmpfs", mountPoint: "/tmp" });
  assert.deepEqual(mountFrom(mountinfo, 95), { type: "9p", source: "C:\\", mountPoint: "/mnt/c", aname: "drvfs" });
  assert.deepEqual(mountFrom(mountinfo, 96), { type: "9p", source: "D:\\", mountPoint: "/mnt/my drive", aname: "drvfs" });
  assert.equal(mountFrom(mountinfo, 9), undefined, "no line has the ID");
  assert.equal(mountFrom(mountinfo, 6), undefined, "an ID is a whole field, not a prefix of one");
});

test("a path is on the mount the kernel names, even when a later mount above hides one at the path that mountinfo still lists", { skip: process.platform !== "linux" ? "mount IDs are Linux's" : false }, t => {
  const folder = temporary("pdd-kit-bench-mounts-");
  try {
    // Mount t at A/b, then u at A, which hides A/b: mountinfo still lists t at A/b, below the mount that hides it.
    mkdirSync(join(folder, "A", "b"), { recursive: true });
    const read = `import { mountOf } from ${JSON.stringify(pathToFileURL(join(import.meta.dirname, "support", "trial-bench.ts")).href)};
process.stdout.write(JSON.stringify(mountOf(process.argv[1])));`;
    const sh = "mount -t tmpfs hidden A/b && mkdir A2 && mount -t tmpfs above A2 && mkdir A2/b && mount --bind A2 A && exec \"$0\" --input-type=module -e \"$1\" \"$PWD/A/b\"";
    if (!existsSync("/usr/bin/unshare")) return t.skip("no /usr/bin/unshare");
    const ran = spawnProgramSync(programAt("/usr/bin/unshare"), ["-rm", "sh", "-c", sh, process.execPath, read], { cwd: folder, encoding: "utf8" });
    if (ran.status !== 0 && /unshare|Operation not permitted|Permission denied/.test(ran.stderr ?? "")) return t.skip(`no unprivileged mount namespace here: ${ran.stderr.trim()}`);
    assert.equal(ran.status, 0, ran.stderr);
    const mount = JSON.parse(ran.stdout) as { type: string; source: string };
    assert.deepEqual({ type: mount.type, source: mount.source }, { type: "tmpfs", source: "above" });
  } finally {
    rmSync(folder, { recursive: true, force: true });
  }
});

test("--only names groups in the benchmark's order, and refuses a group it doesn't know or no group", () => {
  assert.deepEqual(readGroups("trust,hooks"), ["hooks", "trust"]);
  assert.deepEqual(readGroups("mutation, plan"), ["plan", "mutation"]);
  assert.deepEqual(readGroups("hooks,mutants"), { problem: "--only has no group mutants: name some of hooks, progress, plan, report, trust, mutation" });
  assert.deepEqual(readGroups(","), { problem: "--only needs a group: name some of hooks, progress, plan, report, trust, mutation" });
});

test("the median is the middle run, or the mean of the middle two", () => {
  assert.equal(median([3, 1, 2]), 2);
  assert.equal(median([4, 1, 3, 2]), 2.5);
  assert.equal(median([0.75]), 0.75);
});

test("the table shows each command's median with its files, a failing command's exit codes, and each mutant's outcome", () => {
  const result: BenchResult = {
    date: "2026-12-22T00:00:00.000Z", project: "/home/me/trial", pddKit: { entry: "/pdd-kit/bin/pdd-kit.mjs", version: "b740b7c" },
    runs: 5, verificationRuns: 3, groups: ["hooks", "trust", "mutation"],
    machine: {
      platform: "linux", arch: "x64", kernel: "6.18.64.2-microsoft-standard-WSL2", wsl: 2, cores: 16, cpu: "AMD EPYC 7763 64-Core Processor", memoryGB: 59, freeMemoryGB: 50.1, node: "v24.24.0",
      filesystems: { project: { type: "ext4", source: "/dev/sdd", mountPoint: "/" }, tools: { type: "ext4", source: "/dev/sdd", mountPoint: "/" }, temporary: undefined },
      paths: { project: "/home/me/trial.bench/project", tools: undefined, temporary: "/tmp" },
    },
    loadAverage: [{ group: "hooks", before: [0.5, 0.25, 0.125], after: [1, 0.5, 0.25] }],
    totalSeconds: 540,
    commands: [
      { name: "progress hook gemini, setup recorded", group: "hooks", command: "pdd-kit tool progress hook gemini", seconds: [0.9, 0.8, 0.85], exitCodes: [0, 0, 0], median: 0.85, min: 0.8, max: 0.9, files: { files: 961, typescript: 282 } },
      { name: "lemmascript trust, command line with receipts", group: "trust", command: "pdd-kit tool lemmascript trust", seconds: [46, 47, 48], exitCodes: [0, 1, 1], median: 47, min: 46, max: 48 },
    ],
    mutation: [{ kind: "code", snapshot: "finished code", seconds: 137.25, exitCode: 0, seed: "pdd-kit", jobs: 4, generated: 2, killed: 1, timedOut: 0, unviable: 0, survived: 1, mutants: [{ id: "src/refunds.ts:m1", outcome: "killed" }, { id: "src/refunds.ts:m2", outcome: "survived" }] }],
  };
  assert.equal(benchTable(result), `| Machine | |
| --- | --- |
| System | WSL 2, kernel 6.18.64.2-microsoft-standard-WSL2, x64 |
| CPU and memory | 16 cores (AMD EPYC 7763 64-Core Processor), 59 GB, 50.1 GB free at the start |
| Project's filesystem | ext4, /dev/sdd on / |
| Tools' filesystem | ext4, /dev/sdd on / |
| Temporary folder's filesystem | unknown |
| Node.js, PDD Kit | v24.24.0, b740b7c |
| Runs | 5 of each hook, progress and plan command, after one unmeasured; 3 of each report and trust; mutation once. 9 min in all |

| Group | Load average before (1, 5, 15 min) | After |
| --- | --- | --- |
| hooks | 0.50 0.25 0.13 | 1.00 0.50 0.25 |

| Command | Median | Min | Max | Files loaded (.ts) |
| --- | ---: | ---: | ---: | ---: |
| progress hook gemini, setup recorded | 0.85 s | 0.80 s | 0.90 s | 961 (282) |
| lemmascript trust, command line with receipts (exit 0, 1) | 47.0 s | 46.0 s | 48.0 s |  |

| Mutation, run once | Wall | Mutants | Killed | Survived | Unviable | Workers |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| code on finished code, seed pdd-kit | 137.3 s | 2 | 1 | 1 | 0 | 4 |

| Mutant | Outcome |
| --- | --- |
| code src/refunds.ts:m1 | killed |
| code src/refunds.ts:m2 | survived |
`);
});

test("the load counter counts the TypeScript files PDD Kit's loader reads itself, and leaves the command's output alone", () => {
  const folder = temporary("pdd-kit-load-count-");
  try {
    const out = join(folder, "count.json");
    const entry = join(import.meta.dirname, "..", "packages", "core", "bin", "pdd-kit.mjs");
    const plain = spawnProgramSync(thisNode, [entry, "--version"], { encoding: "utf8" });
    const counted = spawnProgramSync(thisNode, ["--import", pathToFileURL(join(import.meta.dirname, "support", "load-count.mjs")).href, entry, "--version"], { env: { ...process.env, PDD_KIT_LOAD_COUNT: out }, encoding: "utf8" });
    assert.deepEqual({ status: counted.status, stdout: counted.stdout, stderr: counted.stderr }, { status: 0, stdout: plain.stdout, stderr: plain.stderr });
    const count = JSON.parse(readFileSync(out, "utf8")) as { files: number; typescript: number; urls: string[] };
    assert.ok(count.urls.some(url => url.endsWith("/packages/core/src/cli.ts")), "cli.ts, which the loader reads itself, is counted");
    assert.ok(count.urls.some(url => url.endsWith("/packages/core/bin/pdd-kit.mjs")), "the entry is counted");
    assert.equal(count.files, count.urls.length);
    assert.equal(count.typescript, count.urls.filter(url => url.endsWith(".ts")).length);
  } finally {
    rmSync(folder, { recursive: true, force: true });
  }
});

test("the temporary folder is the one Node's tmpdir() gives the commands: TMPDIR, TMP, TEMP, then /tmp, or TEMP and TMP on Windows", () => {
  assert.equal(temporaryFolder({ TMPDIR: "/scratch/", TMP: "/mnt/c/tmp" }, "linux"), "/scratch");
  assert.equal(temporaryFolder({ TMPDIR: "", TMP: "/mnt/c/Users/me/AppData/Local/Temp" }, "linux"), "/mnt/c/Users/me/AppData/Local/Temp");
  assert.equal(temporaryFolder({ TEMP: "/var/tmp" }, "darwin"), "/var/tmp");
  assert.equal(temporaryFolder({}, "linux"), "/tmp");
  assert.equal(temporaryFolder({ TEMP: "D:\\Temp\\", TMP: "E:\\tmp" }, "win32"), "D:\\Temp");
  assert.equal(temporaryFolder({ TMP: "E:\\" }, "win32"), "E:\\");
});

/** A folder that passes for a finished trial project, enough for the progress group. */
function fakeTrial(project: string): string {
  const record = join(project, ".pdd-kit", "state", "progress.json");
  mkdirSync(join(project, ".pdd-kit", "state"), { recursive: true });
  mkdirSync(join(project, "src"));
  writeFileSync(join(project, "src", "refunds.proof.lean"), "");
  const recorded = `${JSON.stringify({ version: 1, setup: [], plans: [{ slug: "refunds/refund_amount", step: "ship.build", backends: ["lemmascript"], tries: { review: 0, attack: 0 }, history: [{ step: "ship.build", at: "2026-12-22T00:00:00.000Z" }] }] })}\n`;
  writeFileSync(record, recorded);
  return recorded;
}

test("a benchmark stopped by SIGTERM stops its command, waits for it to end, then removes its copy and exits", { skip: process.platform === "win32" ? "Windows has no SIGTERM to send" : false }, async t => {
  const folder = temporary("pdd-kit-bench-stopped-");
  try {
    const project = join(folder, "trial");
    mkdirSync(project);
    fakeTrial(project);
    // A pdd-kit that runs until a signal stops it, then takes a moment to clean up in its folder, as pdd-kit waits
    // for its tools, and says whether the copy was still there when it ended.
    const started = join(folder, "started");
    const ended = join(folder, "ended");
    const entry = join(folder, "fake-pdd-kit.mjs");
    writeFileSync(entry, `import { existsSync, writeFileSync } from "node:fs";
writeFileSync(${JSON.stringify(started)}, process.cwd());
setInterval(() => undefined, 1000);
process.on("SIGTERM", () => setTimeout(() => {
  writeFileSync(${JSON.stringify(ended)}, existsSync(process.cwd()) ? "the copy was there" : "the copy was gone");
  process.exit(0);
}, 200));
`);
    const child = spawnProgram(thisNode, [join(import.meta.dirname, "support", "pdd-status-trial.ts"), project, "--bench", "--only", "progress", "--pdd-kit", entry], { env: process.env });
    await eventually(() => existsSync(started), { signal: t.signal });
    assert.equal(readdirSync(folder).filter(name => name.startsWith("trial.bench-")).length, 1, "the copy is there while it runs");
    child.kill("SIGTERM");
    assert.deepEqual(await untilExit(child, { signal: t.signal }), { code: 143, signal: null });
    assert.equal(readFileSync(ended, "utf8"), "the copy was there");
    assert.deepEqual(readdirSync(folder).filter(name => name.startsWith("trial.bench-")), []);
  } finally {
    rmSync(folder, { recursive: true, force: true });
  }
});

test("a benchmark stopped during the API's trust account waits for every process the account started, then removes its copy", { skip: process.platform === "win32" ? "Windows has no SIGTERM to send" : false }, async t => {
  const folder = temporary("pdd-kit-bench-api-stopped-");
  let tool: number | undefined;
  try {
    const project = join(folder, "trial");
    mkdirSync(project);
    fakeTrial(project);
    // A stand-in checkout: its pdd-kit ends at once, and its trust gate starts a tool that runs until a signal stops
    // it, then takes a moment to end and says whether the copy was still there. The API helper itself has no handler.
    const core = join(folder, "checkout", "packages", "core");
    const started = join(folder, "started");
    const ended = join(folder, "ended");
    const write = (path: string, text: string) => {
      mkdirSync(join(path, ".."), { recursive: true });
      writeFileSync(path, text);
    };
    write(join(core, "bin", "pdd-kit.mjs"), "process.exit(0);\n");
    write(join(core, "bin", "load-typescript.mjs"), "export {};\n");
    write(join(core, "src", "program-launch.ts"), "export const searchPathOnly = () => undefined;\n");
    write(join(core, "src", "backends", "lean-kit", "audit.ts"), "export const leanAuditProgram = \"\";\n");
    write(join(folder, "tool.mjs"), `import { existsSync, writeFileSync } from "node:fs";
writeFileSync(${JSON.stringify(started)}, String(process.pid));
setInterval(() => undefined, 1000);
process.on("SIGTERM", () => setTimeout(() => {
  writeFileSync(${JSON.stringify(ended)}, existsSync(process.cwd()) ? "the copy was there" : "the copy was gone");
  process.exit(0);
}, 200));
`);
    write(join(core, "src", "backends", "trust-kit", "main.ts"), `import { spawn } from "node:child_process";
export async function trustGate(): Promise<{ text: string; exitCode: number }> {
  spawn(process.execPath, [${JSON.stringify(join(folder, "tool.mjs"))}], { stdio: "ignore" });
  return new Promise(() => undefined);
}
`);
    const child = spawnProgram(thisNode, [join(import.meta.dirname, "support", "pdd-status-trial.ts"), project, "--bench", "--only", "trust", "--pdd-kit", join(core, "bin", "pdd-kit.mjs")], { env: process.env });
    await eventually(() => existsSync(started), { signal: t.signal });
    tool = Number(readFileSync(started, "utf8"));
    child.kill("SIGTERM");
    assert.deepEqual(await untilExit(child, { signal: t.signal }), { code: 143, signal: null });
    assert.equal(existsSync(ended) ? readFileSync(ended, "utf8") : "the tool was still running", "the copy was there");
    assert.deepEqual(readdirSync(folder).filter(name => name.startsWith("trial.bench-")), []);
  } finally {
    try {
      if (tool !== undefined) process.kill(tool, "SIGKILL");
    } catch {
      // It ended.
    }
    rmSync(folder, { recursive: true, force: true });
  }
});

test("a benchmark of a linked project changes neither the project nor a folder that was already beside it", { skip: needsNativeAddon }, () => {
  const folder = temporary("pdd-kit-bench-folders-");
  try {
    const project = join(folder, "trial");
    const link = join(folder, "linked");
    const record = join(project, ".pdd-kit", "state", "progress.json");
    mkdirSync(join(project, ".pdd-kit", "state"), { recursive: true });
    mkdirSync(join(project, "src"));
    writeFileSync(join(project, "src", "refunds.proof.lean"), "");
    const recorded = `${JSON.stringify({ version: 1, setup: [], plans: [{ slug: "refunds/refund_amount", step: "ship.build", backends: ["lemmascript"], tries: { review: 0, attack: 0 }, history: [{ step: "ship.build", at: "2026-12-22T00:00:00.000Z" }] }] })}\n`;
    writeFileSync(record, recorded);
    symlinkSync(project, link, "junction");
    for (const beside of [`${project}.bench`, `${link}.bench`]) {
      mkdirSync(beside);
      writeFileSync(join(beside, "keep"), "mine");
    }
    const before = readdirSync(folder).sort();
    const ran = spawnProgramSync(thisNode, [join(import.meta.dirname, "support", "pdd-status-trial.ts"), link, "--bench", "--only", "progress", "--runs", "1"], { env: process.env, encoding: "utf8", timeout: 120_000 });
    assert.equal(ran.status, 0, `${ran.stdout}${ran.stderr}`);
    assert.match(ran.stdout, /\| progress record ship\.ci \(no evidence\) \|/);
    assert.equal(readFileSync(record, "utf8"), recorded);
    for (const beside of [`${project}.bench`, `${link}.bench`]) assert.ok(existsSync(join(beside, "keep")), `${beside} is left alone`);
    assert.deepEqual(readdirSync(folder).sort(), before, "the benchmark's own copy is gone");
  } finally {
    rmSync(folder, { recursive: true, force: true });
  }
});
