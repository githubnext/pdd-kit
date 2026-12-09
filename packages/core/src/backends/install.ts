import { randomBytes, randomUUID } from "node:crypto";
import { execFile, spawnSync } from "node:child_process";
import { constants, existsSync, renameSync, rmSync, writeFileSync } from "node:fs";
import { access, lstat, mkdir, open, readdir, readFile, rename, rm, rmdir, utimes, writeFile } from "node:fs/promises";
import { homedir, hostname } from "node:os";
import { basename, delimiter, dirname, join, resolve } from "node:path";
import { setTimeout as sleep } from "node:timers/promises";
import { fileURLToPath } from "node:url";
import { promisify } from "node:util";

import { processFailure, runProcess, shellQuote } from "../workflows/lib/processes.ts";
import { isMarkFor, isPlainName, markLine } from "./tool-mark.ts";
import type { Command } from "./types.ts";

/**
 * A backend's tool couldn't be installed at the version pdd-kit pins, so nothing about the unit can be checked. Its
 * message names the tool, the version, what failed and how to fix it; resolution stops on it instead of guessing.
 */
export class ToolInstallStop extends Error {
  override readonly name = "ToolInstallStop";
  readonly tool: string;
  readonly version: string;
  constructor(tool: string, version: string, message: string) {
    super(message);
    this.tool = tool;
    this.version = version;
  }
}

/**
 * Where pdd-kit keeps the backends' tools it installs, one folder per tool and version, shared by every project and run
 * on the machine: PDD_KIT_TOOLS_HOME, else ~/.pdd-kit/tools.
 */
export const toolsHome = (env: NodeJS.ProcessEnv = process.env) => env.PDD_KIT_TOOLS_HOME?.trim() || join(homedir(), ".pdd-kit", "tools");

/**
 * The file a finished install of a tool leaves in the folder it made for the tool, naming the tool, its version, and an
 * id of this install, so the folder a later install makes in its place is told apart.
 */
const toolMark = ".pdd-kit-tool.json";

/** Whether `tool`'s name and version are ones tool-mark.ts proves the mark for: printable ASCII without `"` or `\`, as every pin's are. */
const plainTool = (tool: Pick<PinnedTool, "tool" | "version">) => isPlainName(tool.tool) && isPlainName(tool.version);

/**
 * The mark an install of `tool` leaves under `id`: one line, its keys in this order, and a newline. It is tool-mark.ts's
 * `markLine` for a plain name and version, the same bytes `JSON.stringify` writes for them, and `JSON.stringify`'s own
 * record for any other.
 */
const markText = (tool: Pick<PinnedTool, "tool" | "version">, id: string) =>
  plainTool(tool) ? markLine(tool.tool, tool.version, id) : `${JSON.stringify({ tool: tool.tool, version: tool.version, id })}\n`;

/**
 * Whether `file` is, byte for byte, the mark an install of `tool` leaves, under an id of lowercase hex and dashes. Only
 * that makes a folder PDD Kit's: never the same record laid out otherwise, with more in it, or inside other text. For a
 * plain name and version that is tool-mark.ts's `isMarkFor` on the bytes read as latin1, where each byte is one character
 * of the same code, so the text is the mark exactly when the bytes are its ASCII bytes. The Verus install script and
 * `pdd-kit uninstall --purge` read a mark the same way.
 */
async function isToolMark(file: string, tool: Pick<PinnedTool, "tool" | "version">): Promise<boolean> {
  const bytes = await lstat(file).then(stat => (stat.isFile() ? readFile(file) : undefined), () => undefined);
  if (bytes === undefined) return false;
  const text = bytes.toString("latin1");
  if (plainTool(tool)) return isMarkFor(text, tool.tool, tool.version);
  const id = /^\{"tool":"[^"]*","version":"[^"]*","id":"([0-9a-f-]+)"\}\n$/.exec(text)?.[1];
  return id !== undefined && bytes.equals(Buffer.from(markText(tool, id)));
}

/** A platform pdd-kit installs tools on, as Node names it: `process.platform` and `process.arch`, joined by a dash. */
export type Platform = "linux-x64" | "linux-arm64" | "darwin-arm64" | "darwin-x64" | "win32-x64" | "win32-arm64";

/** This machine's platform as a tool's archives name it (see Platform), whether or not any tool has one for it. */
export const platformOf = (platform: NodeJS.Platform = process.platform, arch: NodeJS.Architecture = process.arch) => `${platform}-${arch}`;

/**
 * A tool's archive for one platform: a zip, its file name under its table's `base`, its SHA-256, checked before anything
 * in it is unpacked, and the folder of the tool's folder that what it holds is unpacked into (`.` for the tool's folder).
 * A Linux build names the oldest glibc its programs run on (`glibc`, such as `2.38`): on an older Linux it installs
 * nothing.
 */
export interface Artifact {
  readonly file: string;
  readonly sha256: string;
  readonly into: string;
  readonly glibc?: string;
}

/**
 * Where a tool's archives are downloaded from, `base` (a URL that ends in `/`), and its archive for each platform pdd-kit
 * installs it on. The rows never name the host, so a mirror changes `base` alone. With `signIn: "github"`, `base` is a
 * GitHub release that only the person's GitHub sign-in can read, such as pdd-kit's own: its files are downloaded with
 * the signed-in gh, as pdd-kit's installer downloads pdd-kit, since a private release's download URL answers 404 even
 * to a signed-in request.
 */
export interface ArtifactTable {
  readonly base: string;
  readonly signIn?: "github";
  /** Each platform's archive, or its parts, every one of them installed into the tool's one folder. */
  readonly files: Readonly<Partial<Record<Platform, Artifact | readonly Artifact[]>>>;
}

/** One backend tool at the version pdd-kit pins, and how to put it in a folder. */
export type PinnedTool = {
  tool: string;
  version: string;
  /** Whether `dir` holds this tool at this version, ready to run. */
  installed(dir: string, signal: AbortSignal): Promise<boolean>;
  /** The commands that install it into `dir`, each run in `dir` unless it names a `cwd` (relative to `dir`). */
  install(dir: string): readonly Command[];
  /** Variables the install commands need, such as the folder a setup command installs into. */
  env?(dir: string): NodeJS.ProcessEnv;
  /** The hosts the install downloads from, named in the message when it fails. */
  hosts: readonly string[];
  timeoutMs?: number;
  /** What to do when the install can't run or fails, when it isn't pdd-setup's to install: the end of the stop message. */
  remedy?: string;
} & ({
  /** The installed folder can be moved: it is installed beside its place and moved in whole, so a failed or concurrent install never leaves a half-made one there. */
  relocatable: true;
  /**
   * The tool's archives, read when an install starts. The archive for this platform is unpacked before the `install`
   * commands run, and a platform it has none for installs nothing. Only a relocatable tool has archives: it is unpacked
   * in a folder of its own beside its place, so nothing it holds lands through a link already there.
   */
  artifacts?(): ArtifactTable;
} | {
  /** The installed folder can't be moved, so it is installed in place. */
  relocatable: false;
  artifacts?: undefined;
});

const defaultInstallTimeoutMs = 60 * 60_000;

/**
 * What a stop for `tool`'s failed install says to do. Its install downloads from its hosts, which the machine's network
 * or sandbox must allow. On Windows, the failure quoted may instead be the tool's own install refusing Windows at its
 * pin: a unit that needs such a tool is checked on Linux.
 */
export function installRemedy(tool: Pick<PinnedTool, "tool" | "version" | "hosts" | "remedy">, platform: NodeJS.Platform): string {
  const network = `Its install downloads from ${tool.hosts.join(", ")}: when a network or sandbox blocks them, allow them; otherwise ${tool.remedy ?? "check the network, or install it with pdd-setup"}. Then run this again.`;
  if (platform !== "win32") return network;
  return `This is Windows, and its install ran here as it is: when what it said is ${tool.tool} ${tool.version} itself not installing on Windows, check this unit on Linux, such as in WSL. ${network}`;
}

/** Whether the agent session runs offline (ATOMIC_OFFLINE or PI_OFFLINE is set), so pdd-kit downloads nothing. */
function sessionOffline(env: NodeJS.ProcessEnv): boolean {
  const value = (env.ATOMIC_OFFLINE ?? env.PI_OFFLINE)?.trim().toLowerCase();
  return value !== undefined && !["", "0", "false", "no", "off"].includes(value);
}

/** pdd-kit's own installer of a tool's archive (scripts/artifact-install.mjs), which needs only Node and curl. */
const artifactInstaller = fileURLToPath(new URL("../../scripts/artifact-install.mjs", import.meta.url));

/**
 * The glibc this Linux machine runs, such as `2.39`: Node's own report of it, else what the system's `ldd --version`
 * says of GNU libc; undefined where there is none, as on a Linux built on musl.
 */
function hostGlibc(): string | undefined {
  const header = (process.report.getReport() as { header?: { glibcVersionRuntime?: string } }).header;
  if (header?.glibcVersionRuntime) return header.glibcVersionRuntime;
  const ldd = ["/usr/bin/ldd", "/bin/ldd"].find(path => existsSync(path));
  const first = ldd === undefined ? "" : spawnSync(ldd, ["--version"], { encoding: "utf8" }).stdout?.split("\n")[0] ?? "";
  return /GLIBC|GNU libc/.test(first) ? /(\d+\.\d+)\s*$/.exec(first)?.[1] : undefined;
}

/** Whether glibc `version` is at least `floor`, each compared a number at a time. */
function glibcAtLeast(version: string, floor: string): boolean {
  const [have, need] = [version, floor].map(text => text.split(".").map(Number));
  for (let index = 0; index < Math.max(have!.length, need!.length); index++) {
    const [a, b] = [have![index] ?? 0, need![index] ?? 0];
    if (a !== b) return a > b;
  }
  return true;
}

/**
 * The archives of `tool` for this platform, from its table, and the commands that download each, check its SHA-256 and
 * unpack it into the folder the command runs in. A platform the table has no archive for, and a Linux older than the
 * glibc an archive needs, throw ToolInstallStop.
 */
function artifactInstall(tool: PinnedTool, table: ArtifactTable): Command[] {
  const here = platformOf();
  const row = Object.hasOwn(table.files, here) ? table.files[here as Platform] : undefined;
  if (row === undefined) {
    const there = Object.keys(table.files);
    throw new ToolInstallStop(tool.tool, tool.version, `${tool.tool} ${tool.version} isn't installed, and pdd-kit has no build of it for this platform, ${here}: it installs it on ${there.join(", ")}. Check this unit on ${there.length === 1 ? "that platform" : "one of those platforms"}.`);
  }
  const parts: readonly Artifact[] = Array.isArray(row) ? row : [row as Artifact];
  const floors = parts.flatMap(part => part.glibc === undefined ? [] : [part.glibc]);
  if (process.platform === "linux" && floors.length > 0) {
    const floor = floors.reduce((a, b) => glibcAtLeast(a, b) ? a : b);
    const host = hostGlibc();
    if (host === undefined || !glibcAtLeast(host, floor)) {
      throw new ToolInstallStop(tool.tool, tool.version, `${tool.tool} ${tool.version} isn't installed, and its build for ${here} needs glibc ${floor} or later, and this machine has ${host === undefined ? "no glibc pdd-kit can find" : `glibc ${host}`}: check this unit on a Linux with glibc ${floor} or later.`);
    }
  }
  return parts.map(part => ({ argv: ["node", artifactInstaller, `${table.base}${part.file}`, part.sha256, part.into, ".", ...table.signIn === undefined ? [] : [table.signIn]] }));
}

/**
 * The folder holding `tool` at its pinned version in `toolsHome()`, installing it there first when it isn't: a copy a
 * previous run installed is reused. A platform the tool has no archive for, and an offline session (ATOMIC_OFFLINE or
 * PI_OFFLINE set), install nothing. An install that fails, or that finishes without the tool, throws ToolInstallStop.
 * It leaves no empty folder it made behind, which would hide a copy installed later. Installs of one tool at one version
 * take turns, by the lock `takeInstallLock` takes: one that waited for its turn uses the copy installed meanwhile.
 */
export async function pinnedToolHome(tool: PinnedTool, signal: AbortSignal): Promise<string> {
  const dir = join(toolsHome(), tool.tool, tool.version);
  if (await usable(tool, dir, signal)) return dir;
  const table = tool.artifacts?.();
  const unpack = table === undefined ? [] : artifactInstall(tool, table);
  if (sessionOffline(process.env)) {
    throw new ToolInstallStop(tool.tool, tool.version, `${tool.tool} ${tool.version} isn't installed in ${dir}, and this session is offline (ATOMIC_OFFLINE or PI_OFFLINE is set), so pdd-kit downloads nothing: ${tool.remedy ? "run this again online" : "install it with pdd-setup, or run online"}.`);
  }
  const made = await missingFolders(dirname(dir));
  // The folders a first install makes on the way to the tool's are the person's own: no one else reads or writes them.
  await mkdir(dirname(dir), { recursive: true, mode: 0o700 });
  let lock: InstallLock | undefined;
  let target: string | undefined;
  let installed = false;
  try {
    lock = await takeInstallLock(dir, tool, signal);
    // The install that held the lock before this one may have installed the tool.
    if (await usable(tool, dir, signal)) {
      installed = true;
      return dir;
    }
    await lock.hold(tool);
    target = tool.relocatable ? `${dir}.installing-${randomBytes(6).toString("hex")}` : dir;
    let fresh = (await mkdir(target, { recursive: true })) !== undefined;
    const record = tool.relocatable ? undefined : await installRecord(target, tool);
    if (!fresh && record?.owned && !record.finished) {
      // A pdd-kit install of it that stopped before it finished, now gone: this one starts again from an empty folder.
      // The old one is renamed away whole first, so no one finds it part removed, and without its record.
      const away = `${target}.unfinished-${randomBytes(6).toString("hex")}`;
      await rename(target, away);
      await rm(away, { recursive: true, force: true, maxRetries: 5 }).catch(() => undefined);
      fresh = (await mkdir(target, { recursive: true })) !== undefined;
    }
    // The folder is PDD Kit's when this install made it, or when it holds PDD Kit's mark for the tool or its record of
    // installing it. A repair of it in place takes the mark away first, so an uninstall that listed the folder meanwhile
    // keeps the repaired tool, and marks it anew. A folder that was there before without either may hold someone's own
    // files, and stays unmarked.
    const mark = join(target, toolMark);
    const owned = fresh || await isToolMark(mark, tool) || record?.owned === true;
    if (!fresh && owned) await rm(mark, { force: true });
    // A tool that builds in place is unfinished from here until its install passes its check again.
    if (!tool.relocatable) await writeInstallRecord(target, tool, owned, false);
    const timeoutMs = tool.timeoutMs ?? defaultInstallTimeoutMs;
    const how = installRemedy(tool, process.platform);
    for (const command of [...unpack, ...tool.install(target)]) {
      await lock.hold(tool);
      lock.starting();
      const run = await runProcess(command.argv, { cwd: command.cwd ? resolve(target, command.cwd) : target, timeoutMs, signal, env: { ...process.env, ...tool.env?.(target) }, onSpawn: lock.running });
      const failure = processFailure(run, timeoutMs);
      if (failure !== undefined) {
        throw new ToolInstallStop(tool.tool, tool.version, `${tool.tool} ${tool.version} isn't installed, and installing it into ${dir} failed: \`${command.argv.map(shellQuote).join(" ")}\` ${failure}. ${how}`);
      }
    }
    if (!await tool.installed(target, signal)) throw new ToolInstallStop(tool.tool, tool.version, `${tool.tool} ${tool.version} isn't installed, and its install into ${dir} finished without it. ${how}`);
    await lock.hold(tool);
    // `pdd-kit uninstall --purge` removes a tool's folder whole by this mark.
    if (owned) await writeFile(mark, markText(tool, randomUUID()));
    if (tool.relocatable) await moveInto(tool, target, dir, signal);
    else await writeInstallRecord(target, tool, owned, true);
    installed = true;
    return dir;
  } finally {
    // A staging folder that can't be removed stays, as one a dead install left: no install takes it for the tool, and
    // the lock is given back all the same.
    if (tool.relocatable && target !== undefined) await rm(target, { recursive: true, force: true, maxRetries: 5 }).catch(() => undefined);
    await lock?.release();
    if (!installed) {
      for (const folder of made) if (!await rmdir(folder).then(() => true, () => false)) break;
    }
  }
}

/**
 * The record an install of a tool that builds in place keeps beside its folder, `<version>.install.json`: the tool, its
 * version, whether the folder is PDD Kit's, and when the install finished, written once the tool passed its check
 * there. Beside it, not in it, so the folder is empty when the install's first command, such as a `git clone` into it,
 * runs. Its folder is used only with a finished record, so a folder an install is still building, or one an install
 * that failed or died left, is never taken for the tool; and a PDD Kit folder an install left unfinished is installed
 * again from empty.
 */
const installRecordPath = (dir: string) => `${dir}.install.json`;

/** `dir`'s install record for `tool`; undefined when it has none naming the tool. */
async function installRecord(dir: string, tool: PinnedTool): Promise<{ owned: boolean; finished: boolean } | undefined> {
  try {
    const record = JSON.parse(await readFile(installRecordPath(dir), "utf8")) as { tool?: unknown; version?: unknown; owned?: unknown; finished?: unknown };
    return record.tool === tool.tool && record.version === tool.version ? { owned: record.owned === true, finished: typeof record.finished === "string" } : undefined;
  } catch {
    return undefined;
  }
}

/** Writes `dir`'s install record for `tool`, whole: it is written beside its place and renamed into it. */
async function writeInstallRecord(dir: string, tool: PinnedTool, owned: boolean, finished: boolean): Promise<void> {
  const next = `${installRecordPath(dir)}.${randomUUID()}`;
  await writeFile(next, `${JSON.stringify({ tool: tool.tool, version: tool.version, owned, finished: finished ? new Date().toISOString() : null })}\n`);
  await rename(next, installRecordPath(dir));
}

/**
 * Whether `dir` holds `tool` ready to use: the tool's own check passes there, and, for a tool that builds in place, its
 * install record, read after the check, says its install finished, so a check that passed on a half-built folder is
 * never taken. An install writes the record before it changes the folder. A folder with no record at all is one no
 * install of this PDD Kit touched, one an earlier PDD Kit installed or someone built: it is used when its check passes,
 * as it always was.
 */
async function usable(tool: PinnedTool, dir: string, signal: AbortSignal): Promise<boolean> {
  if (!await tool.installed(dir, signal)) return false;
  if (tool.relocatable) return true;
  if (!await lstat(installRecordPath(dir)).then(() => true, () => false)) return true;
  return (await installRecord(dir, tool))?.finished === true;
}

/** How often an install refreshes the time of the lock it holds. */
const lockRefreshMs = 5_000;
/** How long a lock goes unrefreshed before another install looks at whether its install is still running. */
const lockStaleMs = 120_000;
/**
 * How long a lock goes unrefreshed before another install takes it over when it can't tell whether its install still
 * runs: one from another machine, or whose processes this system can't tell apart from later ones given their ids.
 */
const lockAbandonedMs = 60 * 60_000;
/** The file in a lock naming the install holding it, whose time the holder refreshes; and the one naming the command it runs. */
const lockOwnerFile = "owner.json";
const lockCommandFile = "command.json";

/** A process an install lock names: its id, and when it started as `processStart` says (undefined when it couldn't say). */
type LockProcess = { pid: number; start?: string };

/**
 * A lock as another install reads it: who holds it, when the holder last refreshed it, and the processes it named. Its
 * command is undefined when the holder started none, `"unknown"` when the holder was starting one, or its record can't
 * be read, so no one can tell which process it is.
 */
type LockState = { owner: string; refreshed: number; host?: string; holder?: LockProcess; command?: LockProcess | "unknown" };

const execFileAsync = promisify(execFile);

/**
 * When the process `pid` started, as this system tells it: on Linux its start in clock ticks from /proc, on Windows what
 * the system's PowerShell says, elsewhere what /bin/ps says. A later process given the same id differs in it. Undefined
 * when the system can't say, or there is no such process.
 */
async function processStart(pid: number): Promise<string | undefined> {
  try {
    if (process.platform === "linux") {
      const stat = await readFile(`/proc/${pid}/stat`, "utf8");
      return stat.slice(stat.lastIndexOf(")") + 2).split(" ")[19] || undefined;
    }
    const [program, args] = process.platform === "win32"
      ? [join(process.env.SystemRoot || "C:\\Windows", "System32", "WindowsPowerShell", "v1.0", "powershell.exe"), ["-NoProfile", "-NonInteractive", "-Command", `(Get-Process -Id ${pid}).StartTime.ToFileTimeUtc()`]]
      : ["/bin/ps", ["-o", "lstart=", "-p", String(pid)]];
    return (await execFileAsync(program, args, { timeout: 30_000, windowsHide: true })).stdout.trim() || undefined;
  } catch {
    return undefined;
  }
}

/** This process's start, read once. */
let ownStart: Promise<string | undefined> | undefined;

/** Whether a process with id `pid` runs on this machine. */
function running(pid: number): boolean {
  try {
    process.kill(pid, 0);
    return true;
  } catch (error) {
    return (error as NodeJS.ErrnoException).code === "EPERM";
  }
}

/** The process a lock's record names, when the record names one. */
function lockProcess(value: unknown): LockProcess | undefined {
  const { pid, start } = (value ?? {}) as { pid?: unknown; start?: unknown };
  return Number.isSafeInteger(pid) && (pid as number) > 0 ? { pid: pid as number, start: typeof start === "string" ? start : undefined } : undefined;
}

/**
 * The lock folder `lock` as another install reads it: the install its owner file names and when that holder last
 * refreshed it, both read from the one file opened once, so they are the same install's; with the machine, holder and
 * command it named. A folder without an owner file is named by the folder. Undefined when there is no lock.
 */
async function lockState(lock: string): Promise<LockState | undefined> {
  const file = await open(join(lock, lockOwnerFile)).catch(() => undefined);
  if (file === undefined) {
    const folder = await lstat(lock).catch(() => undefined);
    return folder && { owner: `folder-${folder.ino}`, refreshed: folder.mtimeMs };
  }
  let record: { id?: unknown; host?: unknown } = {};
  let refreshed: number;
  let ino: number;
  try {
    ({ mtimeMs: refreshed, ino } = await file.stat());
    record = JSON.parse(await file.readFile("utf8")) as typeof record;
  } catch {
    refreshed ??= 0;
    ino ??= 0;
  } finally {
    await file.close();
  }
  const command = await readFile(join(lock, lockCommandFile), "utf8").then(
    text => {
      try {
        return lockProcess(JSON.parse(text)) ?? "unknown";
      } catch {
        return "unknown";
      }
    },
    (error: NodeJS.ErrnoException) => error.code === "ENOENT" ? undefined : "unknown",
  );
  const id = record.id;
  return {
    owner: typeof id === "string" && /^[0-9a-f-]{36}$/.test(id) ? id : `file-${ino}`,
    refreshed,
    host: typeof record.host === "string" ? record.host : undefined,
    holder: lockProcess(record),
    command,
  };
}

/**
 * Whether the install that holds the lock `state` reads is gone, so another may take the lock over: `"gone"`, `"held"`,
 * or `"unknown"` when pdd-kit can't tell. On this machine it is gone once its holder and the command it ran have both
 * stopped: neither id runs, or each one that runs started at another time than the lock says, and no process the
 * command started runs on in its process group (see `runProcess`; on Windows, Node ends a process's commands, and what
 * they started, with it). A lock its holder
 * refreshed within lockStaleMs is read by ids alone, and a holder that runs is never taken from, however long ago it
 * refreshed the lock. A gone lock is read again, and is gone only when it still names the same command: a holder that
 * stopped after the lock was read may have started another first. A lock from another machine, one whose processes
 * this system can't tell apart from later ones, and one whose command can't be told, are unknown.
 */
async function lockAbandoned(lock: string, state: LockState): Promise<"gone" | "held" | "unknown"> {
  if (state.host !== hostname() || state.holder === undefined || state.command === "unknown" || (state.command?.pid ?? 2) < 2) return "unknown";
  const command = state.command;
  // On Linux and macOS each command runs in a process group of its own, named by its id: a process it started that
  // runs on after it stopped, such as a build its shell started, keeps that group, and no later process gets its id.
  const groupRuns = () => command !== undefined && process.platform !== "win32" && !running(command.pid) && running(-command.pid);
  if (groupRuns()) return "held";
  const named = [state.holder, ...command === undefined ? [] : [command]];
  const live = named.filter(process => running(process.pid));
  if (live.length > 0) {
    if (Date.now() - state.refreshed < lockStaleMs) return "held";
    const starts = await Promise.all(live.map(process => processStart(process.pid)));
    if (live.some((process, at) => process.start !== undefined && starts[at] === process.start)) return "held";
    if (!live.every((process, at) => process.start !== undefined && starts[at] !== undefined)) return "unknown";
  }
  const again = await lockState(lock);
  const same = (a?: LockProcess | "unknown", b?: LockProcess | "unknown") => a === b || (typeof a === "object" && typeof b === "object" && a.pid === b.pid && a.start === b.start);
  if (again === undefined || again.owner !== state.owner || !same(again.command, command)) return "held";
  // Last, the command's whole group: one whose leader stopped since it was looked at may still have a process in it.
  // (A leader id that runs here runs another process, as its start showed: its group is that one's.)
  return groupRuns() ? "held" : "gone";
}

/** The lock of installing one tool at one version, as the install holding it uses it. */
type InstallLock = {
  /** Stops with ToolInstallStop unless this install still holds the lock. */
  hold(tool: PinnedTool): Promise<void>;
  /** Says in the lock that this install is starting a command; throws when it can't, so none starts unnamed. */
  starting(): void;
  /** Names `pid`, a command this install started, in the lock, so another install waits for it to stop too. */
  running(pid: number): void;
  /** Gives the lock back, and removes what this install made beside it. */
  release(): Promise<void>;
};

/** Renames `from` to `to`; whether it did. Renaming a folder onto one that holds anything fails, on every platform. */
const renamed = (from: string, to: string) => rename(from, to).then(() => true, () => false);

/** Sets the time of `file` to now, when it is there. */
const touch = (file: string) => {
  const now = new Date();
  return utimes(file, now, now).catch(() => undefined);
};

/**
 * The generations of the lock of installing `dir`, the folders `<dir>.lock.<n>`: `held`, the highest n whose folder holds
 * an owner file, as every lock an install takes does; `last`, the highest n of any such folder; and the others by
 * kind: `owned`, each holding an owner file, and `young`, each holding none and made within lockAbandonedMs, one an
 * install is making, or one no install made. Undefined where there is none.
 */
async function generations(dir: string): Promise<{ held?: number; last?: number; owned: number[]; young: number[] }> {
  const prefix = `${basename(dir)}.lock.`;
  const numbers = (await readdir(dirname(dir)).catch(() => [] as string[]))
    .filter(name => name.startsWith(prefix) && /^[1-9][0-9]{0,8}$/.test(name.slice(prefix.length)))
    .map(name => Number(name.slice(prefix.length)))
    .sort((a, b) => b - a);
  const owned: number[] = [];
  const young: number[] = [];
  for (const n of numbers) {
    if (await lstat(join(`${dir}.lock.${n}`, lockOwnerFile)).then(() => true, () => false)) owned.push(n);
    else if (await lstat(`${dir}.lock.${n}`).then(folder => Date.now() - folder.mtimeMs < lockAbandonedMs, () => false)) young.push(n);
  }
  return { held: owned[0], last: numbers[0], owned, young };
}

/**
 * Takes the lock of installing `dir`, waiting while another install holds it. The lock is the folder `<dir>.lock.<n>`
 * with the highest n that holds an owner file, its generation. An install takes the next generation, after every
 * generation folder there, with mkdir, which fails whenever that name is taken, by an empty folder too, then writes its
 * `owner.json` into it whole (its id, its machine, and its process and when that started). It takes one when the install
 * holding each generation there is gone (see `lockAbandoned`), or none is held; and it reads the folder
 * again first while a generation folder without an owner file, made within lockAbandonedMs, is above the held one: one
 * an install is making, or one no install made. Having taken one, it reads the generations again, and gives its own
 * back and starts over when another is being made, or held by an install it didn't judge gone: another install's,
 * taken from another reading meanwhile. It
 * never moves another's lock, and a lock no longer there is read again. The holder refreshes its owner file's time every
 * lockRefreshMs, names each command it runs in `command.json`, and gives the lock back by renaming it aside before
 * removing it, so no install finds one half removed. A generation whose install died stays, as everything a dead
 * install left does: each install removes only the folders it made, by their names.
 */
async function takeInstallLock(dir: string, tool: PinnedTool, signal: AbortSignal): Promise<InstallLock> {
  const generation = (n: number) => `${dir}.lock.${n}`;
  const start = await (ownStart ??= processStart(process.pid));
  // The id of the generation this install took last: each it takes names a new one, so none taken again after one
  // given back is ever the install another judged gone.
  let id = "";
  // Gives generation `n`, this install's, back: renamed aside whole, then removed.
  const giveBack = async (n: number) => {
    const away = `${dir}.lock.released-${id}`;
    // Windows can refuse a rename for a moment while another process reads the folder.
    for (let attempt = 0; attempt < 20 && (await lockState(generation(n)))?.owner === id; attempt++) {
      if (await renamed(generation(n), away)) {
        await rm(away, { recursive: true, force: true, maxRetries: 5 }).catch(() => undefined);
        return;
      }
      await sleep(100);
    }
  };
  // The installs holding generations `owned`, when each is gone; undefined when one isn't. A generation below the
  // highest may be held still, when an install that took the highest from an older reading died before it found that
  // one and gave its own back. One no longer there was given back. One pdd-kit can't tell has stopped is waited for:
  // a relocatable tool's for lockAbandonedMs, since what such an install writes is only its own staging folder; a tool
  // that builds in place can't be installed over an install that may still write its folder, so a person decides.
  const allGone = async (owned: number[]) => {
    const gone = new Set<string>();
    for (const n of owned) {
      const state = await lockState(generation(n));
      if (state === undefined) continue;
      const verdict = await lockAbandoned(generation(n), state);
      if (verdict === "held") return undefined;
      if (verdict === "unknown") {
        const minutes = Math.round((Date.now() - state.refreshed) / 60_000);
        if (minutes < lockAbandonedMs / 60_000) return undefined;
        const whose = state.host === undefined || state.host === hostname() ? "an install pdd-kit can't tell has stopped" : `an install on ${state.host}`;
        if (!tool.relocatable) {
          throw new ToolInstallStop(tool.tool, tool.version, `${tool.tool} ${tool.version} isn't installed: ${whose} left its lock ${generation(n)} ${minutes} minutes ago, and a tool that builds in place isn't installed while that install may still write its folder. If no install of it runs, remove ${generation(n)}, then run this again.`);
        }
        process.stderr.write(`pdd-kit: taking over the install lock ${generation(n)}, which ${whose} left ${minutes} minutes ago\n`);
      }
      gone.add(state.owner);
    }
    return gone;
  };
  let held: number;
  for (;;) {
    signal.throwIfAborted();
    // The folder the tool's is in may be gone: an install that failed removes the empty folders it made.
    await mkdir(dirname(dir), { recursive: true, mode: 0o700 });
    const seen = await generations(dir);
    const gone = seen.young.some(n => n > (seen.held ?? 0)) ? undefined : await allGone(seen.owned);
    const next = gone === undefined ? undefined : (seen.last ?? 0) + 1;
    if (next !== undefined && await mkdir(generation(next), { mode: 0o700 }).then(() => true, () => false)) {
      id = randomUUID();
      try {
        const named = join(generation(next), `${lockOwnerFile}.${id}`);
        await writeFile(named, `${JSON.stringify({ id, host: hostname(), pid: process.pid, start, started: new Date().toISOString() })}\n`);
        await rename(named, join(generation(next), lockOwnerFile));
      } catch (error) {
        await rm(generation(next), { recursive: true, force: true, maxRetries: 5 }).catch(() => undefined);
        throw error;
      }
      // Any other generation held but by an install judged gone, or being made, is another install's, taken from
      // another reading meanwhile.
      const after = await generations(dir);
      let alone = !after.young.some(n => n !== next);
      for (const n of after.owned) if (alone && n !== next) alone = gone!.has((await lockState(generation(n)))?.owner ?? "");
      if (alone) {
        held = next;
        break;
      }
      await giveBack(next);
    }
    await sleep(100 + Math.random() * 150, undefined, { signal });
  }
  const lock = generation(held);
  const refresh = setInterval(() => void touch(join(lock, lockOwnerFile)), lockRefreshMs);
  refresh.unref();
  let naming = Promise.resolve();
  let commands = 0;
  // Writes the lock's command record whole: beside its place, then renamed into it.
  const name = (record: LockProcess | { starting: true }) => {
    const next = join(lock, `${lockCommandFile}.${randomUUID()}`);
    try {
      writeFileSync(next, `${JSON.stringify(record)}\n`);
      renameSync(next, join(lock, lockCommandFile));
    } catch (error) {
      rmSync(next, { force: true });
      throw error;
    }
  };
  const ours = async () => (await generations(dir)).held === held && (await lockState(lock))?.owner === id;
  return {
    async hold(tool) {
      if (!await ours()) {
        throw new ToolInstallStop(tool.tool, tool.version, `${tool.tool} ${tool.version} isn't installed: another install took over its lock in ${dirname(dir)} while this one ran, so this one stopped. Run this again.`);
      }
    },
    starting() {
      commands++;
      name({ starting: true });
    },
    running(pid) {
      // Its id at once, as it starts; then when it started too, once the system says, unless a later command has started
      // meanwhile. Until then, another install waits for it by its id; one whose record says it is starting, or can't
      // be read, can't be told stopped.
      const record = (value: LockProcess) => {
        try {
          name(value);
        } catch {
          // The record still says a command is starting.
        }
      };
      const command = commands;
      record({ pid });
      naming = naming.then(async () => {
        const start = await processStart(pid);
        if (command === commands) record({ pid, start });
      }).catch(() => undefined);
    },
    async release() {
      clearInterval(refresh);
      await naming;
      await giveBack(held);
    },
  };
}

/**
 * The folders from `folder` up that aren't there yet, `folder` first: the ones an install makes, and removes again when
 * it fails. They are named as `folder` is: Windows can name a folder otherwise, by its short name, so a folder `mkdir`
 * names may not begin with `folder`'s own spelling.
 */
async function missingFolders(folder: string): Promise<string[]> {
  const missing: string[] = [];
  for (let at = folder; dirname(at) !== at && !await lstat(at).then(() => true, () => false); at = dirname(at)) missing.push(at);
  return missing;
}

/**
 * Moves a finished install at `target` to `dir`. A concurrent install that put the tool there first wins. A folder there
 * that isn't the tool (another commit, a broken or half-removed copy) is moved aside and removed, so it can't block every
 * later install: renaming a folder over a non-empty one fails on every platform.
 */
async function moveInto(tool: PinnedTool, target: string, dir: string, signal: AbortSignal): Promise<void> {
  const moved = await rename(target, dir).then(() => true, () => false);
  if (moved || await tool.installed(dir, signal)) return;
  const stale = `${dir}.stale-${randomBytes(6).toString("hex")}`;
  await rename(dir, stale).catch(() => undefined);
  try {
    await rename(target, dir).catch(async (error: unknown) => {
      if (!await tool.installed(dir, signal)) throw error;
    });
  } finally {
    await rm(stale, { recursive: true, force: true });
  }
}

/** Puts `dir` first on this process's PATH, so the sessions and commands it starts later run the tool there. */
export function onPath(dir: string) {
  const entries = (process.env.PATH ?? "").split(delimiter).filter(entry => entry && entry !== dir);
  process.env.PATH = [dir, ...entries].join(delimiter);
}

/** Whether `home` is a git checkout of `commit` (its HEAD detached at it, as a setup install leaves it) with `binary` built and executable. */
export async function isBuiltCheckout(home: string, commit: string, binary: string): Promise<boolean> {
  const head = await readFile(join(home, ".git", "HEAD"), "utf8").then(text => text.trim(), () => undefined);
  return head === commit && await access(binary, constants.X_OK).then(() => true, () => false);
}

/**
 * The checkout a translator's commands use, at its pinned commit: `home` when it already is one, otherwise the copy
 * pdd-kit installs in its tools folder with the backend's own setup commands (which install into `variable`), named in
 * `variable` from then on so this process's commands and sessions use it.
 */
export async function pinnedCheckout(home: string, variable: string, tool: PinnedTool, binary: (home: string) => string, signal: AbortSignal): Promise<string> {
  // pdd-kit's own copy is taken only through pinnedToolHome, which never takes one whose install isn't finished.
  if (resolve(home) !== resolve(toolsHome(), tool.tool, tool.version) && await isBuiltCheckout(home, tool.version, binary(home))) return home;
  const installed = await pinnedToolHome(tool, signal);
  process.env[variable] = installed;
  return installed;
}
