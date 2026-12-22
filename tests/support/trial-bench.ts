/**
 * The parts of pdd-status-trial.ts --bench that read no project: the groups --only names, the median, the mount a path
 * is on, the machine the benchmark ran on, and the Markdown it prints.
 */
import { closeSync, constants, openSync, readFileSync, realpathSync } from "node:fs";
import { arch, availableParallelism, cpus, freemem, platform, release, totalmem } from "node:os";
import { resolve } from "node:path";

import { resolveProgram, spawnProgramSync } from "../../packages/core/src/program-launch.ts";

/** What --only can name, in the order the benchmark runs them. */
export const benchGroups = ["hooks", "progress", "plan", "report", "trust", "mutation"] as const;
export type BenchGroup = (typeof benchGroups)[number];

/** The groups `only` (--only's comma-separated list) names, in the benchmark's order, or what is wrong with it. */
export function readGroups(only: string): BenchGroup[] | { problem: string } {
  const named = only.split(",").map(word => word.trim()).filter(word => word !== "");
  const unknown = named.filter(word => !(benchGroups as readonly string[]).includes(word));
  if (unknown.length) return { problem: `--only has no group ${unknown.join(", ")}: name some of ${benchGroups.join(", ")}` };
  if (!named.length) return { problem: `--only needs a group: name some of ${benchGroups.join(", ")}` };
  return benchGroups.filter(group => named.includes(group));
}

/**
 * The temporary folder a command started with `env` on `platform` gets from Node's os.tmpdir(), where pdd-kit's
 * commands make their scratch folders: on Windows TEMP, else TMP, else the Windows folder's temp; elsewhere TMPDIR,
 * else TMP, else TEMP, else /tmp. A trailing separator is dropped, as tmpdir() drops it.
 */
export function temporaryFolder(env: NodeJS.ProcessEnv, platform: NodeJS.Platform): string {
  const set = (name: string) => env[name] || undefined;
  if (platform === "win32") return (set("TEMP") ?? set("TMP") ?? `${set("SystemRoot") ?? set("windir") ?? "C:\\Windows"}\\temp`).replace(/(?<!:)\\$/, "");
  const folder = set("TMPDIR") ?? set("TMP") ?? set("TEMP") ?? "/tmp";
  return folder.length > 1 && folder.endsWith("/") ? folder.slice(0, -1) : folder;
}

export function median(values: readonly number[]): number {
  const sorted = [...values].sort((a, b) => a - b);
  const middle = Math.floor(sorted.length / 2);
  return sorted.length % 2 === 1 ? sorted[middle]! : (sorted[middle - 1]! + sorted[middle]!) / 2;
}

export interface Mount { type: string; source: string; mountPoint: string; aname?: string }

/**
 * The mount whose ID, mountinfo's first field, is `mountId`, as `mountinfo` (Linux's /proc/self/mountinfo) lists it, or
 * undefined when no line has that ID. A 9P mount names what it serves in its aname option: WSL's Windows drives are
 * aname=drvfs.
 */
export function mountFrom(mountinfo: string, mountId: number): Mount | undefined {
  const unescape = (text: string) => text.replace(/\\([0-7]{3})/g, (_, octal: string) => String.fromCharCode(parseInt(octal, 8)));
  for (const line of mountinfo.split("\n")) {
    const [mounted = "", described] = line.split(" - ");
    const fields = mounted.split(" ");
    if (described === undefined || fields[0] !== String(mountId)) continue;
    const [type = "", source = "", options = ""] = described.split(" ");
    const aname = /(?:^|[,;])aname=([^,;]+)/.exec(options)?.[1];
    return { type, source: unescape(source), mountPoint: unescape(fields[4] ?? ""), ...aname === undefined ? {} : { aname } };
  }
  return undefined;
}

/**
 * The ID of the mount the file or folder `path` is on, as Linux reports it for an open file (mnt_id in
 * /proc/self/fdinfo), or undefined when it can't be opened or the kernel doesn't say. Asking the kernel, not matching
 * mount points, gets it right when a later mount hides an earlier one below it: mountinfo still lists the hidden one.
 */
function mountIdOf(path: string): number | undefined {
  let fd: number;
  try {
    fd = openSync(path, constants.O_RDONLY | constants.O_NONBLOCK);
  } catch {
    return undefined;
  }
  try {
    const id = /^mnt_id:\s*(\d+)$/m.exec(readFileSync(`/proc/self/fdinfo/${fd}`, "utf8"))?.[1];
    return id === undefined ? undefined : Number(id);
  } catch {
    return undefined;
  } finally {
    closeSync(fd);
  }
}

const output = (program: string, args: readonly string[]) => {
  const found = resolveProgram(program);
  if (found === undefined) return undefined;
  const result = spawnProgramSync(found, args, { cwd: "/", encoding: "utf8" });
  return result.status === 0 ? result.stdout : undefined;
};

/** The mount `path` is on: on Linux from /proc/self/mountinfo, elsewhere from df and mount; undefined where neither tells. */
export function mountOf(path: string): Mount | undefined {
  let real: string;
  try {
    real = realpathSync(path);
  } catch {
    real = resolve(path);
  }
  if (platform() === "linux") {
    const id = mountIdOf(real);
    return id === undefined ? undefined : mountFrom(readFileSync("/proc/self/mountinfo", "utf8"), id);
  }
  const mountPoint = output("df", ["-P", real])?.split("\n")[1]?.split(/\s+/).slice(5).join(" ");
  if (mountPoint === undefined) return undefined;
  for (const line of output("mount", [])?.split("\n") ?? []) {
    const match = /^(.*) on (.*) \(([^,)]+)/.exec(line);
    if (match?.[2] === mountPoint) return { type: match[3]!, source: match[1]!, mountPoint };
  }
  return undefined;
}

export const shownMount = (mount: Mount | undefined) => mount === undefined ? "unknown" : `${mount.type}${mount.aname === undefined ? "" : ` (aname=${mount.aname})`}, ${mount.source} on ${mount.mountPoint}`;

/**
 * The machine the benchmark ran on, as far as Node and the system tell, and the filesystems of `paths`: the project,
 * the tools it uses and the temporary folder its commands get.
 */
export function machine(paths: { project: string; tools: string | undefined; temporary: string }) {
  const kernel = release();
  const wsl = platform() === "linux" && /microsoft|wsl/i.test(kernel) ? (/wsl2/i.test(kernel) ? 2 : 1) : false;
  const { project, tools, temporary } = paths;
  return {
    platform: platform(), arch: arch(), kernel, wsl, cores: availableParallelism(), cpu: cpus()[0]?.model ?? "unknown",
    memoryGB: Number((totalmem() / 1e9).toFixed(1)), freeMemoryGB: Number((freemem() / 1e9).toFixed(1)), node: process.version,
    filesystems: { project: mountOf(project), tools: tools === undefined ? undefined : mountOf(tools), temporary: mountOf(temporary) },
    paths: { project, tools, temporary },
  };
}
export type Machine = ReturnType<typeof machine>;

/** One command the benchmark measured: its wall time on each run, and the files it loaded when it counts them. */
export interface Measured {
  name: string;
  group: BenchGroup;
  command: string;
  seconds: number[];
  exitCodes: number[];
  median: number;
  min: number;
  max: number;
  files?: { files: number; typescript: number };
}

export interface MutationRun {
  kind: "spec" | "code";
  snapshot: string;
  seconds: number;
  exitCode: number;
  seed: string;
  jobs?: number;
  generated?: number;
  killed?: number;
  timedOut?: number;
  unviable?: number;
  survived?: number;
  mutants: { id: string; outcome: string }[];
}

export interface BenchResult {
  date: string;
  project: string;
  pddKit: { entry: string; version: string };
  runs: number;
  verificationRuns: number;
  groups: BenchGroup[];
  machine: Machine;
  /** The 1, 5 and 15 minute load averages before and after each group ran. */
  loadAverage: { group: BenchGroup; before: number[]; after: number[] }[];
  totalSeconds: number;
  commands: Measured[];
  mutation: MutationRun[];
}

const seconds = (value: number) => Number.isNaN(value) ? "n/a" : `${value.toFixed(value < 10 ? 2 : 1)} s`;
const load = (values: readonly number[]) => values.map(value => value.toFixed(2)).join(" ");

/** The benchmark's result as Markdown: the machine, the load around each group, the commands, then mutation by mutant. */
export function benchTable(result: BenchResult): string {
  const { machine: context } = result;
  const system = context.wsl === false ? context.platform : `WSL ${context.wsl}`;
  const lines = [
    "| Machine | |",
    "| --- | --- |",
    `| System | ${system}, kernel ${context.kernel}, ${context.arch} |`,
    `| CPU and memory | ${context.cores} cores (${context.cpu}), ${context.memoryGB} GB, ${context.freeMemoryGB} GB free at the start |`,
    `| Project's filesystem | ${shownMount(context.filesystems.project)} |`,
    `| Tools' filesystem | ${shownMount(context.filesystems.tools)} |`,
    `| Temporary folder's filesystem | ${shownMount(context.filesystems.temporary)} |`,
    `| Node.js, PDD Kit | ${context.node}, ${result.pddKit.version} |`,
    `| Runs | ${result.runs} of each hook, progress and plan command, after one unmeasured; ${result.verificationRuns} of each report and trust; mutation once. ${Math.round(result.totalSeconds / 60)} min in all |`,
    "",
    "| Group | Load average before (1, 5, 15 min) | After |",
    "| --- | --- | --- |",
    ...result.loadAverage.map(entry => `| ${entry.group} | ${load(entry.before)} | ${load(entry.after)} |`),
  ];
  const commands = result.commands.map(entry => {
    const failed = entry.exitCodes.some(code => code !== 0) ? ` (exit ${[...new Set(entry.exitCodes)].join(", ")})` : "";
    return `| ${entry.name}${failed} | ${seconds(entry.median)} | ${seconds(entry.min)} | ${seconds(entry.max)} | ${entry.files === undefined ? "" : `${entry.files.files} (${entry.files.typescript})`} |`;
  });
  if (commands.length) lines.push("", "| Command | Median | Min | Max | Files loaded (.ts) |", "| --- | ---: | ---: | ---: | ---: |", ...commands);
  if (result.mutation.length) {
    lines.push(
      "",
      "| Mutation, run once | Wall | Mutants | Killed | Survived | Unviable | Workers |",
      "| --- | ---: | ---: | ---: | ---: | ---: | ---: |",
      ...result.mutation.map(entry => `| ${entry.kind} on ${entry.snapshot}, seed ${entry.seed}${entry.exitCode === 0 ? "" : ` (exit ${entry.exitCode})`} | ${seconds(entry.seconds)} | ${entry.generated ?? ""} | ${entry.killed ?? ""} | ${entry.survived ?? ""} | ${entry.unviable ?? ""} | ${entry.jobs ?? ""} |`),
      "",
      "| Mutant | Outcome |",
      "| --- | --- |",
      ...result.mutation.flatMap(entry => entry.mutants.map(mutant => `| ${entry.kind} ${mutant.id} | ${mutant.outcome} |`)),
    );
  }
  return `${lines.join("\n")}\n`;
}
