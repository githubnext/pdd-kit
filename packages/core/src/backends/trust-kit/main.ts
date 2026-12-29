/**
 * The trust gates of the LemmaScript, pulse-c and pulse-csharp backends behind one command line, which `pdd-kit tool
 * <backend> trust` runs for the prove command and the committed `.github/pdd-kit/trust-gate.mjs` runs in CI, so both
 * decide alike. It imports only Node's own modules and pdd-kit modules that do.
 *
 *   lemmascript [--audit <PddKitAudit.lean>] <file.ts>...
 *   pulse-c [--whole] --run <out> <file.c>... [--spec <pal_specs.h> [--spec-out <out>]]... [--run <out> ...]...
 *   pulse-csharp --out <out> --palcs <pal-csharp checkout> [--project <project.csproj>] <file.cs>...
 *   pulse-csharp-files <project.csproj>   the C# files a project that references Pal.Annotations compiles, one a line
 *
 * Paths are relative to the current folder, and `--root <dir>` names the repository (the git top level, else the
 * current folder). `--format json` prints a machine-readable JSON receipt summary instead of the human-readable account,
 * and `--json-out <file.json>` writes that JSON receipt summary to a file while keeping stdout in the requested format.
 * pulse-c's TRUSTED comments are checked for strays in the C files it is given, and with `--whole`, as
 * CI runs it over every file, in the headers too. It prints the account and returns 0 when it ends with `trust account:
 * justified`, 1 when it doesn't, and 2 on a mistake in its arguments. `--help` or `-h`, alone or right after the
 * backend, prints how to call it, for that backend or for every one, and returns 0; anywhere else it is a mistake.
 */
import { closeSync, constants, fstatSync, mkdirSync, openSync, readSync, writeFileSync } from "node:fs";
import { dirname, isAbsolute, resolve, sep } from "node:path";

import { lemmascriptTrust, type GateAudit } from "../lemmascript/trust.ts";
import { resolveProgram, spawnProgramSync } from "../../program-launch.ts";
import { palTrust, type PalRun } from "../pulse-c/trust.ts";
import { csharpProjectFiles, palcsTrust } from "../pulse-csharp/trust.ts";
import { gobraTrust } from "../gobra/trust.ts";

/** How the gate is called for each backend it runs; each also takes --root <dir>, the repository, by default git's top level. */
export const trustGateUsages = {
  "gobra": "node .github/pdd-kit/trust-gate.mjs gobra [--root <dir>] <file.go|file.gobra>...",
  "lemmascript": "node .github/pdd-kit/trust-gate.mjs lemmascript [--root <dir>] [--audit <PddKitAudit.lean>] <file.ts>...",
  "pulse-c": "node .github/pdd-kit/trust-gate.mjs pulse-c [--root <dir>] [--whole] --run <out> <file.c>... [--spec <pal_specs.h> [--spec-out <out>]]... [--run <out> ...]...",
  "pulse-csharp": "node .github/pdd-kit/trust-gate.mjs pulse-csharp [--root <dir>] --out <out> --palcs <pal-csharp checkout> [--project <project.csproj>] <file.cs>...",
  "pulse-csharp-files": "node .github/pdd-kit/trust-gate.mjs pulse-csharp-files <project.csproj>",
} as const;

/** The usage of the gate for `backend`, or of every backend when it names none the gate runs. */
const usageOf = (backend: string | undefined) => {
  const lines = backend !== undefined && Object.hasOwn(trustGateUsages, backend) ? [trustGateUsages[backend as keyof typeof trustGateUsages]] : Object.values(trustGateUsages);
  return `usage: ${lines.join("\n       ")}`;
};

/** A call the gate can't read: what is wrong with it, said first, then how to call the gate for `backend`; exit 2. */
const refused = (backend: string | undefined, why: string) => ({ text: `${why}\n${usageOf(backend)}`, exitCode: 2 });

/** The repository the current folder is in: git's top level, asked of the git PATH's absolute folders name, else the current folder. */
function repositoryRoot(): string {
  const git = resolveProgram("git");
  const top = git === undefined ? undefined : spawnProgramSync(git, ["rev-parse", "--show-toplevel"], { encoding: "utf8" });
  return top?.status === 0 && top.stdout.trim() ? top.stdout.trim() : process.cwd();
}

/** The most bytes the carried audit program may hold, far more than the PddKitAudit.lean pdd-kit ships. */
const auditProgramLimit = 1 << 20;

/**
 * Whether the file at `a` holds the program at `b`, the same bytes once each `\r\n` is read as `\n`, as trust-gate
 * --check reads the files it wrote: a checkout on Windows can write either line end. The program is read up to
 * `auditProgramLimit` bytes, and `a` up to the program's length with every line end doubled; a file that is no regular
 * file, or holds a byte past its limit however it grows while it is read, isn't it. Each is opened so that a pipe can't
 * block the read.
 */
function sameText(a: string, b: string): boolean {
  const text = (path: string, limit: number): string | undefined => {
    const fd = openSync(path, constants.O_RDONLY | (constants.O_NONBLOCK ?? 0));
    try {
      if (!fstatSync(fd).isFile()) return undefined;
      const buffer = Buffer.alloc(limit + 1);
      let length = 0;
      while (length < buffer.length) {
        const read = readSync(fd, buffer, length, buffer.length - length, null);
        if (read === 0) break;
        length += read;
      }
      return length > limit ? undefined : buffer.toString("latin1", 0, length).replaceAll("\r\n", "\n");
    } finally {
      closeSync(fd);
    }
  };
  try {
    const program = text(b, auditProgramLimit);
    return program !== undefined && text(a, 2 * program.length) === program;
  } catch {
    return false;
  }
}

type ReceiptEntryStatus = "justified" | "missing" | "stray" | "proven" | "exempt" | "refused" | "other";
type ReceiptEntry = { status: ReceiptEntryStatus; line: string };
type TrustGateReceipt = {
  schema_version: 1;
  receipt_kind: "local-trust-gate";
  backend: string;
  ok: boolean;
  exit_code: number;
  verdict: string;
  counts: { justified: number; missing: number; stray: number; proven: number; exempt: number; refused: number };
  entries: ReceiptEntry[];
  notes: string[];
  files: { read?: string[]; generated?: string[] };
  raw_text: string;
  unverified_or_missing: string[];
};

const classifyReceiptLine = (line: string): ReceiptEntryStatus => {
  if (/^justified(?:\s|$)/i.test(line)) return "justified";
  if (/^MISSING(?:\s|$)/.test(line)) return "missing";
  if (/^STRAY(?:\s|$)/.test(line)) return "stray";
  if (/^proven(?:\s|$)/i.test(line)) return "proven";
  if (/^EXEMPT(?:\s|$)/.test(line)) return "exempt";
  if (/^(?:REFUSED|NO PROOF|ASSUME|ADMIT)(?:\s|$)/.test(line)) return "refused";
  return "other";
};

export const buildTrustGateReceipt = (
  backend: string,
  result: { text: string; exitCode: number; notes?: string[]; read?: string[]; generated?: string[] },
): TrustGateReceipt => {
  const lines = result.text.split("\n").filter(line => line.length > 0);
  const last = lines.at(-1) ?? "";
  const hasVerdict = last.startsWith("trust account:");
  const bodyLines = hasVerdict ? lines.slice(0, -1) : lines;
  const counts = { justified: 0, missing: 0, stray: 0, proven: 0, exempt: 0, refused: 0 };
  const entries: ReceiptEntry[] = bodyLines.map(line => {
    const status = classifyReceiptLine(line);
    if (status !== "other") counts[status]++;
    return { status, line };
  });
  const unverified_or_missing = [
    "tool_versions",
    "input_digests",
    "spec_quality",
    "external_attestation",
    ...result.read === undefined ? ["read_files"] : [],
    ...result.generated === undefined ? ["generated_files"] : [],
  ];
  return {
    schema_version: 1,
    receipt_kind: "local-trust-gate",
    backend,
    ok: result.exitCode === 0,
    exit_code: result.exitCode,
    verdict: hasVerdict ? last : "",
    counts,
    entries,
    notes: result.notes ?? [],
    files: {
      ...result.read === undefined ? {} : { read: result.read },
      ...result.generated === undefined ? {} : { generated: result.generated },
    },
    raw_text: result.text,
    unverified_or_missing,
  };
};

/**
 * Runs the gate `args` name, Lean's audit running `auditProgram`, PddKitAudit.lean, which an `--audit` must name, and
 * gives back what to print and the exit code, and for LemmaScript a line for each of Lean's programs that ran, saying
 * whether it ran natively or through Lean's interpreter (helpers.ts), which isn't part of the account, and Lean's audit of
 * each file the gate audited (`audits`, by the file as the gate read it), which isn't either; and for Pulse for C the files
 * its tools opened (`read`) and those of them the project's build writes (`generated`), for a receipt of the run.
 */
export async function trustGate(args: readonly string[], auditProgram: string, signal?: AbortSignal): Promise<{ text: string; exitCode: number; notes?: string[]; audits?: Map<string, GateAudit>; read?: string[]; generated?: string[] }> {
  const [backend, ...rest] = args;
  // Help is a call of its own: alone, or right after the backend. A gate's 0 means it checked, so a help word anywhere
  // else, an option's value or a file, makes the call a mistake rather than a pass.
  const isHelp = (word: string | undefined) => word === "--help" || word === "-h";
  const known = backend !== undefined && Object.hasOwn(trustGateUsages, backend);
  if (args.length === 1 && isHelp(backend)) return { text: usageOf(undefined), exitCode: 0 };
  if (args.length === 2 && known && isHelp(args[1])) return { text: usageOf(backend), exitCode: 0 };
  const help = args.find(isHelp);
  if (help !== undefined) return refused(known ? backend : undefined, known || isHelp(backend) ? `${help} asks for the usage alone: give it by itself, or right after the backend, never in a call that checks something.` : `trust-gate has no backend ${backend}.`);
  const words = [...rest];
  let format: "text" | "json" = "text";
  const formatAt = words.indexOf("--format");
  if (formatAt >= 0) {
    const value = words[formatAt + 1];
    words.splice(formatAt, 2);
    if (value === undefined) return refused(backend, "--format needs text or json.");
    if (value !== "text" && value !== "json") return refused(backend, `--format must be text or json, not ${value}.`);
    format = value;
  }
  let jsonOut: string | undefined;
  const jsonOutAt = words.indexOf("--json-out");
  if (jsonOutAt >= 0) {
    jsonOut = words[jsonOutAt + 1];
    words.splice(jsonOutAt, 2);
    if (jsonOut === undefined || jsonOut.length === 0) return refused(backend, "--json-out needs a file path.");
  }
  const emit = (result: { text: string; exitCode: number; notes?: string[]; audits?: Map<string, GateAudit>; read?: string[]; generated?: string[] }) => {
    if (format === "text" && jsonOut === undefined) return result;
    const json = JSON.stringify(buildTrustGateReceipt(backend ?? "", result), null, 2);
    if (jsonOut !== undefined) {
      const target = resolve(jsonOut);
      mkdirSync(dirname(target), { recursive: true });
      writeFileSync(target, `${json}\n`, "utf8");
    }
    return format === "json" ? { ...result, text: json } : result;
  };
  let root: string | undefined;
  const at = words.indexOf("--root");
  if (at >= 0) {
    root = words[at + 1];
    words.splice(at, 2);
    if (root === undefined) return refused(backend, "--root needs the repository's folder.");
  }
  const top = resolve(root ?? repositoryRoot());
  if (backend === "gobra") {
    const unknown = words.find(word => word.startsWith("-"));
    if (unknown !== undefined) return refused(backend, `trust-gate gobra has no option ${unknown}.`);
    if (!words.length) return refused(backend, "trust-gate gobra needs the .go or .gobra files to check.");
    const controller = signal ? undefined : new AbortController();
    const stop = () => controller?.abort();
    if (controller) {
      process.once("SIGINT", stop);
      process.once("SIGTERM", stop);
    }
    try {
      const result = await gobraTrust({ files: words.map(file => resolve(file)), root: top, signal: signal ?? controller?.signal });
      return emit({ text: result.text, exitCode: result.ok ? 0 : 1 });
    } finally {
      if (controller) {
        process.off("SIGINT", stop);
        process.off("SIGTERM", stop);
      }
    }
  }
  if (backend === "lemmascript") {
    const audit = words.indexOf("--audit");
    const program = audit >= 0 ? words[audit + 1] : auditProgram;
    if (audit >= 0) words.splice(audit, 2);
    if (program === undefined) return refused(backend, "--audit needs the audit program, PddKitAudit.lean.");
    // --audit names the program Lean's audit runs, so it must be the one this gate carries, byte for byte but for line
    // ends: a file of the unit given there, as when the program is left out before the files, would be run as the audit
    // and checked as nothing. The audit then runs the program this gate carries, never the file named, read again.
    if (audit >= 0 && !sameText(resolve(program), auditProgram)) return refused(backend, `--audit ${program} isn't the audit program this gate carries, PddKitAudit.lean, so Lean's audit would run something else: give .github/pdd-kit/PddKitAudit.lean there, or leave --audit out.`);
    const option = words.find(word => word.startsWith("--"));
    if (option !== undefined) return refused(backend, `trust-gate lemmascript has no option ${option}.`);
    if (!words.length) return refused(backend, "trust-gate lemmascript needs the .ts files to check.");
    const result = await lemmascriptTrust({ files: words.map(file => resolve(file)), root: top, auditProgram: resolve(auditProgram) });
    return emit({ text: result.text, exitCode: result.ok ? 0 : 1, notes: result.helpers, audits: result.audits });
  }
  if (backend === "pulse-c") {
    const runs: { files: string[]; specs: { file: string; out?: string }[]; out: string }[] = [];
    // A file as PAL makes it absolute: on Windows the full path, as GetFullPathName gives it, which folds `..` and reads a
    // drive-relative path; elsewhere the current folder, with one separator after it even at the root, and the word as
    // given, `..` kept, for the gate compares it with the compilation database as PAL does.
    const here = process.cwd().endsWith(sep) ? process.cwd() : `${process.cwd()}${sep}`;
    const given = (word: string) => sep === "\\" ? resolve(word) : isAbsolute(word) ? word : `${here}${word}`;
    let whole = false;
    for (let index = 0; index < words.length; index++) {
      const word = words[index]!;
      if (word === "--whole") whole = true;
      else if (word === "--run" && words[index + 1] !== undefined) runs.push({ files: [], specs: [], out: resolve(words[++index]!) });
      else if (word === "--spec" && words[index + 1] !== undefined && runs.length) runs.at(-1)!.specs.push({ file: resolve(words[++index]!) });
      else if (word === "--spec-out" && words[index + 1] !== undefined && runs.at(-1)?.specs.length) runs.at(-1)!.specs.at(-1)!.out = resolve(words[++index]!);
      else if (!word.startsWith("--") && runs.length) runs.at(-1)!.files.push(given(word));
      else if (!runs.length && !word.startsWith("--")) return refused(backend, `trust-gate pulse-c reads ${word} only after a --run <out>, which names the folder PAL writes that run's modules into.`);
      else return refused(backend, ["--run", "--spec", "--spec-out"].includes(word) ? `${word} needs a value${word === "--run" ? "" : " after a --run with its files"}.` : `trust-gate pulse-c has no option ${word}.`);
    }
    if (!runs.length) return refused(backend, "trust-gate pulse-c needs a --run <out> and the .c files of that run.");
    if (runs.some(run => !run.files.length)) return refused(backend, `--run ${runs.find(run => !run.files.length)!.out} needs the .c files PAL translates in that run.`);
    const owned = new Set(runs.flatMap(run => run.files.map(file => resolve(file))));
    const result = await palTrust({ runs: runs satisfies PalRun[], root: top, ...whole ? {} : { owned: (path: string) => owned.has(path) } });
    return emit({ text: result.text, exitCode: result.ok ? 0 : 1, read: result.read, generated: result.generated });
  }
  if (backend === "pulse-csharp") {
    const option = (name: string) => {
      const at = words.indexOf(name);
      if (at < 0) return undefined;
      const value = words[at + 1];
      words.splice(at, 2);
      return value ?? "";
    };
    const dir = option("--out");
    const palcs = option("--palcs");
    const project = option("--project");
    const unknown = words.find(word => word.startsWith("--"));
    if (unknown !== undefined) return refused(backend, `trust-gate pulse-csharp has no option ${unknown}.`);
    if (!dir || !palcs || project === "") return refused(backend, `trust-gate pulse-csharp needs ${[...!dir ? ["--out <out>"] : [], ...!palcs ? ["--palcs <pal-csharp checkout>"] : [], ...project === "" ? ["the value of --project"] : []].join(" and ")}.`);
    if (!words.length) return refused(backend, "trust-gate pulse-csharp needs the .cs files to check.");
    const result = await palcsTrust({ files: words.map(file => resolve(file)), out: resolve(dir), palcs: resolve(palcs), root: top, ...project === undefined ? {} : { project: resolve(project) } });
    return emit({ text: result.text, exitCode: result.ok ? 0 : 1 });
  }
  if (backend === "pulse-csharp-files") {
    if (words.length !== 1) return refused(backend, "trust-gate pulse-csharp-files needs one project file, <project.csproj>.");
    const files = await csharpProjectFiles(words[0]!, process.cwd());
    return emit(typeof files === "string" ? { text: files, exitCode: 1 } : { text: files.join("\n"), exitCode: 0 });
  }
  return refused(undefined, backend === undefined ? "trust-gate needs the backend to check first." : `trust-gate has no backend ${backend}.`);
}
