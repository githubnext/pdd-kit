/**
 * `lsc gen --backend=lean` run through any runner of the pinned lsc, and what it printed: what the backend's resolution,
 * its report and the trust gate all read from it. It imports only Node's own modules and pdd-kit's plain ones, so the
 * trust gate, one file, carries it.
 */
import { readdir, readFile, rm, writeFile } from "node:fs/promises";
import { dirname, isAbsolute, join, resolve } from "node:path";

import { markedTexts, reasonOf } from "./drift-rules.ts";

/** One run of the pinned lsc: whether it succeeded, what it printed, and why it failed in lsc's own words, empty when it succeeded. */
export type LscOutcome = { ok: boolean; stdout: string; stderr: string; why: string };

/** Runs the pinned lsc with `args`, in the folder the caller chose. */
export type LscRunner = (args: readonly string[]) => Promise<LscOutcome>;

/** `lsc`'s own message for a failed run: the `ERROR:` lines it printed, which are what a refused construct says. */
export function lscReason(stderr: string, stdout: string, fallback: string): string {
  return reasonOf(markedTexts(`${stderr}\n${stdout}`.split("\n"), "ERROR:"), fallback);
}

/** The text of each `WARNING:` line in what `lsc` printed. lsc prints its soundness warnings, such as `===` on non-primitive operands, to standard error and still exits 0. */
export function lscWarnings(stderr: string, stdout: string): string[] {
  return markedTexts(`${stderr}\n${stdout}`.split("\n"), "WARNING:");
}

export type Generated = {
  /** `lsc gen --backend=lean` failed: its message, which is what a refused construct says. */
  refused?: string;
  /** The files `gen` wrote, by absolute path, as it wrote them. */
  files: Map<string, string>;
  /** What each of those files held before, by absolute path; absent for a file `gen` created. */
  before: Map<string, string>;
  /** The `WARNING:` lines `gen` printed. */
  warnings: string[];
};

/** The `*.lean` files beside `file` and what each holds, by absolute path. */
async function leanBeside(file: string): Promise<Map<string, string>> {
  const dir = dirname(file);
  const found = new Map<string, string>();
  for (const entry of await readdir(dir, { withFileTypes: true }).catch(() => [])) {
    if (entry.isFile() && entry.name.endsWith(".lean")) found.set(join(dir, entry.name), await readFile(join(dir, entry.name), "utf8"));
  }
  return found;
}

/**
 * Runs `lsc gen --backend=lean` on the TypeScript file `file` with `lsc`, which runs in `cwd`, reads what it generated
 * (the `Generated:` lines name each file) and puts the tree back as it was: a file `gen` created is removed and one it
 * rewrote gets its old content back, so a probe, a drift check or the trust gate never changes the project. `lsc` writes
 * beside the source, in place, and takes its imports from there, which a scratch copy would lose.
 */
export async function generateWith(lsc: LscRunner, file: string, cwd: string): Promise<Generated> {
  const before = await leanBeside(file);
  const run = await lsc(["gen", "--backend=lean", file]);
  const named = [...run.stdout.matchAll(/^Generated: (.+)$/gm)].map(match => resolve(cwd, match[1]!.trim()));
  const files = new Map<string, string>();
  try {
    for (const path of named) {
      if (!isAbsolute(path)) continue;
      files.set(path, await readFile(path, "utf8").catch(() => ""));
    }
  } finally {
    for (const path of named) {
      const original = before.get(path);
      if (original === undefined) await rm(path, { force: true });
      else await writeFile(path, original);
    }
  }
  return { ...run.ok ? {} : { refused: run.why }, files, before, warnings: lscWarnings(run.stderr, run.stdout) };
}
