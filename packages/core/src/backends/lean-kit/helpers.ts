/**
 * The two Lean programs pdd-kit runs on a built project: Lean's audit (PddKitAudit.lean) and the command reader of the
 * refuted-SPOT check (commands-program.ts). Each runs as a native program when one built from exactly its source is
 * installed, and through Lean's interpreter (`lean --run`) otherwise. Which one runs is settled before anything runs:
 * whatever the program then prints or exits with is the answer, and nothing runs again another way.
 *
 * A native program is used only when its bytes have the SHA-256 that `leanHelperPin` pins in this file for this
 * platform. Lean ships its own compiler, linker and C library, and its build names no folder in what it writes, so the
 * same source, Lake configuration and toolchain build the same bytes on every machine of a platform:
 * `node packages/core/scripts/lean-helpers.ts pins` builds them and prints the pins. So a program left in the tools folder
 * by an older pdd-kit, another toolchain, an unfinished build or any other hand is never run. A platform with no pin
 * runs both through the interpreter.
 *
 * It imports only Node's own modules and pdd-kit modules that do, since the committed trust gate carries it.
 */
import { createHash } from "node:crypto";
import { constants } from "node:fs";
import { access, lstat, open, readFile, stat } from "node:fs/promises";
import { join, resolve } from "node:path";

import { toolsHome } from "../tools-home.ts";
import { printedPath } from "../../workflows/lib/printed-path.ts";
import { leanCommandsProgram } from "./commands-program.ts";
import { helperAttempts } from "./helper-rules.ts";
import { leanToolchainPin } from "./pins.ts";

export type LeanHelperName = "PddKitAudit" | "PddKitCommands";

/** The Lake package's configuration pdd-kit builds both programs with, in a folder of its own: never a project's. */
export const leanHelperLakefile = [
  'name = "pdd_kit_lean_helpers"',
  "",
  "[[lean_exe]]",
  'name = "PddKitAudit"',
  'root = "PddKitAudit"',
  "supportInterpreter = true",
  "",
  "[[lean_exe]]",
  'name = "PddKitCommands"',
  'root = "PddKitCommands"',
  "supportInterpreter = true",
  "",
].join("\n");

/** The text of the command reader's source, as both ways of running it read it. */
export const leanCommandsSource = leanCommandsProgram.join("\n");

/**
 * What the native programs are built from, and the SHA-256 of each program a build of them gives on each platform
 * pdd-kit pins one for. `sources` holds the SHA-256 of the Lake configuration and of each program's source; a test
 * fails when they differ from the files, so a change to either comes with new pins.
 */
export const leanHelperPin = {
  toolchain: leanToolchainPin.toolchain,
  sources: {
    lakefile: "11d4a7951542ff521e499e247322c96eec892f288aef078a257944497aa25f89",
    PddKitAudit: "873e605f041e1219fd47d92454c2a7f527d1d8c9884183652bc9e613ca8850c8",
    PddKitCommands: "e8c4405ce391a2e7e1510e011142eeec7643eb14a364b0a0738bb1bd64a59fe4",
  },
  binaries: {
    "linux-x64": {
      PddKitAudit: "4a0e10263ffcdb08a9576009a0c8a35662d42b5651fc87d0f73d4351f4d1bea9",
      PddKitCommands: "79fd4ef61c152cda33bbfba3148a7bd70e9735a9301185ed8ca517feb70980a0",
    },
  } as Readonly<Partial<Record<string, Readonly<Record<LeanHelperName, string>>>>>,
} as const;

const sha256 = (bytes: string | Uint8Array) => createHash("sha256").update(bytes).digest("hex");

/**
 * The version pdd-kit installs the native programs under, `<tools>/lean-helpers/<version>`: the pinned Lean's version
 * and the start of a SHA-256 of the pinned sources, so each toolchain and each change of the sources has a folder of its own.
 */
export const leanHelperVersion = `${leanToolchainPin.version}-${sha256(JSON.stringify([leanHelperPin.toolchain, leanHelperPin.sources])).slice(0, 16)}`;

/**
 * The folder the native programs are installed in, under the tools folder `env` names, as an absolute path: Lake runs
 * a program in the unit's own package, so a relative tools folder would name another file there than the one hashed.
 */
export const leanHelperFolder = (env: NodeJS.ProcessEnv = process.env) => resolve(toolsHome(env), "lean-helpers", leanHelperVersion);

/** The platform's key in `leanHelperPin.binaries`, as Node names it: `linux-x64`, `darwin-arm64`, `win32-x64`. */
export const leanHelperPlatform = (platform: NodeJS.Platform = process.platform, arch: string = process.arch) => `${platform}-${arch}`;

/** Where the native program `name` is installed in `folder`. */
export const leanHelperProgram = (folder: string, name: LeanHelperName) => join(folder, "bin", process.platform === "win32" ? `${name}.exe` : name);

/**
 * The SHA-256 of the native program at `path`, read whole: a regular file reached by that name with no link, that
 * this system can run, unchanged while it was read and still the file the name leads to. Or why there is none.
 */
export async function nativeProgramDigest(path: string): Promise<{ digest: string } | { problem: string }> {
  const shown = printedPath(path);
  let handle;
  try {
    handle = await open(path, constants.O_RDONLY | (constants.O_NOFOLLOW ?? 0) | (constants.O_NONBLOCK ?? 0));
  } catch (error) {
    return { problem: (error as NodeJS.ErrnoException).code === "ENOENT" ? `no native build is installed at ${shown}` : `${shown} can't be read: ${(error as Error).message}` };
  }
  try {
    const opened = await handle.stat({ bigint: true });
    if (!opened.isFile()) return { problem: `${shown} isn't a regular file` };
    if (process.platform !== "win32" && !await access(path, constants.X_OK).then(() => true, () => false)) return { problem: `${shown} isn't executable` };
    const hash = createHash("sha256");
    const buffer = Buffer.alloc(1 << 22);
    for (let read = 1; read > 0;) {
      read = (await handle.read(buffer, 0, buffer.length, null)).bytesRead;
      hash.update(buffer.subarray(0, read));
    }
    // The program that runs is the file that was read: the name, no link (which Windows opens through), still holds it, unchanged.
    const named = await lstat(path, { bigint: true }).catch(() => undefined);
    const still = await handle.stat({ bigint: true });
    if (named?.isSymbolicLink()) return { problem: `${shown} is a link, not the program pdd-kit built` };
    if (named === undefined || !named.isFile() || named.dev !== opened.dev || named.ino !== opened.ino || still.size !== opened.size || still.mtimeNs !== opened.mtimeNs || still.ctimeNs !== opened.ctimeNs) return { problem: `${shown} changed while it was read` };
    return { digest: hash.digest("hex") };
  } catch (error) {
    return { problem: `${shown} can't be read: ${(error as Error).message}` };
  } finally {
    await handle.close();
  }
}

/**
 * Why the native program `name` at `path` doesn't run in place of `lean --run` of the source whose SHA-256 is
 * `source`, which the problem calls `shown`, on this platform, as helper-rules.ts's `helperAttempts` decides from the
 * pins; or nothing when it does. `readDigest` reads the program's SHA-256, only once the pins could let it run.
 */
export async function nativeProgramProblem(name: LeanHelperName, path: string, source: string, shown = "its source", readDigest = nativeProgramDigest): Promise<string | undefined> {
  const platform = leanHelperPlatform();
  const pinned = leanHelperPin.binaries[platform]?.[name] ?? "";
  const read = pinned === "" || source !== leanHelperPin.sources[name] ? undefined : await readDigest(path);
  const digest = read !== undefined && "digest" in read ? read.digest : "";
  if (helperAttempts(pinned, digest, source, leanHelperPin.sources[name])[0] === "native") return undefined;
  if (pinned === "") return `pdd-kit pins no native build of it for ${platform}`;
  if (source !== leanHelperPin.sources[name]) return `${shown} isn't the source pdd-kit's native build of it is made from`;
  const why = read !== undefined && "problem" in read ? read.problem : `${printedPath(path)} has SHA-256 ${digest}, not the ${pinned} pdd-kit pins for it`;
  return `${why}: pdd-kit tool lemmascript install builds it`;
}

/** How one of the programs runs: the command, and a line saying whether it runs natively or why not. */
export type LeanHelperCommand = { argv: string[]; native: boolean; note: string };

/**
 * The commands that run the two programs during one run of a gate or report, under the tools folder `env` names. Each
 * native program's bytes are read and checked against its pin at most once in that run: again only when its file was
 * replaced or written since. Make one for each run, never one for the life of a process.
 */
export function leanHelpers(env: NodeJS.ProcessEnv = process.env) {
  /** Each native program's SHA-256 as this run read it, by its path and what the system says of its file. */
  const digests = new Map<string, ReturnType<typeof nativeProgramDigest>>();
  const readDigest = async (path: string) => {
    const current = await stat(path, { bigint: true }).catch(() => undefined);
    const key = [path, ...current === undefined ? [] : [current.dev, current.ino, current.size, current.mtimeNs, current.ctimeNs]].join("\0");
    let read = digests.get(key);
    if (read === undefined) {
      read = nativeProgramDigest(path);
      digests.set(key, read);
    }
    return read;
  };
  const folder = leanHelperFolder(env);
  const notes = new Set<string>();
  /** Why `name` can't run natively with `source`, its source as the interpreter would read it, or nothing when it can. */
  const nativeProblem = async (name: LeanHelperName, source: string): Promise<{ program: string } | { problem: string }> => {
    const text = await readFile(source).catch(() => undefined);
    const digest = text === undefined ? "" : sha256(text);
    const program = leanHelperProgram(folder, name);
    const problem = await nativeProgramProblem(name, program, digest, printedPath(source), readDigest);
    return problem === undefined ? { program } : { problem };
  };
  return {
    /**
     * The command that runs the program `name` in a Lake package, with the pinned toolchain's own `lake` and `lean`, on
     * `args`: `lake env <native program> <args>` when it can run natively, else `lake env lean --run <source> <args>`,
     * where `source` is its Lean source, which the native program must have been built from.
     */
    async command(name: LeanHelperName, lean: { lake: string; lean: string }, source: string, args: readonly string[]): Promise<LeanHelperCommand> {
      const native = await nativeProblem(name, source);
      const made = "program" in native
        ? { argv: [lean.lake, "env", native.program, ...args], native: true, note: `${name} ran natively: ${printedPath(native.program)}, its SHA-256 the one pdd-kit pins` }
        : { argv: [lean.lake, "env", lean.lean, "--run", source, ...args], native: false, note: `${name} ran through Lean's interpreter: ${native.problem}` };
      notes.add(made.note);
      return made;
    },
    /** What each program that ran in this run ran as, one line each. */
    notes: () => [...notes],
  };
}

export type LeanHelpers = ReturnType<typeof leanHelpers>;
