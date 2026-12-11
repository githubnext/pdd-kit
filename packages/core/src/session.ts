import { existsSync } from "node:fs";
import { homedir } from "node:os";
import { dirname, isAbsolute, join, relative, resolve } from "node:path";
import { fileURLToPath } from "node:url";

import { lscPackage } from "./backends/lemmascript/lsc-package.ts";
import { lscPin } from "./backends/lemmascript/pins.ts";
import { userPinnedVerus } from "./backends/verus/bundle.ts";
import { leavesFolder } from "./leaves-folder.ts";
import { realPathAsStored } from "./workflows/lib/repository-paths.ts";
import { powershellPathLine, powershellQuote, shPathLine, shQuote } from "./shell-words.ts";

/**
 * The folder of the `pdd-kit` command: `pdd-kit` for sh and Git Bash, `pdd-kit.ps1` for PowerShell, `pdd-kit.cmd` for
 * cmd, each running `pdd-kit.mjs` beside it. An agent puts it first on its shell's PATH so the skills' `pdd-kit tool …`
 * commands run this PDD Kit.
 */
export const pddKitBinDirectory = fileURLToPath(new URL("../bin", import.meta.url));

/**
 * The folder of PDD Kit's `lsc` launchers, which a session puts on PATH for the skills' bare `lsc`: `lsc` for sh and Git
 * Bash, `lsc.ps1` for PowerShell, `lsc.cmd` for cmd, each running `lsc.mjs` beside it, which runs the pinned lsc's
 * checked entry (`lscLaunch`). It holds nothing else, and never the lemmascript install's own `node_modules/.bin`.
 */
export const pinnedLscDirectory = fileURLToPath(new URL("../bin/pinned-lsc", import.meta.url));

/** The variable a session sets to the real path of the lemmascript folder `pinnedLsc` took, which `lscLaunch` holds the tools folder to. */
export const lscHomeVariable = "PDD_KIT_LSC_HOME";

/** What an agent's shell needs to run PDD Kit's commands: folders to put first on its PATH, in order, and variables to set. */
export interface SessionEnvironment {
  pathPrepend: string[];
  env: Record<string, string>;
  /** Why a pinned tool that is in pdd-kit's tools folder isn't on PATH, one plain line each. */
  notes?: string[];
}

export interface SessionEnvironmentOptions {
  /** The session's folder. Nothing of it goes on PATH: a repository can hold programs under any name. */
  cwd: string;
  env?: NodeJS.ProcessEnv;
  home?: string;
}

/** Whether `path` is `folder` or below it, both real paths, by the folder rule (`leavesFolder`). */
function within(folder: string, path: string): boolean {
  const rel = relative(folder, path);
  return rel === "" || !leavesFolder(rel);
}

/** `path` followed through every link, or undefined when it can't be. */
function realOrUndefined(path: string): string | undefined {
  try {
    return realPathAsStored(path);
  } catch {
    return undefined;
  }
}

/** The top of the Git checkout `folder` is in: the nearest folder from it up that holds a `.git`, or undefined. */
function checkoutTop(folder: string): string | undefined {
  for (let at = folder; ; at = dirname(at)) {
    if (existsSync(join(at, ".git"))) return at;
    if (dirname(at) === at) return undefined;
  }
}

/**
 * The pinned lsc that pdd-kit installed in its tools folder, when a shell in `cwd` may run it: `entry`, the file
 * `lscPackage` checked, and `home`, the real path of its `lemmascript/<version>` folder. The tools folder is
 * PDD_KIT_TOOLS_HOME, which must be an absolute path, else `.pdd-kit/tools` in `home`. The lemmascript folder's real path
 * stays inside the tools folder's, and neither is in `cwd` or the Git checkout it is in, so a repository's files never
 * run as lsc; a folder that is `home` or holds it, such as a shell started there, is no repository's. Else `problem` says
 * why; undefined when the tools folder holds no lemmascript, as a person who doesn't use LemmaScript has no reason to
 * hear about it.
 */
export function pinnedLsc(env: NodeJS.ProcessEnv, cwd: string, home: string = homedir()): { entry: string; home: string } | { problem: string } | undefined {
  const given = env.PDD_KIT_TOOLS_HOME?.trim();
  const tools = given || join(home, ".pdd-kit", "tools");
  if (!existsSync(join(resolve(cwd, tools), "lemmascript"))) return undefined;
  if (!isAbsolute(tools)) return { problem: `${given ? "PDD_KIT_TOOLS_HOME" : "the home folder"} is ${given || home}, a relative path, which names another folder in each folder a command runs in. Set it to an absolute path` };
  const folder = join(tools, "lemmascript", lscPin.version);
  let entry: string;
  try {
    entry = lscPackage(lscPin.version, folder).entry;
  } catch (error) {
    return { problem: error instanceof Error ? error.message : String(error) };
  }
  const realTools = realOrUndefined(tools);
  const realLsc = realOrUndefined(folder);
  if (realTools === undefined || realLsc === undefined) return { problem: `${folder} can't be followed to the file it names` };
  if (realLsc === realTools || !within(realTools, realLsc)) return { problem: `${folder} leads to ${realLsc}, outside the tools folder ${realTools}` };
  const realHome = realOrUndefined(home) ?? resolve(home);
  const realCwd = realOrUndefined(cwd) ?? resolve(cwd);
  const top = checkoutTop(realCwd);
  for (const project of [realCwd, ...top === undefined ? [] : [top]]) {
    if (within(project, realHome)) continue;
    if (within(project, realTools) || within(project, realLsc)) return { problem: `the tools folder ${realTools} is inside ${project}, ${project === realCwd ? "the folder lsc would run in" : "the Git checkout of the folder lsc would run in"}, and a repository's files never run as lsc. Set PDD_KIT_TOOLS_HOME to a folder outside it` };
  }
  return { entry, home: realLsc };
}

/**
 * What PDD Kit's `lsc` launcher runs in `cwd`: the pinned lsc's checked entry, when `pinnedLsc` takes it now and it is
 * the one this session's `pdd-kit tool env` took, whose folder it set in PDD_KIT_LSC_HOME. Else `problem`, one line:
 * a session whose tools folder changed since, or that never loaded tool env's lines, runs no lsc, never another one.
 */
export function lscLaunch(env: NodeJS.ProcessEnv, cwd: string, home: string = homedir()): { entry: string } | { problem: string } {
  const accepted = env[lscHomeVariable];
  if (!accepted) return { problem: `${lscHomeVariable} isn't set, so this shell didn't load pdd-kit tool env's lines, which name the lsc a session runs. Load them, then run lsc again` };
  const found = pinnedLsc(env, cwd, home);
  if (found === undefined) return { problem: `pdd-kit's tools folder holds no lemmascript now. Install lemmascript ${lscPin.version} there with the command PDD Kit's LemmaScript knowledge prints, then load pdd-kit tool env's lines again` };
  if ("problem" in found) return found;
  if (found.home !== accepted) return { problem: `this session's lsc is the one in ${accepted}, but the tools folder now leads to ${found.home}. Load pdd-kit tool env's lines again` };
  return { entry: found.entry };
}

/**
 * The environment an agent session gives its shell: the pinned Verus first when it is installed where only the person
 * writes (pdd-kit's tools folder or `~/.local/verus`; its release bundle holds `verus`, `cargo-verus` and Z3, and the
 * skills run `cargo verus verify` and `verus` directly), with its Z3 named in VERUS_Z3_PATH unless that is set already,
 * so a crate nothing changed in stays fresh between runs; then PDD Kit's `lsc` launchers (`pinnedLscDirectory`), when
 * `pinnedLsc` takes the pinned lsc for the session's folder, with that lsc's folder in PDD_KIT_LSC_HOME, since the skills
 * run `lsc` by name too; then the `pdd-kit` command. It only looks: it installs nothing (pdd-setup does), and never takes
 * a program from the session's folder.
 */
export async function sessionEnvironment({ cwd, env = process.env, home = homedir() }: SessionEnvironmentOptions): Promise<SessionEnvironment> {
  const pathPrepend: string[] = [];
  const variables: Record<string, string> = {};
  const notes: string[] = [];
  const verus = userPinnedVerus(env, home);
  if (verus !== undefined) {
    pathPrepend.push(verus);
    const z3 = join(verus, process.platform === "win32" ? "z3.exe" : "z3");
    if (!env.VERUS_Z3_PATH && existsSync(z3)) variables.VERUS_Z3_PATH = z3;
  }
  const lsc = pinnedLsc(env, cwd, home);
  if (lsc !== undefined && "entry" in lsc) {
    pathPrepend.push(pinnedLscDirectory);
    variables[lscHomeVariable] = lsc.home;
  }
  if (lsc !== undefined && "problem" in lsc) notes.push(`pdd-kit tool env leaves lsc off PATH: ${lsc.problem}`);
  pathPrepend.push(pddKitBinDirectory);
  return { pathPrepend, env: variables, ...notes.length ? { notes } : {} };
}

/** The shells `pdd-kit tool env` writes for. */
export const environmentShells = ["sh", "powershell"] as const;
export type EnvironmentShell = (typeof environmentShells)[number];

/**
 * `environment` as lines `shell` runs to set it: for sh, `export` lines a POSIX shell, bash or zsh sources (and an
 * agent's session-start environment file takes); for PowerShell, `$env:` assignments. Every value is quoted, so a path
 * with spaces or quotes stays one value, and PATH keeps what it had after the new folders.
 */
export function formatSessionEnvironment({ pathPrepend, env }: SessionEnvironment, shell: EnvironmentShell): string {
  const lines: string[] = [];
  if (shell === "sh") {
    if (pathPrepend.length) lines.push(shPathLine(pathPrepend));
    for (const [name, value] of Object.entries(env)) lines.push(`export ${name}=${shQuote(value)}`);
  } else {
    if (pathPrepend.length) lines.push(powershellPathLine(pathPrepend));
    for (const [name, value] of Object.entries(env)) lines.push(`$env:${name} = ${powershellQuote(value)}`);
  }
  return lines.map(line => `${line}\n`).join("");
}

/** The read-only MCP server of programming-language research papers the skills search (titles, abstracts, citations). */
export const pldbServer = {
  name: "pldb",
  url: "https://pldb.kirancodes.me/mcp",
  description: "Search titles, abstracts and citations of programming-languages research papers (POPL, PLDI, ICFP, OOPSLA, CAV, ITP, CPP and more, 1973 to today); read-only, no sign-in",
} as const;
