/**
 * `pdd-kit update`: installs the latest stable release over the installer's copy of PDD Kit, with that copy's own
 * installer, so the update checks the release's SHA-256 sums and provenance, and replaces the copy only once the new one
 * loads, as a fresh install does. The installer then runs pdd-kit setup again, for the agents setup last set up.
 */
import { closeSync, existsSync, openSync, readFileSync } from "node:fs";
import { homedir } from "node:os";
import { join, resolve } from "node:path";
import { fileURLToPath } from "node:url";

import type { ToolHelp } from "./backends/tool-help.ts";
import { resolveProgram, spawnProgram } from "./program-launch.ts";
import { compareVersions, latestStableRelease, pddKitVersion } from "./update-check.ts";

export const updateHelp: ToolHelp = {
  summary: "Updates PDD Kit to its latest stable release, then sets up your coding agents again.",
  usage: "pdd-kit update",
  details: [
    "It asks GitHub for PDD Kit's latest stable release, never a prerelease, and compares its version with this one by number. When this one is as new, it says so and changes nothing; it never installs an older release.",
    "Otherwise it runs the installer that came with this PDD Kit (scripts/install.sh, or install.ps1 on Windows) for that release. The installer checks the release's SHA-256 sums and build provenance, unpacks it beside this copy, and replaces this copy only once the new one's native module loads, so a failed update leaves PDD Kit as it was. It then runs pdd-kit setup, for the agents named in the last pdd-kit setup --agents, else for every agent it finds, and says which agents to restart or reload. Your settings, projects and their progress records stay as they are.",
    "A PDD Kit run from a source checkout isn't the installer's copy, so it isn't replaced: update the checkout with git instead.",
    "Agents show a notice when a newer stable release is out; PDD_KIT_NO_UPDATE_CHECK=1 or PDD_KIT_OFFLINE=1 turns that off.",
  ],
  options: [],
  exitCodes: [
    { term: "0", description: "PDD Kit is up to date, or it was updated and set up again." },
    { term: "1", description: "The latest release couldn't be looked up, this PDD Kit runs from a source checkout, or the installer or setup failed." },
    { term: "2", description: "An argument or option wasn't recognized." },
  ],
  example: "pdd-kit update",
  expectedOutput: "Updating PDD Kit from 0.0.8 to 0.0.9.\n…\nPDD Kit 0.0.9 is set up for Claude Code. Restart Claude Code.",
};

type Io = { out(text: string): void; err(text: string): void };

export interface UpdateCall {
  env?: NodeJS.ProcessEnv;
  platform?: NodeJS.Platform;
  /** This PDD Kit's version and folder: its own unless a test names others. */
  installed?: string;
  app?: string;
  latest?: () => Promise<string>;
  /** Runs the installer and resolves with its exit code; spawns it, with stdin from `stdin`, unless a test names another. */
  run?: (program: string, args: string[], options: { stdin?: string; env: NodeJS.ProcessEnv }) => Promise<number>;
}

/** PDD Kit's folder: this file sits at packages/core/src in it. */
const pddKitFolder = resolve(fileURLToPath(new URL("../../..", import.meta.url)));

/** The installer's mark in its copy of PDD Kit, which a source checkout lacks. */
const releaseMark = ".pdd-kit-installer";

/** The agents the last pdd-kit setup --agents named, from setup's record, or undefined when it named none. */
function setUpAgents(env: NodeJS.ProcessEnv, platform: NodeJS.Platform): string[] | undefined {
  const home = (platform === "win32" ? env.USERPROFILE : env.HOME) || homedir();
  try {
    const { agents } = JSON.parse(readFileSync(join(home, ".pdd-kit", "setup.json"), "utf8")) as { agents?: unknown };
    return Array.isArray(agents) && agents.length > 0 && agents.every(id => typeof id === "string" && /^[a-z-]+$/.test(id)) ? agents : undefined;
  } catch {
    return undefined;
  }
}

function spawnInstaller(program: string, args: string[], options: { stdin?: string; env: NodeJS.ProcessEnv }): Promise<number> {
  const resolved = resolveProgram(program, options.env);
  if (resolved === undefined) return Promise.reject(new Error(`${program} isn't in any absolute folder of PATH`));
  const input = options.stdin === undefined ? "ignore" : openSync(options.stdin, "r");
  return new Promise((done, fail) => {
    const child = spawnProgram(resolved, args, { stdio: [input, "inherit", "inherit"], env: options.env });
    if (typeof input === "number") closeSync(input);
    child.on("error", fail);
    child.on("close", code => done(code ?? 1));
  });
}

/** Updates PDD Kit as updateHelp says; resolves with the exit code. */
export async function runUpdate(io: Io, call: UpdateCall = {}): Promise<number> {
  const env = call.env ?? process.env;
  const platform = call.platform ?? process.platform;
  const installed = call.installed ?? pddKitVersion;
  const app = call.app ?? pddKitFolder;
  if (installed === "0.0.0" || !existsSync(join(app, releaseMark))) {
    io.err(`This PDD Kit runs from a source checkout in ${app}, which pdd-kit update doesn't replace. To update it, run git pull in that folder, then npm ci and pdd-kit setup.\n`);
    return 1;
  }
  let latest: string;
  try {
    latest = await (call.latest ?? latestStableRelease)();
  } catch (error) {
    io.err(`Couldn't look up PDD Kit's latest release, so nothing changed: ${(error as Error).message}\n`);
    return 1;
  }
  const order = compareVersions(latest, installed);
  if (order === undefined) {
    io.err(`Couldn't compare PDD Kit ${installed} with the latest release, ${latest}, so nothing changed.\n`);
    return 1;
  }
  if (order === 0) {
    io.out(`PDD Kit ${installed} is the latest stable release. Nothing to update.\n`);
    return 0;
  }
  if (order < 0) {
    io.out(`PDD Kit ${installed} is newer than the latest stable release, ${latest}, so nothing changed.\n`);
    return 0;
  }
  io.out(`Updating PDD Kit from ${installed} to ${latest}.\n`);
  const agents = setUpAgents(env, platform);
  const run = call.run ?? spawnInstaller;
  let status: number;
  try {
    if (platform === "win32") {
      // The installer's path reaches PowerShell as data, in the environment, never as command text.
      const script = `& ([scriptblock]::Create((Get-Content -Raw -LiteralPath $env:PDD_KIT_INSTALLER))) -Version '${latest}'${agents ? ` -Agents ${agents.join(",")}` : ""}`;
      status = await run("powershell", ["-NoProfile", "-ExecutionPolicy", "Bypass", "-Command", script], { env: { ...env, PDD_KIT_INSTALLER: join(app, "scripts", "install.ps1") } });
    } else {
      // On stdin, as `curl … | bash` runs it: run as a file from the app's folder, install.sh would take that folder for a
      // checkout and install it in place.
      status = await run("bash", ["--norc", "--noprofile", "-s", "--", "--version", latest, ...agents ? ["--agents", agents.join(",")] : []], { stdin: join(app, "scripts", "install.sh"), env });
    }
  } catch (error) {
    io.err(`Couldn't start PDD Kit's installer, so nothing changed: ${(error as Error).message}\n`);
    return 1;
  }
  if (status !== 0) {
    io.err(`PDD Kit's installer stopped (exit code ${status}); the output above says why. Unless it says that it replaced PDD Kit, ${installed} is still installed and works as before.\n`);
    return 1;
  }
  io.out(`Updated PDD Kit from ${installed} to ${latest}.\n`);
  return 0;
}
