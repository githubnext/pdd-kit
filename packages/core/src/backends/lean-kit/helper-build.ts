/**
 * The native builds of Lean's audit and the command reader (helpers.ts), which the LemmaScript install makes once per
 * pinned toolchain and source in `<tools>/lean-helpers/<version>`, shared by every project. pdd-kit builds them in a
 * Lake package of its own, with the pinned toolchain's own `lake` by absolute path, never with a project's lakefile or
 * its plugins, and takes the folder only when each program's SHA-256 is the one `leanHelperPin` pins for the platform.
 */
import { constants } from "node:fs";
import { lstat, open, readFile, readdir, rm } from "node:fs/promises";
import { join } from "node:path";
import { fileURLToPath } from "node:url";

import { pinnedToolHome, sessionOffline, ToolInstallStop, type PinnedTool } from "../install.ts";
import { isMarkFor } from "../tool-mark.ts";
import { toolsHome } from "../tools-home.ts";
import { pinnedLeanInstalled } from "./elan.ts";
import { leanCommandsSource, leanHelperLakefile, leanHelperPin, leanHelperPlatform, leanHelperProgram, leanHelperVersion, nativeProgramProblem, type LeanHelperName } from "./helpers.ts";
import { leanToolchainPin } from "./pins.ts";

const names: readonly LeanHelperName[] = ["PddKitAudit", "PddKitCommands"];

/** The files of the Lake package the programs are built in, by name: its configuration, its toolchain, and each program's source. */
export async function leanHelperSources(): Promise<Record<string, string>> {
  return {
    "lakefile.toml": leanHelperLakefile,
    "lean-toolchain": `${leanToolchainPin.toolchain}\n`,
    "PddKitAudit.lean": await readFile(fileURLToPath(new URL("./PddKitAudit.lean", import.meta.url)), "utf8"),
    "PddKitCommands.lean": leanCommandsSource,
  };
}

/** Writes each file `process.argv[1]` holds, as JSON of names and texts, in the folder it runs in. */
const writeSources = 'const { writeFileSync } = require("node:fs"); for (const [name, text] of Object.entries(JSON.parse(process.argv[1]))) writeFileSync(name, text, { flag: "wx" });';

/** Moves each program `process.argv.slice(1)` names from Lake's build folder to `bin`, then removes what Lake left. */
const keepPrograms = [
  'const { mkdirSync, renameSync, rmSync } = require("node:fs");',
  'const { join } = require("node:path");',
  'mkdirSync("bin");',
  'for (const name of process.argv.slice(1)) renameSync(join(".lake", "build", "bin", name), join("bin", name));',
  'rmSync(".lake", { recursive: true, force: true });',
].join("\n");

/**
 * The native programs as a tool pdd-kit installs, built by `lake` with the environment `env` (the pinned toolchain's own
 * `lake` and environment, as pinnedLeanInstalled gives them): installed only when each program has its pinned SHA-256.
 */
export function leanHelperTool(lean: { lake: string; env: NodeJS.ProcessEnv }, sources: Record<string, string>): PinnedTool {
  const files = names.map(name => process.platform === "win32" ? `${name}.exe` : name);
  return {
    tool: "lean-helpers",
    version: leanHelperVersion,
    relocatable: true,
    hosts: [],
    remedy: "Lean's audit and command reader then run through Lean's interpreter, which gives the same results more slowly.",
    async installed(dir) {
      for (const name of names) if (await nativeProgramProblem(name, leanHelperProgram(dir, name), leanHelperPin.sources[name]) !== undefined) return false;
      return true;
    },
    install: () => [
      { argv: [process.execPath, "-e", writeSources, JSON.stringify(sources)] },
      { argv: [lean.lake, "build", ...names] },
      { argv: [process.execPath, "-e", keepPrograms, ...files] },
    ],
    // The install runs its commands with this over pdd-kit's own environment: what the pinned environment leaves out,
    // such as LEAN_CC, is masked, so the build sees the pinned environment alone.
    env: () => ({ ...Object.fromEntries(Object.keys(process.env).map(name => [name, undefined])), ...lean.env }),
  };
}

/** The text of the mark file `path`, read through one handle that refused a link and holds a regular file; or nothing. */
async function markText(path: string): Promise<string | undefined> {
  const handle = await open(path, constants.O_RDONLY | (constants.O_NOFOLLOW ?? 0) | (constants.O_NONBLOCK ?? 0)).catch(() => undefined);
  if (handle === undefined) return undefined;
  try {
    // Windows opens through a link: the name must hold the file itself.
    const [opened, named] = [await handle.stat({ bigint: true }), await lstat(path, { bigint: true }).catch(() => undefined)];
    if (!opened.isFile() || named === undefined || !named.isFile() || named.dev !== opened.dev || named.ino !== opened.ino) return undefined;
    return await handle.readFile("latin1");
  } catch {
    return undefined;
  } finally {
    await handle.close();
  }
}

/**
 * Removes the native programs an earlier install made for another toolchain or source: each folder beside the current
 * one under `<tools>/lean-helpers` that holds PDD Kit's mark for it, as a regular file, never through a link. Anything
 * else there stays.
 */
export async function removeOtherLeanHelperBuilds(): Promise<void> {
  const home = join(toolsHome(), "lean-helpers");
  for (const entry of await readdir(home, { withFileTypes: true }).catch(() => [])) {
    if (!entry.isDirectory() || entry.name === leanHelperVersion || !/^[0-9]+\.[0-9]+\.[0-9]+-[0-9a-f]{16}$/.test(entry.name)) continue;
    const mark = await markText(join(home, entry.name, ".pdd-kit-tool.json"));
    if (mark !== undefined && isMarkFor(mark, "lean-helpers", entry.name)) await rm(join(home, entry.name), { recursive: true, force: true }).catch(() => undefined);
  }
}

/**
 * Builds the native programs for this platform when pdd-kit pins them for it and they aren't installed yet, then removes
 * those an earlier install left for another toolchain or source. Returns why they weren't built, when an install was
 * due and didn't happen: Lean's audit and command reader then run through Lean's interpreter. On a platform with no
 * pin, or in an offline session, which builds nothing new, it does nothing.
 */
export async function installLeanHelpers(signal: AbortSignal): Promise<string | undefined> {
  if (leanHelperPin.binaries[leanHelperPlatform()] === undefined) return undefined;
  if (sessionOffline(process.env)) return undefined;
  const lean = await pinnedLeanInstalled();
  if ("problem" in lean) return `pdd-kit didn't build the native Lean audit and command reader: ${lean.problem}`;
  const tool = leanHelperTool(lean, await leanHelperSources());
  try {
    await pinnedToolHome(tool, signal);
  } catch (error) {
    if (signal.aborted || !(error instanceof ToolInstallStop)) throw error;
    return `pdd-kit didn't build the native Lean audit and command reader, so they run through Lean's interpreter: ${error.message}`;
  }
  await removeOtherLeanHelperBuilds();
  return undefined;
}
