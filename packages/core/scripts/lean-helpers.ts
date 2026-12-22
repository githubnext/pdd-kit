import { createHash } from "node:crypto";
import { mkdir, mkdtemp, readFile, rename, rm } from "node:fs/promises";
import { tmpdir } from "node:os";
import { dirname, join } from "node:path";

import { pinnedLeanInstalled } from "../src/backends/lean-kit/elan.ts";
import { leanHelperSources, leanHelperTool } from "../src/backends/lean-kit/helper-build.ts";
import { leanHelperFolder, leanHelperPlatform, leanHelperProgram, nativeProgramProblem } from "../src/backends/lean-kit/helpers.ts";
import { printedPath, printedTail } from "../src/workflows/lib/printed-path.ts";
import { processFailure, runProcess } from "../src/workflows/lib/processes.ts";

const usage = `Builds Lean's audit and the command reader natively, as pdd-kit tool lemmascript install builds them.

Usage:
  node packages/core/scripts/lean-helpers.ts pins      builds them in a new folder and prints what leanHelperPin in
                                                       src/backends/lean-kit/helpers.ts pins for this platform: the
                                                       SHA-256 of the Lake configuration, of each program's source,
                                                       and of each program built. Run it after a change to either
                                                       program or to the pinned Lean, on each platform you pin.
  node packages/core/scripts/lean-helpers.ts install   builds them into the tools folder, where the trust gate runs
                                                       them, for CI's proof job, which builds no native module: it
                                                       takes no install lock and writes no mark, so pdd-kit tool
                                                       lemmascript install is the way on a person's machine. It
                                                       exits 1 unless both are there with their pinned SHA-256.`;

const sha256 = (bytes: string | Uint8Array) => createHash("sha256").update(bytes).digest("hex");
const mode = process.argv[2];
if (process.argv.length !== 3 || (mode !== "pins" && mode !== "install")) {
  console.error(usage);
  process.exit(2);
}
const signal = AbortSignal.timeout(30 * 60_000);

/** Builds both programs in `dir`, as the install does, with the pinned Lean, or throws why it couldn't. */
async function build(dir: string, sources: Record<string, string>): Promise<void> {
  const lean = await pinnedLeanInstalled();
  if ("problem" in lean) throw new Error(lean.problem);
  const tool = leanHelperTool(lean, sources);
  for (const command of tool.install(dir)) {
    const result = await runProcess(command.argv, { cwd: dir, signal, env: { ...process.env, ...tool.env?.(dir) } });
    const failure = processFailure(result);
    if (failure !== undefined) throw new Error(`${command.argv.slice(0, 3).join(" ")} ${failure}\n${printedTail(`${result.stdout}${result.stderr}`)}`);
  }
}

/** Why the programs in `folder` aren't the pinned builds of `sources`, one line each; none when they are. */
async function unpinned(folder: string, sources: Record<string, string>): Promise<string[]> {
  const left: string[] = [];
  for (const [name, file] of [["PddKitAudit", "PddKitAudit.lean"], ["PddKitCommands", "PddKitCommands.lean"]] as const) {
    const why = await nativeProgramProblem(name, leanHelperProgram(folder, name), sha256(sources[file]!));
    if (why !== undefined) left.push(`${name}: ${why}`);
  }
  return left;
}

if (mode === "install") {
  const start = performance.now();
  const sources = await leanHelperSources();
  const folder = leanHelperFolder();
  if ((await unpinned(folder, sources)).length) {
    // Built beside its place and renamed into it whole, so the gate never finds half a build.
    await mkdir(dirname(folder), { recursive: true });
    const staging = await mkdtemp(`${folder}.building-`);
    try {
      await build(staging, sources);
      const left = await unpinned(staging, sources);
      if (left.length) throw new Error(left.join("\n"));
      // A folder already there that holds no pinned build is renamed aside whole first; one another install published
      // meanwhile with the pinned build is kept.
      const aside = `${staging}.replaced`;
      if (await rename(folder, aside).then(() => true, (error: NodeJS.ErrnoException) => { if (error.code === "ENOENT") return false; throw error; })) await rm(aside, { recursive: true, force: true });
      await rename(staging, folder).catch(async error => { if ((await unpinned(folder, sources)).length) throw error; });
    } catch (error) {
      console.error(printedTail((error as Error).message));
      process.exitCode = 1;
    } finally {
      await rm(staging, { recursive: true, force: true });
    }
  }
  const left = process.exitCode ? [] : await unpinned(folder, sources);
  if (left.length) {
    console.error(printedTail(left.join("\n")));
    process.exitCode = 1;
  } else if (!process.exitCode) {
    console.log(`The native Lean audit and command reader for ${leanHelperPlatform()} are in ${printedPath(folder)} (${((performance.now() - start) / 1000).toFixed(1)} s).`);
  }
} else {
  const sources = await leanHelperSources();
  const dir = await mkdtemp(join(tmpdir(), "pdd-kit-lean-helpers-"));
  try {
    await build(dir, sources);
    const pins = {
      sources: { lakefile: sha256(sources["lakefile.toml"]!), PddKitAudit: sha256(sources["PddKitAudit.lean"]!), PddKitCommands: sha256(sources["PddKitCommands.lean"]!) },
      binaries: { [leanHelperPlatform()]: {
        PddKitAudit: sha256(await readFile(leanHelperProgram(dir, "PddKitAudit"))),
        PddKitCommands: sha256(await readFile(leanHelperProgram(dir, "PddKitCommands"))),
      } },
    };
    console.log(JSON.stringify(pins, null, 2));
  } finally {
    await rm(dir, { recursive: true, force: true });
  }
}
