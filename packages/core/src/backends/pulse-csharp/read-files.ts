import { dirname, isAbsolute } from "node:path";

import { runCommand } from "../../program-launch.ts";
import { readMsbuildImports } from "../../readers/msbuild-imports.ts";
import { printedPath, printedTail } from "../../workflows/lib/printed-path.ts";
import { pathFrom } from "../../workflows/lib/repository-paths.ts";
import { nearestPlaces } from "../sought.ts";
import type { FilesRead } from "../types.ts";
import { dotnetProgram } from "./dotnet.ts";
import { releaseBuild } from "./trust.ts";

/**
 * The files the trust gate and its tools read for the C# `files`, absolute, in the project at `root`, for the receipt of
 * a run that passed: the C# files, the project that compiles them (`project`, or the one the gate finds) with every
 * project file MSBuild imports into its Release build, as MSBuild's own preprocessor names them; and where MSBuild looks
 * for the nearest file of its own, of the options it takes, and of the SDK to use. What NuGet and MSBuild generate in `obj` and `bin`, which the gate leaves out too, isn't listed.
 */
export async function palcsReads(files: readonly string[], root: string, project?: string): Promise<FilesRead> {
  const build = await releaseBuild(files, root, project);
  if (typeof build === "string") throw new Error(build);
  const folder = dirname(build.project);
  const run = await runCommand([dotnetProgram(), "msbuild", build.project, "-preprocess", "-p:Configuration=Release", "-nologo"], folder, { ...process.env, LC_ALL: "C.UTF-8" });
  if (run.code !== 0) throw new Error(`dotnet msbuild can't show which project files ${printedPath(build.project)} imports: ${printedTail((run.stdout + run.stderr).trim().split("\n").slice(-3).join(" "))}`);
  const generated = (file: string) => {
    const from = pathFrom(root, file);
    return !isAbsolute(from) && /(?:^|\/)(?:obj|bin)\//.test(from);
  };
  const settings = ["Directory.Build.props", "Directory.Build.targets", "Directory.Build.rsp", "Directory.Packages.props", "global.json"];
  return {
    read: [...files, ...readMsbuildImports(run.stdout).filter(file => !generated(file))],
    sought: [`${build.project}.user`, ...settings.flatMap(name => nearestPlaces([name], folder, root))],
  };
}
