import { basename, dirname, isAbsolute, join } from "node:path";

import { runCommand } from "../../program-launch.ts";
import { readMsbuildImports, readMsbuildProperty } from "../../readers/msbuild-imports.ts";
import { printedPath, printedTail } from "../../workflows/lib/printed-path.ts";
import { pathFrom } from "../../workflows/lib/repository-paths.ts";
import { nearestPlaces } from "../sought.ts";
import type { FilesRead } from "../types.ts";
import { dotnetProgram } from "./dotnet.ts";
import { releaseBuild } from "./trust.ts";

/**
 * The folders of the .NET SDK that has MSBuild in `folder`: MSBuild's own, `<dotnet>/sdk/<version>`, and those beside
 * `sdk` that hold what the SDK imports. Never `<dotnet>` itself, where a person may keep more than an installer puts.
 */
function sdkFolders(folder: string): string[] {
  const versions = dirname(folder);
  return [folder, ...basename(versions) === "sdk" ? ["sdk-manifests", "packs", "library-packs", "metadata"].map(name => join(dirname(versions), name)) : []];
}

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
  const msbuild = async (...options: string[]) => {
    const run = await runCommand([dotnetProgram(), "msbuild", build.project, ...options, "-p:Configuration=Release", "-nologo"], folder, { ...process.env, LC_ALL: "C.UTF-8" });
    if (run.code !== 0) throw new Error(`dotnet msbuild can't show which project files ${printedPath(build.project)} imports: ${printedTail((run.stdout + run.stderr).trim().split("\n").slice(-3).join(" "))}`);
    return run;
  };
  const run = await msbuild("-preprocess");
  // MSBuild's own folder, a property no project can set, so none can have another folder taken for the SDK's.
  const located = await msbuild("-getProperty:MSBuildToolsPath");
  const generated = (file: string) => {
    const from = pathFrom(root, file);
    return !isAbsolute(from) && /(?:^|\/)(?:obj|bin)\//.test(from);
  };
  const settings = ["Directory.Build.props", "Directory.Build.targets", "Directory.Build.rsp", "Directory.Packages.props", "global.json"];
  return {
    read: [...files, ...readMsbuildImports(run.stdout).filter(file => !generated(file))],
    sought: [`${build.project}.user`, ...settings.flatMap(name => nearestPlaces([name], folder, root))],
    tools: sdkFolders(readMsbuildProperty(located.stdout)),
  };
}
