import { existsSync } from "node:fs";
import { delimiter, join, resolve } from "node:path";

import { processFailure, runProcess } from "../../workflows/lib/processes.ts";
import { pinnedToolHome, toolsHome, type PinnedTool } from "../install.ts";
import { absolutePathFolders, pathName } from "../path-program.ts";
import { verifierText, verifierTool } from "../verifier-archives.ts";
import { javaRuntimePin } from "./pin-data.ts";

export { javaRuntimePin };

/** The Java runtime's major release from what `java -version` prints, such as 21 for `openjdk version "21.0.3"` and 8 for `"1.8.0_402"`. */
export function javaRelease(versionOutput: string): number | undefined {
  const quoted = /version "(\d+)(?:\.(\d+))?/.exec(versionOutput);
  if (quoted === null) return undefined;
  const major = Number(quoted[1]);
  return major === 1 && quoted[2] !== undefined ? Number(quoted[2]) : major;
}

/** The `java` binary inside an installed JRE folder. */
export const javaBinary = (dir: string, platform: NodeJS.Platform = process.platform) =>
  join(dir, "bin", platform === "win32" ? "java.exe" : "java");

async function javaVersion(binary: string, signal: AbortSignal): Promise<string> {
  const run = await runProcess([binary, "-version"], { cwd: process.cwd(), timeoutMs: 60_000, signal });
  return processFailure(run, 60_000) === undefined ? `${run.stderr}\n${run.stdout}` : "";
}

export const jreTool = verifierTool(javaRuntimePin.tool, javaRuntimePin.version, async (dir, signal) => {
  const release = await verifierText(dir, "release");
  return release.includes(`JAVA_RUNTIME_VERSION="${javaRuntimePin.version}`) && release.includes('IMAGE_TYPE="JRE"')
    && (await javaVersion(javaBinary(dir), signal)).includes(javaRuntimePin.version);
});

/**
 * Ensures the pinned Temurin JRE is installed (or reuses a compatible system `java` when the checker is already
 * installed and no pinned JRE is present) and returns an environment with `JAVA_HOME` and `PATH` pointing to it.
 */
export async function ensureJava(checker: PinnedTool, release: number, signal: AbortSignal): Promise<NodeJS.ProcessEnv> {
  if (!existsSync(javaBinary(join(toolsHome(), jreTool.tool, jreTool.version)))
    && await checker.installed(join(toolsHome(), checker.tool, checker.version), signal)
    && (javaRelease(await javaVersion("java", signal)) ?? 0) >= release) return process.env;
  const home = resolve(await pinnedToolHome(jreTool, signal));
  const path = pathName(process.env, process.platform) ?? "PATH";
  return { ...process.env, JAVA_HOME: home, [path]: `${join(home, "bin")}${delimiter}${absolutePathFolders().join(delimiter)}` };
}
