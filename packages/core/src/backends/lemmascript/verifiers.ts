import { stat } from "node:fs/promises";
import { dirname, join, resolve } from "node:path";

import { completeGitList } from "../../readers/git-list.ts";
import { printedPath } from "../../workflows/lib/printed-path.ts";
import { runProcess } from "../../workflows/lib/processes.ts";
import { containedFolder } from "../contained-writes.ts";
import { pinnedToolHome, ToolInstallStop } from "../install.ts";
import { elanLeanInstalled } from "../lean-kit/elan.ts";
import { leanToolchainPin } from "../lean-kit/pins.ts";
import { programOnPath } from "../path-program.ts";
import { verifierText, verifierTool } from "../verifier-archives.ts";
import { lscPin, pinnedLsc } from "./lsc.ts";

const lean = verifierTool("lean", leanToolchainPin.version, async dir =>
  "env" in await elanLeanInstalled({ ELAN_HOME: resolve(dir) }));

const mathlib = "LemmaScript/.lake/packages/mathlib";
const files = [
  "LemmaScript/lakefile.lean", "LemmaScript/lake-manifest.json", "velvet/lakefile.toml",
  "LemmaScript/.lake/build/lib/lean/LemmaScript.olean", "velvet/.lake/build/lib/lean/Velvet.olean",
  `${mathlib}/.lake/build/lib/lean/Mathlib/Tactic/NormNum.olean`,
];

async function built(dir: string): Promise<boolean> {
  for (const name of files) if (!(await stat(join(dir, name)).catch(() => undefined))?.isFile()) return false;
  for (const [name, commit] of [["LemmaScript", lscPin.commit], ["velvet", lscPin.velvetCommit], [mathlib, lscPin.mathlib]] as const) {
    const head = await verifierText(dir, join(name, ".git", "HEAD"));
    if (head.trim() !== commit) return false;
  }
  return true;
}

const lake = verifierTool("lemmascript-lake", lscPin.commit, built);

async function lakefiles(cwd: string, signal: AbortSignal): Promise<string[]> {
  const names = ["lakefile.lean", "lakefile.toml"];
  const git = programOnPath("git");
  if (git) {
    const result = await runProcess([git, "ls-files", "-z", "--cached", "--others", "--exclude-standard", "--", ...names, "*/lakefile.lean", "*/lakefile.toml"], { cwd, signal, env: { ...process.env, LC_ALL: "C" } });
    if (result.exit_code === 0) {
      if (result.stdout_truncated || result.stdout_open) throw new ToolInstallStop(lake.tool, lake.version, "git ls-files did not give a complete list of Lake packages.");
      return completeGitList(result.stdout);
    }
  }
  return names;
}

async function configure(cwd: string, roots: Set<string>, home: string): Promise<void> {
  const script = join(home, "LemmaScript");
  const manifest: { version: string; packages: { name: string; scope: string; configFile: string }[] } = JSON.parse(await verifierText(home, join("LemmaScript", "lake-manifest.json")));
  const packages = [
    { type: "path", name: "LemmaScript", inherited: false, dir: script, configFile: "lakefile.lean" },
    ...manifest.packages.map(({ name, scope, configFile }) => ({
      type: "path", name, scope, configFile, inherited: true,
      dir: name === "velvet" ? join(home, name) : join(script, ".lake", "packages", name),
    })),
  ];
  const text = `${JSON.stringify({ version: manifest.version, packages }, null, 2)}\n`;
  const project = await containedFolder(cwd);
  try {
    for (const root of roots) {
      const path = join(root, ".lake", "package-overrides.json");
      if (!await project.writeNew(path, text) && (await project.read(path))?.text !== text) {
        throw new ToolInstallStop(lake.tool, lake.version, `${lake.tool} ${lake.version} needs ${printedPath(path)}, which already configures other packages. Move it aside and run pdd-kit tool lemmascript install again.`);
      }
      await project.writeNew(join(root, "lake-manifest.json"), `${JSON.stringify({ version: manifest.version })}\n`);
    }
  } finally {
    project.close();
  }
}

export async function installLemmaScript(cwd: string, signal: AbortSignal, setup = true): Promise<void> {
  await pinnedLsc(signal);
  if ("problem" in await elanLeanInstalled()) await pinnedToolHome(lean, signal);
  if (await built(join(cwd, ".pdd-kit", "vendor"))) return;
  const roots = new Set<string>();
  let found = false;
  const project = await containedFolder(cwd);
  try {
    for (const file of await lakefiles(cwd, signal)) {
      const path = resolve(cwd, file);
      const entry = await project.read(path);
      if (!entry) continue;
      found = true;
      if (entry.text.includes(".pdd-kit/vendor/LemmaScript")) roots.add(dirname(path));
    }
  } finally {
    project.close();
  }
  if (!setup && found && !roots.size) return;
  const home = resolve(await pinnedToolHome(lake, signal));
  if (roots.size) await configure(cwd, roots, home);
}
