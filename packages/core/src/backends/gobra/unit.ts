import { lstatSync, readFileSync } from "node:fs";
import { readdir } from "node:fs/promises";
import { basename, dirname, isAbsolute, join, relative, resolve } from "node:path";

import { leavesFolder } from "../../leaves-folder.ts";
import { printedPath } from "../../workflows/lib/printed-path.ts";
import { pathFrom, repositoryPath } from "../../workflows/lib/repository-paths.ts";
import { repositoryTop } from "../contained.ts";
import type { Unit } from "../types.ts";

export const isGoFile = (path: string): boolean => path.endsWith(".go") || path.endsWith(".gobra");
export const isGoSpotFile = (path: string): boolean => path.endsWith("_spots_test.go");
export const isGoRefuteFile = (path: string): boolean => /_refute_[^/\\]*\.go$/.test(path);

export function gobraUnitFiles(unit: Pick<Unit, "source" | "files" | "spots">): string[] {
  return [...new Set([unit.source.split("::")[0]!, ...unit.files, ...unit.spots ?? []].filter(isGoFile))];
}

export async function goPackages(files: readonly string[], cwd: string, dependencies?: Set<string>): Promise<string[][]> {
  const top = await repositoryTop(cwd) ?? resolve(cwd);
  const requested = new Map<string, Set<string>>();
  for (const file of files) {
    if (!isGoFile(file)) throw new Error(`Expected a .go or .gobra file, got ${printedPath(file)}`);
    let dir = dirname(resolve(cwd, file));
    if (isAbsolute(pathFrom(top, dir))) {
      let alias = dir;
      while (dirname(alias) !== alias && repositoryPath(top, alias) !== ".") alias = dirname(alias);
      if (repositoryPath(top, alias) === ".") dir = resolve(top, relative(alias, dir));
    }
    const names = requested.get(dir) ?? new Set<string>();
    names.add(basename(file));
    requested.set(dir, names);
  }
  const packages: string[][] = [];
  for (const [dir, names] of requested) {
    const lexical: string = pathFrom(top, dir);
    if (repositoryPath(top, dir) !== lexical) {
      throw new Error(`${printedPath(dir)} is outside the project, missing or reached through a link`);
    }
    const inputs: string[] = [];
    for (const entry of await readdir(dir, { withFileTypes: true })) {
      const name = entry.name;
      if (/\.(?:s|S|syso|c|cc|cpp|cxx|m|f|F|for|f90|swig|swigcxx)$/.test(name)) {
        throw new Error(`${printedPath(join(dir, name))} is not a Go source that Gobra can verify`);
      }
      if (!isGoFile(name)) continue;
      const file = join(dir, name);
      if (!entry.isFile()) throw new Error(`${printedPath(file)} is not a regular Go or Gobra file`);
      dependencies?.add(file);
      const explicit = names.delete(name);
      if (!explicit && (isGoRefuteFile(name) || (name.endsWith("_test.go") && !isGoSpotFile(name)))) continue;
      inputs.push(file);
    }
    for (const missing of names) throw new Error(`${printedPath(join(dir, missing))} was not found`);
    packages.push(inputs.sort());
  }
  return packages;
}

export function goModuleRoot(file: string, stop: string): string {
  const top = resolve(stop);
  let dir = dirname(resolve(top, file));
  while (!leavesFolder(relative(top, dir))) {
    const manifest = join(dir, "go.mod");
    const entry = lstatSync(manifest, { throwIfNoEntry: false });
    if (entry && !entry.isFile()) throw new Error(`${printedPath(manifest)} is not a regular file`);
    if (entry) return dir;
    const parent = dirname(dir);
    if (parent === dir) break;
    dir = parent;
  }
  return top;
}

export async function goInputs(files: readonly string[], root: string) {
  const dependencies = new Set<string>();
  const packages = await goPackages(files, root, dependencies);
  for (const group of packages) {
    const module = goModuleRoot(group[0]!, root);
    for (const name of ["go.mod", "go.sum"]) {
      const path = join(module, name);
      const entry = lstatSync(path, { throwIfNoEntry: false });
      if (entry && !entry.isFile()) throw new Error(`${printedPath(path)} is not a regular file`);
      if (entry) dependencies.add(path);
    }
  }
  return { packages, dependencies };
}

export function goModuleName(moduleRoot: string): string {
  try {
    const text = readFileSync(join(moduleRoot, "go.mod"), "utf8");
    const match = /^[ \t]*module[ \t]+(?:"([^"\r\n]+)"|([^\s"]+))/m.exec(text);
    return match?.[1] ?? match?.[2] ?? "";
  } catch (error) {
    if ((error as NodeJS.ErrnoException).code === "ENOENT") return "";
    throw error;
  }
}

export function gobraArgv(
  tools: { java: string; jar: string; z3: string },
  files: readonly string[],
  moduleRoot: string,
  options: { noVerify?: boolean; checkConsistency?: boolean; statsDir?: string } = {},
): string[] {
  const module = goModuleName(moduleRoot);
  return [
    tools.java, "-Xss128m", "-Dfile.encoding=UTF-8", "-jar", tools.jar,
    "--backend", "SILICON", "--z3Exe", tools.z3, "--overflow", "--noassumeInjectivityOnInhale",
    "--include", moduleRoot,
    ...module ? ["--module", module] : [],
    ...options.noVerify ? ["--noVerify"] : [],
    ...options.checkConsistency ? ["--checkConsistency"] : [],
    ...options.statsDir ? ["--gobraDirectory", options.statsDir] : [],
    "-i", ...files,
  ];
}

export const gobraOverrides = ["JAVA_TOOL_OPTIONS", "_JAVA_OPTIONS", "JDK_JAVA_OPTIONS", "Z3_EXE", "BOOGIE_EXE"];

export function cleanGobraEnv(env: NodeJS.ProcessEnv = process.env): NodeJS.ProcessEnv {
  const clean: NodeJS.ProcessEnv = { ...env, LC_ALL: "C.UTF-8" };
  for (const name of gobraOverrides) delete clean[name];
  return clean;
}
