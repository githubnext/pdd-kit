/**
 * The files the trust gate and its tools read for a set of TypeScript files, for the receipt of a run that passed: the
 * TypeScript each imports, as the pinned lsc's own compiler resolves it, and the Lean modules each one's proof imports,
 * as Lake lists them. It runs once the gate has passed, so Lake has every module built and only prints.
 */
import { existsSync } from "node:fs";
import { dirname, join, relative, resolve } from "node:path";

import { leavesFolder } from "../../leaves-folder.ts";
import { runCommand } from "../../program-launch.ts";
import { leanPlacesProgram, readLakeModules, readLeanPlaces } from "../../readers/lake-modules.ts";
import { printedPath, printedTail } from "../../workflows/lib/printed-path.ts";
import { realPathAsStored } from "../../workflows/lib/repository-paths.ts";
import { containedFolder, type ContainedWrites } from "../contained-writes.ts";
import { pinnedLeanEnvironment } from "../lean-kit/elan.ts";
import { nearestPlaces } from "../sought.ts";
import type { FilesRead } from "../types.ts";
import { leanBase, leanFile, leanModule } from "./lean-modules.ts";
import { lakePackage, lscTypeScript, moduleSpecifiers } from "./trust.ts";
import { unitInputs } from "./unit.ts";

/** What this reads with of the compiler lsc carries, beside what the trust gate does. */
type SourceFile = { fileName: string; statements: readonly { kind: number; name?: { kind: number; text?: string } }[] };
/** Where TypeScript found a module or a type package, the link it went through when that is another path, and each path it tried and found nothing at. */
type Found = { resolvedFileName?: string; originalPath?: string };
type Lookups = { failedLookupLocations?: readonly string[]; affectingLocations?: readonly string[] };
type Compiler = Omit<NonNullable<ReturnType<typeof lscTypeScript>>, "createProgram" | "resolveModuleName"> & {
  resolveModuleName(name: string, from: string, options: Record<string, unknown>, host: object): Lookups & { resolvedModule?: Found };
  createProgram(options: { rootNames: string[]; options: Record<string, unknown> }): { getSourceFiles(): readonly SourceFile[] };
  isExternalModule(file: SourceFile): boolean;
  preProcessFile(text: string, readImports: boolean, detectJavaScript: boolean): Record<"referencedFiles" | "importedFiles" | "typeReferenceDirectives", { fileName: string }[]>;
  getAutomaticTypeDirectiveNames(options: Record<string, unknown>, host: object): string[];
  resolveTypeReferenceDirective(name: string, from: string, options: Record<string, unknown>, host: object): Lookups & { resolvedTypeReferenceDirective?: Found };
};

/** lsc's program for one tsconfig.json: the files it holds, its options, and those its imports were followed from, which another program's options can resolve elsewhere. */
type Project = { rootNames: Set<string>; options: Record<string, unknown>; followed: Set<string> };

/**
 * The TypeScript `files` are read with: each file they import, reference or re-export, however deep, each file of the
 * program lsc reads them in that declares names for every other (a script, or a module that augments another), and the
 * settings that say what that program is; and where TypeScript and lsc looked for a nearer file first, but in packages. A
 * package's file is listed but not followed, since its lockfile pins it whole.
 */
function typeScriptRead(files: readonly string[], root: string): FilesRead {
  const lsc = lscTypeScript();
  if (lsc === undefined) throw new Error("TypeScript's compiler, which the pinned lsc carries, can't be loaded, so the files the unit imports can't be told");
  const ts = lsc as unknown as Compiler;
  const top = realPathAsStored(root);
  const read = new Set<string>();
  const sought = new Set<string>();
  const settings = { ...ts.sys, readFile: (path: string) => { read.add(resolve(path)); return ts.sys.readFile(path); } };
  /** lsc's program for each tsconfig.json, by its path, with the files it holds; `""` for files with none. */
  const projects = new Map<string, Project>();
  const projectOf = (file: string) => {
    const config = ts.findConfigFile(dirname(file), path => ts.sys.fileExists(path)) ?? "";
    let project = projects.get(config);
    if (project === undefined) {
      const parsed = config === "" ? undefined : ts.parseJsonConfigFileContent(ts.readConfigFile(config, settings.readFile).config, settings, dirname(config));
      project = { rootNames: new Set((parsed?.fileNames ?? []).map(name => resolve(name))), options: { ...parsed?.options, allowJs: true }, followed: new Set() };
      projects.set(config, project);
    }
    return project;
  };
  const isPackaged = (path: string) => /[\\/]node_modules[\\/]/.test(path);
  /**
   * The file to follow that a lookup found, if any, with each place it tried first sought. One found through a link is
   * read by the link, which says what package it is of; it is followed only when it is the project's, as a workspace's
   * package is.
   */
  const found = (lookup: Lookups, at: Found | undefined): string[] => {
    for (const path of [...lookup.failedLookupLocations ?? [], ...lookup.affectingLocations ?? []]) if (!isPackaged(path)) sought.add(resolve(path));
    if (at?.resolvedFileName === undefined) return [];
    if (at.originalPath === undefined) return [resolve(at.resolvedFileName)];
    read.add(resolve(at.originalPath));
    return isPackaged(at.originalPath) && leavesFolder(relative(top, at.resolvedFileName)) ? [] : [resolve(at.resolvedFileName)];
  };
  const follow = (first: string, { options, followed }: Project) => {
    const queue = [first];
    while (queue.length > 0) {
      const file = queue.pop()!;
      if (followed.has(file)) continue;
      followed.add(file);
      read.add(file);
      if (isPackaged(file)) continue;
      // As TypeScript itself reads it: what it imports, wherever that is, is what the unit was read with.
      const text = ts.sys.readFile(file);
      if (text === undefined) throw new Error(`${printedPath(file)}, which the unit imports, can't be read, so what it imports can't be told`);
      const names = ts.preProcessFile(text, true, true);
      for (const { fileName } of names.referencedFiles) queue.push(resolve(dirname(file), fileName));
      for (const specifier of new Set([...names.importedFiles.map(entry => entry.fileName), ...moduleSpecifiers(lsc, file, text)])) {
        const lookup = ts.resolveModuleName(specifier, file, options, ts.sys);
        queue.push(...found(lookup, lookup.resolvedModule));
      }
      for (const { fileName } of names.typeReferenceDirectives) {
        const lookup = ts.resolveTypeReferenceDirective(fileName, file, options, ts.sys);
        queue.push(...found(lookup, lookup.resolvedTypeReferenceDirective));
      }
    }
  };
  for (const file of files) {
    const project = projectOf(file);
    project.rootNames.add(file);
    follow(file, project);
    for (const name of ["tsconfig.json", "lemmascript.json"]) for (const place of nearestPlaces([name], dirname(file), root)) sought.add(place);
  }
  for (const [config, project] of projects) {
    // The type packages every file of the program sees, by the link each is reached through.
    for (const name of ts.getAutomaticTypeDirectiveNames(project.options, ts.sys)) {
      const lookup = ts.resolveTypeReferenceDirective(name, join(dirname(config === "" ? files[0]! : config), "types.ts"), project.options, ts.sys);
      for (const file of found(lookup, lookup.resolvedTypeReferenceDirective)) follow(file, project);
    }
    for (const source of ts.createProgram({ rootNames: [...project.rootNames], options: project.options }).getSourceFiles()) {
      const augments = ({ kind, name }: SourceFile["statements"][number]) => kind === ts.SyntaxKind.ModuleDeclaration && (name?.kind === ts.SyntaxKind.StringLiteral || name?.text === "global");
      const everywhere = (!ts.isExternalModule(source) && !source.fileName.endsWith(".json")) || source.statements.some(augments);
      // A package kept elsewhere that no file of the project names is another package's, and pinned with it.
      if (everywhere && !(isPackaged(source.fileName) && leavesFolder(relative(top, source.fileName)))) follow(resolve(source.fileName), project);
    }
  }
  return { read: [...read], sought: [...sought] };
}

/** The Lean source of each module the proofs of `files` import, however deep, and what tells Lake where each is. */
async function leanRead(files: readonly string[], root: string, project: ContainedWrites): Promise<FilesRead> {
  const read = new Set<string>();
  const sought = new Set<string>();
  const packages = new Map<string, Set<string>>();
  for (const file of files) {
    const base = leanBase(file, (await project.read(file))?.text ?? "");
    for (const part of ["types", "def", "spec", "proof"] as const) {
      if (!existsSync(leanFile(base, part))) continue;
      const pkg = await lakePackage(file, root);
      if (pkg === undefined) throw new Error(`${printedPath(file)} has no Lake package, so the Lean modules its proof imports can't be told`);
      packages.set(pkg, (packages.get(pkg) ?? new Set()).add(leanModule(base, part)));
      read.add(leanFile(base, part));
      for (const place of nearestPlaces(["package.json"], dirname(file), root)) sought.add(place);
    }
  }
  for (const [pkg, modules] of packages) {
    const lean = await pinnedLeanEnvironment(pkg, process.env);
    if ("problem" in lean) throw new Error(lean.problem);
    const lake = async (...args: string[]) => {
      const run = await runCommand([lean.lake, ...args], pkg, { ...lean.env, LC_ALL: "C.UTF-8" });
      if (run.code !== 0) throw new Error(`lake ${args[0]} exited ${run.code ?? "without starting"}, so the Lean modules a proof imports can't be told: ${printedTail(run.stderr.trim().slice(-400))}`);
      return run;
    };
    const imported = readLakeModules((await lake("query", ...[...modules].map(name => `+${name}:transImports`))).stdout);
    const places = readLeanPlaces((await lake("env", process.execPath, "-e", leanPlacesProgram)).stdout);
    for (const names of imported) {
      // Lake doesn't say which folder a module's source is in, so a file of its path in any of them counts as read.
      const sources = places.sources.map(folder => `${join(folder, ...names)}.lean`).filter(path => existsSync(path));
      for (const source of sources) read.add(source);
      if (sources.length === 0 && !existsSync(`${join(places.toolchain, "lib", "lean", ...names)}.olean`)) throw new Error(`the source of the Lean module ${printedPath(names.join("."))}, which a proof imports, can't be found`);
    }
    // The settings of the package and of each it requires by its folder; any other, the manifest pins.
    const manifest = join(pkg, "lake-manifest.json");
    const pinned = (await project.read(manifest))?.text;
    const required = pinned === undefined ? [] : (JSON.parse(pinned) as { packages?: { type?: unknown; dir?: unknown }[] }).packages ?? [];
    for (const folder of [pkg, ...required.flatMap(entry => entry.type === "path" && typeof entry.dir === "string" ? [resolve(pkg, entry.dir)] : [])]) {
      for (const name of ["lakefile.lean", "lakefile.toml", "lake-manifest.json", "lean-toolchain"]) sought.add(join(folder, name));
    }
  }
  return { read: [...read], sought: [...sought] };
}

/** The files the trust gate and its tools read, and where they looked for others, for `files`, absolute, in the project at `root` (see typeScriptRead and leanRead). */
export async function lemmascriptReads(files: readonly string[], root: string): Promise<FilesRead> {
  const project = await containedFolder(root);
  try {
    const unit = (await unitInputs(files, async file => (await project.read(file))?.text)).filter(file => !file.endsWith(".lean") && existsSync(file));
    const [code, proofs] = [typeScriptRead(unit, root), await leanRead(unit, root, project)];
    return { read: [...code.read, ...proofs.read], sought: [...code.sought, ...proofs.sought] };
  } finally {
    project.close();
  }
}
