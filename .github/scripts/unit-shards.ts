import { execFileSync } from "node:child_process";
import { readFileSync } from "node:fs";
import { isBuiltin } from "node:module";
import { dirname, join, relative, resolve } from "node:path";

import { lscTypeScript, moduleSpecifiers } from "../../packages/core/src/backends/lemmascript/trust.ts";

/** The repository as the shards read it: its tracked files, by their paths from its top, and each one's text. */
export type Repository = { files: readonly string[]; read(path: string): string };

/**
 * The tracked files a tracked file's imports, re-exports and loads lead to; with `unresolved`, the modules it names
 * that lead to no tracked file.
 */
export type Targets = ((file: string) => string[]) & { unresolved?: (file: string) => string[] };

type Ts = NonNullable<ReturnType<typeof lscTypeScript>>;

/**
 * Where each tracked file's imports lead, as the trust gate finds them: the pinned lsc's own TypeScript compiler parses
 * every module the file names and resolves it with the nearest tsconfig.json's options and JavaScript allowed, so a
 * `./unit.js` that names `unit.ts` leads there. A workspace package's name leads to the file its package.json exports
 * under that subpath, as npm links it. Only tracked files count, by their paths from the repository's top.
 */
export function gateTargets(ts: Ts, repository: Repository, top: string = process.cwd()): Targets {
  const tracked = new Set(repository.files);
  const inRepository = (path: string) => relative(top, resolve(top, path)).split("\\").join("/");
  const host = {
    fileExists: (path: string) => tracked.has(inRepository(path)),
    readFile: (path: string) => (tracked.has(inRepository(path)) ? repository.read(inRepository(path)) : undefined),
  };
  const packages = repository.files.filter(path => /^(?:packages|apps)\/[^/]+\/package\.json$/.test(path)).flatMap(path => {
    const manifest = JSON.parse(repository.read(path)) as { name?: string; exports?: unknown; main?: string };
    return manifest.name ? [{ name: manifest.name, dir: dirname(path), exports: manifest.exports ?? manifest.main ?? "./index.js" }] : [];
  });
  const workspaceFile = (specifier: string): string | undefined => {
    const workspace = packages.find(entry => specifier === entry.name || specifier.startsWith(`${entry.name}/`));
    if (workspace === undefined) return undefined;
    const subpath = specifier === workspace.name ? "." : `.${specifier.slice(workspace.name.length)}`;
    let target: unknown = typeof workspace.exports === "string" ? (subpath === "." ? workspace.exports : undefined) : (workspace.exports as Record<string, unknown> | null)?.[subpath];
    if (target !== null && typeof target === "object") target = ["node", "import", "default", "types"].map(condition => (target as Record<string, unknown>)[condition]).find(value => typeof value === "string");
    return typeof target === "string" ? inRepository(join(workspace.dir, target)) : undefined;
  };
  const options = new Map<string, object>();
  const unresolved = new Map<string, string[]>();
  const targets = (file: string) => {
    const at = resolve(top, file);
    const config = ts.findConfigFile(dirname(at), host.fileExists) ?? "";
    let chosen = options.get(config);
    if (chosen === undefined) {
      const read = config ? ts.readConfigFile(config, host.readFile).config : undefined;
      chosen = { ...read === undefined ? {} : ts.parseJsonConfigFileContent(read, ts.sys, dirname(config)).options, allowJs: true };
      options.set(config, chosen);
    }
    const found: string[] = [];
    const missed: string[] = [];
    if (computedLoads(ts, at, repository.read(file)) > 0) missed.push("a module named at run time");
    for (const specifier of moduleSpecifiers(ts, at, repository.read(file))) {
      const resolved = ts.resolveModuleName(specifier, at, chosen, host).resolvedModule?.resolvedFileName;
      const path = resolved === undefined ? workspaceFile(specifier) : inRepository(resolved);
      if (path !== undefined && tracked.has(path)) found.push(path);
      else missed.push(specifier);
    }
    unresolved.set(file, missed);
    return found;
  };
  return Object.assign(targets, { unresolved: (file: string) => { if (!unresolved.has(file)) targets(file); return unresolved.get(file)!; } });
}

/** How many `import(…)` and `require(…)` calls in a file name their module by anything but a literal. */
function computedLoads(ts: Ts, file: string, text: string): number {
  const tree = ts.createSourceFile(file, text, ts.ScriptTarget.Latest, true);
  const kind = ts.SyntaxKind;
  let count = 0;
  const visit = (node: { kind: number; [key: string]: unknown }) => {
    if (node.kind === kind.CallExpression) {
      const callee = node.expression as { kind: number; text?: string };
      const first = (node.arguments as { kind: number }[] | undefined)?.[0];
      const loads = callee.kind === kind.ImportKeyword || (callee.kind === kind.Identifier && callee.text === "require");
      if (loads && first !== undefined && first.kind !== kind.StringLiteral && first.kind !== kind.NoSubstitutionTemplateLiteral) count++;
    }
    ts.forEachChild(node as never, visit as never);
  };
  visit(tree as never);
  return count;
}

/** Each tracked TypeScript or JavaScript file's import targets. */
export function imports(repository: Repository, targets: Targets): Map<string, Set<string>> {
  const edges = new Map<string, Set<string>>();
  for (const path of repository.files) if (/\.(?:[cm]?ts|[cm]?js|tsx|jsx)$/.test(path)) edges.set(path, new Set(targets(path)));
  return edges;
}

/**
 * Committed units, each by its TypeScript source, grouped so that a unit and every unit it imports from share a group,
 * and so on through those units' own imports. The trust gate takes a function a unit imports as proved only when it
 * checks the file the import names, so a trust gate run over one group finds every proof the group's units import. A
 * unit that reaches another only through a module that isn't a unit, or by naming its file, imports no proof from it.
 */
export function unitGroups(repository: Repository, units: readonly string[], targets: Targets): string[][] {
  const edges = imports(repository, targets);
  const group = new Map(units.map(unit => [unit, unit]));
  const find = (unit: string): string => {
    const parent = group.get(unit)!;
    if (parent === unit) return unit;
    const root = find(parent);
    group.set(unit, root);
    return root;
  };
  for (const unit of units) {
    for (const imported of edges.get(unit) ?? []) if (group.has(imported)) group.set(find(imported), find(unit));
  }
  const groups = new Map<string, string[]>();
  for (const unit of units) groups.set(find(unit), [...(groups.get(find(unit)) ?? []), unit]);
  return [...groups.values()];
}

/** Groups spread over `total` runners, the largest first, each to the runner with the fewest units so far. */
export function runnerParts(groups: readonly (readonly string[])[], total: number): string[][] {
  const parts: string[][] = Array.from({ length: total }, () => []);
  for (const group of [...groups].sort((left, right) => right.length - left.length || left[0]!.localeCompare(right[0]!))) {
    parts.reduce((fewest, part) => (part.length < fewest.length ? part : fewest)).push(...group);
  }
  return parts;
}

/** Each tracked `.def.lean`'s unit: the TypeScript file beside it, or with none, the `.def.lean` itself. */
function unitOf(tracked: ReadonlySet<string>, file: string): string {
  const source = `${file.slice(0, -".def.lean".length)}.ts`;
  return tracked.has(source) ? source : file;
}

/**
 * The units runner `shard` of `total` proves, as the generated files that name them: each tracked `.def.lean` names the
 * unit of the TypeScript file beside it, and one with no TypeScript file beside it stands alone. With `changed`, a
 * pull request's change, the runners share only the groups that hold a unit it touches (see `touchedUnits`), unless
 * it needs every unit proved; without, they share every group. `checkers` are the entry points of any other check the
 * runners make of each chosen unit: a change to a file they read, however deep, proves every unit. Either way the
 * runners' parts together hold each chosen `.def.lean` just once.
 */
export function runnerUnits(repository: Repository, shard: number, total: number, targets: Targets, changed?: readonly Change[], checkers: readonly string[] = []): { generated: string[]; mine: Set<string>; why: string } {
  const tracked = new Set(repository.files);
  const generated = repository.files.filter(file => file.endsWith(".def.lean"));
  const units = generated.map(file => unitOf(tracked, file));
  let groups = unitGroups(repository, units, targets);
  let why = "every unit";
  if (changed !== undefined) {
    const orphan = units.find(unit => unit.endsWith(".def.lean"));
    const everything = provesEverything(changed) ?? checkerChange(repository, targets, changed, checkers) ?? (orphan === undefined ? undefined : `${orphan} has no TypeScript file beside it, which the steps below check its source by, so the change can't be read against it`);
    if (everything !== undefined) why = `every unit: ${everything}`;
    else {
      const touched = touchedUnits(repository, units, changed.map(change => change.path), targets);
      if (typeof touched === "string") why = `every unit: ${touched}`;
      else {
        groups = groups.filter(group => group.some(unit => touched.has(unit)));
        why = `the ${groups.flat().length} units in the groups the change touches`;
      }
    }
  }
  const part = new Set(runnerParts(groups, total)[shard - 1]);
  return { generated, mine: new Set(generated.filter(file => part.has(unitOf(tracked, file)))), why };
}

/**
 * Why a change needs every unit proved because a check the runners make of each unit reads a file it changes: each
 * entry point in `checkers`, and every file its imports reach, however deep. A missing entry point counts as changed.
 */
export function checkerChange(repository: Repository, targets: Targets, changed: readonly Change[], checkers: readonly string[]): string | undefined {
  if (checkers.length === 0) return undefined;
  const tracked = new Set(repository.files);
  const missing = checkers.find(entry => !tracked.has(entry));
  if (missing !== undefined) return `${missing}, a check the runners make, isn't there to read`;
  const edges = imports(repository, targets);
  const read = new Set(checkers);
  const next = [...checkers];
  while (next.length > 0) for (const target of edges.get(next.pop()!) ?? []) if (!read.has(target)) { read.add(target); next.push(target); }
  // A module a checker's files name that leads to no tracked file is Node's own or a dependency package.json declares,
  // whose change proves every unit already; anything else, such as a computed path, means what they read can't be told.
  const declared = new Set(repository.files.filter(path => path.endsWith("package.json")).flatMap(path => {
    const manifest = JSON.parse(repository.read(path)) as Record<string, Record<string, string> | undefined>;
    return ["dependencies", "devDependencies", "peerDependencies", "optionalDependencies"].flatMap(field => Object.keys(manifest[field] ?? {}));
  }));
  const packageOf = (specifier: string) => specifier.split("/").slice(0, specifier.startsWith("@") ? 2 : 1).join("/");
  for (const file of read) {
    const unknown = (targets.unresolved?.(file) ?? []).find(specifier => !isBuiltin(specifier) && !declared.has(packageOf(specifier)));
    if (unknown !== undefined) return `${file}, which ${checkers.join(" and ")} read, names ${unknown}, and where it leads can't be told`;
  }
  const hit = changed.find(change => read.has(change.path));
  return hit === undefined ? undefined : `${hit.path} is read by ${checkers.join(" and ")}, which the runners run on each unit`;
}

/** A file a pull request changed, and whether it deleted it. */
export type Change = { path: string; deleted: boolean };

/**
 * Why a pull request's change needs every unit proved, or undefined when only the units it touches do: it changes CI,
 * the trust gate or the backends that write and check the proofs, a Lake package's setup, the installed dependencies
 * or TypeScript's configuration, or it deletes a TypeScript, JavaScript or Lean file, which a unit may have read.
 */
export function provesEverything(changed: readonly Change[]): string | undefined {
  for (const { path, deleted } of changed) {
    const name = path.split("/").at(-1)!;
    if (deleted && /\.(?:[cm]?[jt]sx?|lean)$/.test(path)) return `it deletes ${path}, which this tree's imports can no longer show a unit reading`;
    if (path.startsWith(".github/")) return `${path} is CI's own`;
    if (/(?:^|\/)src\/backends\/(?:trust-kit|lemmascript|lean|lean-kit)\//.test(path)) return `${path} is in the trust gate or the backends that write and check the proofs`;
    if (["lakefile.lean", "lakefile.toml", "lean-toolchain", "lake-manifest.json"].includes(name)) return `${path} sets up a Lake package`;
    if (["package.json", "package-lock.json", "npm-shrinkwrap.json"].includes(name)) return `${path} changes the installed dependencies`;
    if (/^tsconfig.*\.json$/.test(name)) return `${path} changes how TypeScript, and so lsc, reads every file`;
  }
  return undefined;
}

/**
 * The units a change touches: a unit whose own files changed, its TypeScript file or a Lean file named after it; a
 * unit whose TypeScript imports, however deep, reach a changed file, since lsc reads what
 * a unit imports; a unit a changed file imports; and, however deep, a unit whose Lean files import a touched unit's
 * Lean modules. A string, why every unit is touched, when a changed Lean file is named after no unit.
 */
export function touchedUnits(repository: Repository, units: readonly string[], changed: readonly string[], targets: Targets): Set<string> | string {
  const edges = imports(repository, targets);
  // Each Lean file's unit is the one with the longest name it starts with, so `x.test.def.lean` is x.test's, not x's.
  const owner = new Map<string, { unit: string; stem: string }>();
  for (const unit of units) {
    const stems = [unit.replace(/\.[cm]?ts$/, "").replace(/\.def\.lean$/, "")];
    for (const file of repository.files) {
      if (!file.endsWith(".lean")) continue;
      for (const stem of stems) if (file.startsWith(`${stem}.`) && stem.length > (owner.get(file)?.stem.length ?? -1)) owner.set(file, { unit, stem });
    }
  }
  const touched = new Set<string>();
  const changedSet = new Set(changed);
  for (const path of changed) {
    if (!path.endsWith(".lean")) continue;
    const unit = owner.get(path)?.unit;
    if (unit === undefined) return `${path} is a Lean file named after no unit`;
    touched.add(unit);
  }
  for (const unit of units) {
    const reached = new Set([unit]);
    const next = [unit];
    while (next.length > 0) for (const target of edges.get(next.pop()!) ?? []) if (!reached.has(target)) { reached.add(target); next.push(target); }
    if ([...reached].some(path => changedSet.has(path))) touched.add(unit);
  }
  // A changed file that imports a unit touches it: the trust gate checks that nothing outside the tests imports a test
  // file that holds a refuted SPOT, among everything else it reads of each unit.
  const unitSet = new Set(units);
  for (const path of changed) for (const target of edges.get(path) ?? []) if (unitSet.has(target)) touched.add(target);
  // A unit whose Lean files import a touched unit's Lean modules is touched too, and so on, since its proofs build on them.
  const modules = new Map<string, string>();
  for (const [file, { unit }] of owner) modules.set(file.slice(file.lastIndexOf("/") + 1, -".lean".length), unit);
  const leanImporters = new Map<string, Set<string>>();
  for (const [file, { unit }] of owner) {
    const header = leanHeaderImports(repository.read(file));
    if (header === undefined) return `${file}'s header can't be read for its imports`;
    for (const name of header) {
      const imported = modules.get(name);
      if (imported !== undefined && imported !== unit) leanImporters.set(imported, (leanImporters.get(imported) ?? new Set()).add(unit));
    }
  }
  const next = [...touched];
  while (next.length > 0) for (const importer of leanImporters.get(next.pop()!) ?? []) if (!touched.has(importer)) { touched.add(importer); next.push(importer); }
  return touched;
}

/**
 * The modules a Lean file's header imports, as Lean reads one: after any blank lines, comments, `module` and `prelude`,
 * each `import`, indented or not, with any of `public`, `private` and `meta` before it and `all` after it, until the
 * first other command. Undefined when a line of the file that reads as an import falls outside that, so what it imports
 * can't be told.
 */
export function leanHeaderImports(text: string): string[] | undefined {
  // Block comments nest in Lean; each becomes a space, so what follows stays on its line.
  let plain = "";
  let depth = 0;
  for (let at = 0; at < text.length; at++) {
    if (text.startsWith("/-", at)) { depth++; at++; plain += " "; continue; }
    if (depth > 0 && text.startsWith("-/", at)) { depth--; at++; continue; }
    plain += depth > 0 ? (text[at] === "\n" ? "\n" : "") : text[at];
  }
  const names: string[] = [];
  const lines = plain.split("\n").map(line => line.replace(/--.*$/, "").trim());
  const statement = /^(?:(?:public|private|meta)\s+)*import\s+(?:all\s+)?([^\s]+(?:\s+[^\s]+)*)$/;
  let index = 0;
  for (; index < lines.length; index++) {
    const line = lines[index]!;
    if (line === "" || line === "module" || line === "prelude") continue;
    const match = statement.exec(line);
    if (match === null) break;
    names.push(...match[1]!.split(/\s+/).map(word => word.replace(/^«|»$/g, "")));
  }
  if (lines.slice(index).some(line => /^(?:(?:public|private|meta)\s+)*import\b/.test(line))) return undefined;
  return names;
}

/**
 * The files a pull request's merge commit changes from its base, the commit's first parent, which a checkout two
 * commits deep holds; undefined when git can't tell, so every unit is proved.
 */
function pullRequestChange(): Change[] | undefined {
  try {
    const out = execFileSync("git", ["diff", "--name-status", "--no-renames", "-z", "HEAD^1", "HEAD"], { encoding: "utf8", maxBuffer: 64 * 1024 * 1024 }).split("\0").filter(Boolean);
    const changes: Change[] = [];
    for (let index = 0; index + 1 < out.length; index += 2) changes.push({ path: out[index + 1]!, deleted: out[index] === "D" });
    return changes;
  } catch (error) {
    console.log(`git can't tell what the pull request changed (${(error as Error).message.split("\n")[0]}), so every unit is proved.`);
    return undefined;
  }
}

/** A runner's place, `SHARD/TOTAL`, both whole numbers from 1, with SHARD at most TOTAL; undefined for anything else. */
export function runnerPlace(text: string): { shard: number; total: number } | undefined {
  const match = /^(\d+)\/(\d+)$/.exec(text);
  if (!match) return undefined;
  const [shard, total] = [Number(match[1]), Number(match[2])];
  return shard >= 1 && total >= 1 && shard <= total ? { shard, total } : undefined;
}

function main(argv: readonly string[]): number {
  const place = runnerPlace(argv[0] ?? "");
  if (!place) {
    console.error("usage: unit-shards.ts SHARD/TOTAL, two whole numbers from 1 with SHARD at most TOTAL");
    return 2;
  }
  const files = execFileSync("git", ["ls-files", "-z"], { encoding: "utf8", maxBuffer: 64 * 1024 * 1024 }).split("\0").filter(Boolean);
  const ts = lscTypeScript();
  if (ts === undefined) {
    console.error("The pinned lsc isn't on PATH, so its TypeScript compiler can't find the units' imports as the trust gate does: install the pinned lemmascript package first.");
    return 1;
  }
  const repository: Repository = { files, read: path => readFileSync(path, "utf8") };
  // A pull request proves the units its change touches; anything else, or a change that can't be read, proves them all.
  const changed = process.env.GITHUB_EVENT_NAME === "pull_request" ? pullRequestChange() : undefined;
  // unit-backends.ts runs pdd-kit's own backend checks on each unit, through bin/pdd-kit.mjs.
  const { generated, mine, why } = runnerUnits(repository, place.shard, place.total, gateTargets(ts, repository), changed, [".github/scripts/unit-backends.ts", "bin/pdd-kit.mjs"]);
  console.log(`The runners prove ${why}.`);
  console.log(`Runner ${place.shard} of ${place.total} proves ${mine.size} of the ${generated.length} units' generated files:`);
  for (const file of mine) console.log(`  ${file}`);
  const others = generated.filter(file => !mine.has(file));
  if (others.length > 0) execFileSync("git", ["--literal-pathspecs", "rm", "--cached", "--quiet", "--", ...others]);
  const kept = execFileSync("git", ["ls-files", "-z"], { encoding: "utf8", maxBuffer: 64 * 1024 * 1024 }).split("\0").filter(file => file.endsWith(".def.lean"));
  const missing = [...mine].filter(file => !kept.includes(file));
  const extra = kept.filter(file => !mine.has(file));
  if (missing.length > 0 || extra.length > 0) {
    console.error(`The index doesn't hold exactly this runner's part: missing ${JSON.stringify(missing)}, extra ${JSON.stringify(extra)}`);
    return 1;
  }
  return 0;
}

if (import.meta.main) process.exitCode = main(process.argv.slice(2));
