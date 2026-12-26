/**
 * The files rustc read in the Verus account's own builds, from the dependency file each build leaves, for the receipt of
 * an account that passed. The account cleans a package before each build of it, so what a build left is read as soon as
 * it ends (watchBuilds), and told apart once the account has passed (verusReads).
 */
import { existsSync, statSync } from "node:fs";
import { basename, dirname, isAbsolute, join, relative, resolve, sep } from "node:path";

import { leavesFolder } from "../../leaves-folder.ts";
import { readRustDepInfo } from "../../readers/rust-dep-info.ts";
import { readTomlStrings } from "../../readers/toml-strings.ts";
import { printedPath } from "../../workflows/lib/printed-path.ts";
import { realPathAsStored } from "../../workflows/lib/repository-paths.ts";
import { statAt } from "../../progress/project-files.ts";
import { containedFolder, type ContainedWrites } from "../contained-writes.ts";
import { foldersUp, nearestPlaces } from "../sought.ts";
import type { FilesRead } from "../types.ts";
import { buildFolders, type CargoMetadata, type CargoPackage, type RunCommand } from "./account.ts";

/** A dependency file a build left or used: the files it names, as written, when it was written, whether by rustc, and whether by this build. */
type DependencyFile = { files: string[]; written: number; rustc: boolean; fresh: boolean };

/** One of the account's builds: whether it verified, the folders it ran in and built in, and the dependency files there once it ended, or why they can't be read. */
type Build = { verified: boolean; cwd: string; target: string; left: DependencyFile[]; problem?: string };

const inside = (path: string, folder: string) => !leavesFolder(relative(folder, path));

/** Every file under `folder` that `keep` takes, by its name, but in a folder `skip` names, read through `held`'s handles. */
async function filesUnder(held: ContainedWrites, folder: string, skip: (name: string) => boolean, keep: (name: string) => boolean = () => true): Promise<string[]> {
  const found: string[] = [];
  for (const { name, kind } of await held.list(folder) ?? []) {
    const path = join(folder, name);
    if (kind === "folder") found.push(...skip(name) ? [] : await filesUnder(held, path, skip, keep));
    else if (keep(name)) found.push(path);
  }
  return found;
}

/** `work` on the folder at `path`, held while it runs by a handle to the folder above it, since a handle lists only what is below its own. */
async function holding<T>(path: string, work: (held: ContainedWrites) => Promise<T>): Promise<T> {
  const held = await containedFolder(dirname(path));
  try {
    return await work(held);
  } finally {
    held.close();
  }
}

/** Each dependency file in the target folder `target`, with when it was written: rustc's, beside each crate's output, and Cargo's own, of a whole target. */
const dependencyFiles = async (held: ContainedWrites, target: string) => new Map(
  (await filesUnder(held, target, name => name === "incremental" || name === ".fingerprint", name => name.endsWith(".d"))).map(path => [path, statSync(path).mtimeMs]));

/** `run`, and what each build it ran left. It changes no command and no result, and a dependency file it can't read stops nothing but the receipt. */
export function watchBuilds(run: RunCommand): { run: RunCommand; builds: readonly Build[] } {
  const builds: Build[] = [];
  const known = new Map<string, { written: number; files: string[] }>();
  const filesOf = async (held: ContainedWrites, path: string, written: number) => {
    const last = known.get(path);
    if (last?.written === written) return last.files;
    const text = (await held.read(path))?.text;
    if (text === undefined) throw new Error(`the dependency file ${printedPath(path)} is gone`);
    const files = readRustDepInfo(text);
    known.set(path, { written, files });
    return files;
  };
  return {
    builds,
    run: async (argv, options) => {
      const at = argv.indexOf("--target-dir");
      const target = at > 0 && argv[1] !== "clean" ? argv[at + 1] : undefined;
      if (target === undefined) return await run(argv, options);
      const before = await attempt(async () => existsSync(target) ? await holding(target, held => dependencyFiles(held, target)) : new Map<string, number>());
      const result = await run(argv, options);
      const left = await attempt(async () => existsSync(target) ? await holding(target, async held => {
        const files: DependencyFile[] = [];
        for (const [path, written] of await dependencyFiles(held, target)) {
          files.push({ files: await filesOf(held, path, written), written, rustc: ["deps", "out"].includes(basename(dirname(path))), fresh: !("problem" in before) && before.value.get(path) !== written });
        }
        return files;
      }) : []);
      const problem = "problem" in before ? before.problem : "problem" in left ? left.problem : undefined;
      builds.push({ verified: argv[1] === "verus" && result.exit_code === 0, cwd: options.cwd, target, left: "value" in left ? left.value : [], ...problem === undefined ? {} : { problem } });
      return result;
    },
  };
}

/** What `work` gives, or why it failed: reading what a build left never fails the account. */
async function attempt<T>(work: () => Promise<T>): Promise<{ value: T } | { problem: string }> {
  try {
    return { value: await work() };
  } catch (error) {
    return { problem: error instanceof Error ? error.message : String(error) };
  }
}

/** The folder of the account's copy of the build that `cwd` is in (account.ts's copyBuild), or undefined when it is in none. */
function copyRoot(cwd: string): string | undefined {
  for (let dir = cwd; dirname(dir) !== dir; dir = dirname(dir)) if (basename(dir).startsWith("pdd-kit-verus-copy-")) return dir;
  return undefined;
}

/**
 * The packages that are folders, never a registry's or a repository's, of the build of the crate at `crate`: `all` it can
 * hold, its own and each it depends on, however deep; and `always`, those it depends on in every build, for no one
 * platform, test or build script.
 */
function pathPackages(crate: string, metadata: CargoMetadata): { all: CargoPackage[]; always: CargoPackage[] } {
  const members = metadata.packages.filter(entry => entry.id === undefined || (metadata.workspace_members ?? []).includes(entry.id));
  const here = members.filter(entry => entry.manifest_path !== undefined && realPathAsStored(dirname(entry.manifest_path)) === crate);
  const own = here.length > 0 ? here : members;
  const nodes = new Map((metadata.resolve?.nodes ?? []).map(node => [node.id, node.deps ?? []]));
  type Dependency = (typeof nodes extends Map<string, infer Dependencies> ? Dependencies : never)[number];
  const reach = (from: readonly CargoPackage[], takes: (dependency: Dependency) => boolean) => {
    const reached = new Set<string | undefined>();
    const queue = from.map(entry => entry.id);
    while (queue.length > 0) {
      const id = queue.pop();
      if (reached.has(id)) continue;
      reached.add(id);
      if (id !== undefined) queue.push(...(nodes.get(id) ?? []).filter(takes).map(dependency => dependency.pkg));
    }
    return metadata.packages.filter(entry => entry.source == null && reached.has(entry.id));
  };
  const everywhere = ({ dep_kinds }: Dependency) => dep_kinds === undefined || dep_kinds.some(({ kind, target }) => kind == null && target == null);
  // The account builds only the packages Verus verifies.
  const verified = own.filter(entry => entry.metadata?.verus?.verify === true);
  return { all: reach(own, () => true), always: reach(verified, everywhere).filter(entry => !verified.includes(entry)) };
}

/**
 * Where Cargo and rustup look for what decides how the crate at `crate` builds, in the project at `root`: their settings,
 * with each file one includes; each manifest above a package that is a folder, one of which may be the workspace it
 * inherits from; and a build script no package has yet.
 */
async function settingsSought(crate: string, manifests: readonly string[], root: string): Promise<string[]> {
  const project = await containedFolder(root);
  const text = async (path: string) => inside(path, root) ? (await project.read(path).catch(() => undefined))?.text ?? "" : "";
  try {
    const configs = foldersUp(crate, root).flatMap(dir => ["config.toml", "config"].map(name => join(dir, ".cargo", name)));
    // An included file is named by a string that ends in .toml, from the folder of the file that names it.
    for (const config of configs) {
      for (const name of readTomlStrings(await text(config)).filter(name => name.endsWith(".toml"))) {
        const included = resolve(dirname(config), name);
        if (!configs.includes(included)) configs.push(included);
      }
    }
    const workspaces: string[] = [];
    for (const manifest of manifests) {
      const folder = dirname(manifest);
      workspaces.push(join(folder, "build.rs"), ...foldersUp(folder, root).map(dir => join(dir, "Cargo.toml")));
      const [named] = readTomlStrings(/^\s*(?:package\s*\.\s*)?["']?workspace["']?\s*=\s*(["'].*)$/m.exec(await text(manifest))?.[1] ?? "");
      if (named !== undefined) workspaces.push(resolve(folder, named, "Cargo.toml"));
    }
    return [...configs, ...nearestPlaces(["rust-toolchain.toml", "rust-toolchain"], crate, root), ...workspaces];
  } finally {
    project.close();
  }
}

/**
 * The files the account's `builds` of the crate at `opened` read: each that rustc names, a file read in a copy of the
 * build by its place in the project; what a build script told Cargo it depends on; the manifest of each package that is
 * a folder, as `metadata`, cargo's metadata of the build graph, lists them; and the lockfile and settings Cargo and
 * rustup look for in the project at `root` (settingsSought). The target folder also holds what earlier builds left, of
 * this checkout's other crates too, so a dependency file no build here wrote counts only when it is of a package of the
 * graph as it is now, and as Cargo would use it: Cargo compiles a crate again when a file of it is gone or newer than its
 * last build.
 */
export async function verusReads(builds: readonly Build[], opened: string, metadata: CargoMetadata, root: string): Promise<FilesRead> {
  const crate = realPathAsStored(opened);
  const top = realPathAsStored(root);
  const workspace = metadata.workspace_root ?? crate;
  const { base } = buildFolders(crate, metadata);
  const { all: packages, always } = pathPackages(crate, metadata);
  // Each root file by one spelling, since on Windows a path can mix both separators.
  const rootsOf = (entries: readonly CargoPackage[]) => entries.flatMap(entry => entry.targets ?? []).flatMap(entry => entry.src_path === undefined ? [] : [resolve(entry.src_path)]);
  const roots = new Set(rootsOf(packages));
  const compiled = new Set<string>();
  const watched = new Set<string>();
  for (const { verified, cwd, target, left, problem } of builds) {
    const copy = copyRoot(cwd);
    // A crate of the account's own, such as one that asks which vstd a new crate gets.
    if (copy === undefined && !inside(cwd, base)) continue;
    if (problem !== undefined) throw new Error(`the files the crate is compiled from can't be told: ${problem}`);
    if (verified && !left.some(file => file.fresh && file.rustc)) throw new Error("rustc left no dependency file of a build Verus verified, so the files the crate is compiled from can't be told");
    // rustc names a workspace's own files from its root, where Cargo runs it, and any other by its full path.
    const placed = (file: string) => !isAbsolute(file) ? `${workspace}${sep}${file}` : copy !== undefined && [sep, "/"].some(end => file.startsWith(`${copy}${end}`)) ? `${base}${file.slice(copy.length)}` : file;
    for (const { files, written, rustc, fresh } of left) {
      const paths = files.map(placed);
      const used = () => copy === undefined && rustc && paths.some(path => roots.has(resolve(path)))
        && paths.map(statAt).every(found => typeof found === "object" && found.mtimeMs <= written);
      if (fresh || used()) for (const path of paths) if (!inside(path, target)) (rustc ? compiled : watched).add(path);
    }
  }
  if (compiled.size === 0) throw new Error("rustc left no dependency file, so the files the crate is compiled from can't be told");
  // Every build holds the packages the crate always depends on, so one with no dependency file here was read some way this
  // doesn't know: its files are never just left out.
  const known = new Set([...compiled].map(path => resolve(path)));
  for (const entry of always) {
    const library = rootsOf([{ ...entry, targets: entry.targets?.filter(target => target.kind.some(kind => kind.endsWith("lib") || kind === "proc-macro")) }]);
    if (library.length > 0 && !library.some(path => known.has(path))) throw new Error(`rustc left no dependency file of the package ${entry.name}, so the files the crate is compiled from can't be told`);
  }
  const read = [...compiled];
  const manifests = packages.flatMap(entry => entry.manifest_path ?? []);
  const sought = [join(workspace, "Cargo.toml"), join(workspace, "Cargo.lock"), ...manifests, ...await settingsSought(crate, manifests, top)];
  // What only Cargo names, a build script may watch, and a file of it needn't be there. A folder stands for what git reads
  // in it, whose every change the fingerprint shows: an ignored file there may be a secret, or a tool's own, that no
  // script reads.
  for (const path of watched) {
    if (compiled.has(path)) continue;
    const found = statAt(path);
    if (typeof found === "object" && found.isDirectory()) read.push(path);
    else sought.push(path);
  }
  return { read, sought };
}
