/**
 * Which of the files a gate's run read a receipt must bind, so that no later change to one goes unseen: the project's
 * own. A file of an installed toolchain, or of a dependency folder a lockfile pins, isn't one, but the lockfile is.
 * Loaded only once a gate has passed, so no status line or hook loads it.
 */
import { existsSync, lstatSync, readlinkSync } from "node:fs";
import { homedir } from "node:os";
import { basename, dirname, isAbsolute, join, parse, posix, relative, resolve, sep } from "node:path";

import { fromRelative } from "../path-rules.ts";
import { toolsHome } from "../backends/tools-home.ts";
import type { FilesRead } from "../backends/types.ts";
import { realPathAsStored } from "../workflows/lib/repository-paths.ts";
import { statAt } from "./project-files.ts";

/** The folders a package manager fills from a lockfile beside them, each with the names that lockfile goes by, and those of the file that makes a folder in it a package. */
const dependencyFolders: readonly { folder: string; locks: readonly string[]; manifests: readonly string[] }[] = [
  { folder: "node_modules", manifests: ["package.json"], locks: ["package-lock.json", "npm-shrinkwrap.json", "pnpm-lock.yaml", "yarn.lock", "bun.lock", "bun.lockb"] },
  { folder: ".lake/packages", manifests: ["lakefile.lean", "lakefile.toml"], locks: ["lake-manifest.json"] },
];

/** `path` from `folder`, with `/` between names, or undefined when it is outside. */
const below = (folder: string, path: string) => {
  const from = relative(folder, path);
  return fromRelative(from, isAbsolute(from), sep);
};

/** The first names of `path` that name one package in a dependency folder: `foo`, or `@scope/foo`. */
const packageOf = (path: string) => path.split("/").slice(0, path.startsWith("@") ? 2 : 1).join("/");

const realOf = (path: string): string | undefined => {
  try {
    return realPathAsStored(path);
  } catch {
    return undefined;
  }
};

/** Where a file put at `path`, which holds none, would really be: below the nearest folder there is, its links followed. */
function placeFor(path: string): string {
  const real = realOf(path);
  return real !== undefined || dirname(path) === path ? real ?? path : join(placeFor(dirname(path)), basename(path));
}

/**
 * The folders whose files an installer put there, not the project: those of the tools that ran (`tools`), PDD Kit's tools, the caches of Cargo, rustup, elan
 * and NuGet, a PAL checkout the person named, and the system's own. One that holds the project itself, as /opt can, is
 * left out, since what is beside the project there may be the person's code.
 */
function installedFolders(top: string, tools: readonly string[], env: NodeJS.ProcessEnv): string[] {
  const cargo = env.CARGO_HOME || join(homedir(), ".cargo");
  const system = process.platform === "win32"
    ? [env.SystemRoot, env.ProgramFiles, env["ProgramFiles(x86)"]]
    : ["/usr/include", "/usr/lib", "/usr/lib32", "/usr/lib64", "/usr/libexec", "/usr/share", "/usr/local/include", "/usr/local/lib", "/usr/local/share", "/usr/local/Cellar", "/lib", "/opt", "/nix/store", "/home/linuxbrew/.linuxbrew", "/Library/Developer", "/Applications", "/System"];
  const folders = [
    ...tools, toolsHome(env), join(cargo, "registry"), join(cargo, "git"), env.RUSTUP_HOME || join(homedir(), ".rustup"), env.ELAN_HOME || join(homedir(), ".elan"),
    env.NUGET_PACKAGES || join(homedir(), ".nuget", "packages"), env.DOTNET_ROOT, env.PDD_KIT_PAL_HOME, env.PDD_KIT_PALCS_HOME, ...system,
  ];
  return folders.flatMap(folder => (folder ? realOf(folder) : undefined) ?? []).filter(folder => below(folder, top) === undefined);
}

const isLink = (path: string) => {
  try {
    return lstatSync(path).isSymbolicLink();
  } catch {
    return false;
  }
};

/**
 * The links `path` is reached through, each by its place with no link left on the way to it. `path` is walked name by
 * name as the system does it, so a `..` after a link leaves the folder the link leads to, but on Windows, which settles
 * each `..` of a path by its names alone before it follows any link.
 */
function linksTo(path: string, linkAt: (path: string) => string | undefined): string[] {
  const links: string[] = [];
  const namesOf = (text: string) => text.split(sep === "\\" ? /[\\/]/ : "/").filter(name => name !== "" && name !== ".");
  const { root } = parse(path);
  let at = root;
  const names = namesOf((sep === "\\" ? resolve(path) : path).slice(root.length));
  while (names.length > 0) {
    const name = names.shift()!;
    if (name === "..") { at = dirname(at); continue; }
    const place = join(at, name);
    const target = linkAt(place);
    if (target === undefined) { at = place; continue; }
    // As many links as the system itself follows, on any system, before it calls the path a loop.
    if (links.push(place) > 64) return links;
    const start = isAbsolute(target) ? parse(target).root : "";
    if (start !== "") at = start;
    names.unshift(...namesOf(target.slice(start.length)));
  }
  return links;
}

/** The files of a run a receipt binds, from the project's top with `/` between names, the places of the project it found nothing at, and the files that are neither the project's nor installed. */
export interface FilesToBind { files: string[]; absent: string[]; outside: string[] }

/**
 * Of what a run read and the places it looked (`given`, see FilesRead), what its receipt binds in the project at `root`:
 * each file of the project where it really is, each link in the project it was reached through, whose change would lead
 * elsewhere, and each lockfile that pins a file of a dependency folder, even one linked from elsewhere. A file of such a
 * folder that no lockfile pins is bound itself. `absent` are the places in the project that hold nothing, where a file
 * put later would be read. `outside` are the files that are neither the project's nor installed, which no fingerprint of
 * the project reads. Git's own folders, `gitFolders` and any named `.git`, hold no source, whatever stamps a version from
 * them.
 */
export function filesToBind(root: string, given: FilesRead, gitFolders: readonly string[] = [], env: NodeJS.ProcessEnv = process.env): FilesToBind {
  const top = realPathAsStored(root);
  const installed = installedFolders(top, given.tools ?? [], env);
  const files = new Set<string>();
  const absent = new Set<string>();
  const outside = new Set<string>();
  const targets = new Map<string, string | undefined>();
  const linkAt = (path: string) => {
    if (!targets.has(path)) targets.set(path, isLink(path) ? readlinkSync(path) : undefined);
    return targets.get(path);
  };
  const within = (folders: readonly string[], path: string) => folders.some(folder => below(folder, path) !== undefined);
  const placeOf = (path: string) => below(top, path) ?? below(root, path);
  // A worktree can sit in the folder of its own repository's git, so only what is below the project's top is told by name.
  const gits = gitFolders.filter(folder => below(folder, top) === undefined);
  const isGits = (path: string) => within(gits, path) || /(?:^|[\\/])\.git(?:[\\/]|$)/.test(placeOf(path) ?? path);
  /** The dependency folder that holds `path`, or is it, from the top, and the lockfile that pins what it holds, when one does. */
  const dependencyOf = (path: string): { folder: string; manifests: readonly string[]; lock?: string } | undefined => {
    for (const { folder, locks, manifests } of dependencyFolders) {
      const at = `/${path}/`.indexOf(`/${folder}/`);
      if (at < 0) continue;
      for (let dir = path.slice(0, Math.max(0, at - 1)); ; dir = posix.dirname(dir)) {
        const lock = locks.map(name => posix.join(dir, name)).find(name => existsSync(join(top, name)));
        if (lock !== undefined) return { folder: path.slice(0, at + folder.length), manifests, lock };
        if (dir === "" || dir === ".") return { folder: path.slice(0, at + folder.length), manifests };
      }
    }
    return undefined;
  };
  /** Whether `path`, from the top, is in PDD Kit's own installs in the project, which it checks against its pins. */
  const isVendored = (path: string) => path.startsWith(".pdd-kit/vendor/");
  /** Binds what is at `path`, from the top, or what pins it. */
  const bind = (path: string) => {
    if (isVendored(path)) return;
    files.add(dependencyOf(path)?.lock ?? path);
  };
  const isPackage = (folder: string, manifests: readonly string[]) => manifests.some(name => existsSync(join(folder, name)));
  /** Each dependency folder beside or above a file of the project that is a link out of it, by where it leads, with what makes a package in it and its lockfile. */
  const linked = new Map<string, { manifests: readonly string[]; lock: string }>();
  const searched = new Set<string>();
  const findLinked = (path: string) => {
    for (let dir = posix.dirname(path); !searched.has(dir); dir = posix.dirname(dir)) {
      searched.add(dir);
      for (const { folder } of dependencyFolders) {
        const place = posix.join(dir, folder);
        const real = realOf(join(top, place));
        // One that leads to a folder around the project is no place packages are kept.
        if (real === undefined || below(top, real) !== undefined || below(real, top) !== undefined) continue;
        const found = dependencyOf(place);
        if (found?.lock !== undefined) linked.set(real, { manifests: found.manifests, lock: found.lock });
      }
    }
  };
  /**
   * The lockfile that pins `real`, outside the project, read as `path`: it is in a package of a dependency folder linked
   * from the project; or in one a dependency folder links alone from a package manager's store, which keeps each package
   * in a `node_modules` of its own, as no person's own folder is.
   */
  const lockOutside = (path: string, real: string): string | undefined => {
    for (const [folder, { manifests, lock }] of linked) {
      const inside = below(folder, real);
      if (inside !== undefined && packageOf(inside) !== inside && isPackage(join(folder, packageOf(inside)), manifests)) return lock;
    }
    const from = placeOf(path);
    const through = from === undefined ? undefined : dependencyOf(from);
    if (from === undefined || through?.lock === undefined) return undefined;
    const name = packageOf(from.slice(through.folder.length + 1));
    const kept = realOf(join(top, through.folder, name));
    return kept !== undefined && below(kept, real) !== undefined && isPackage(kept, through.manifests) && /[\\/]node_modules[\\/](?:@[^\\/]+[\\/])?[^\\/]+$/.test(kept) ? through.lock : undefined;
  };
  const isFolder = (path: string) => {
    const found = statAt(path);
    return typeof found === "object" && found.isDirectory();
  };
  const read = new Set(given.read);
  for (const path of given.sought) {
    if (isGits(path)) continue;
    const found = statAt(path);
    if (found !== "none") {
      if (found === "unreadable" || !found.isDirectory()) read.add(path);
      continue;
    }
    const real = placeFor(path);
    const place = below(top, real);
    if (place !== undefined && !isVendored(place) && !isGits(real) && !within(installed, real) && dependencyOf(place) === undefined) absent.add(place);
  }
  for (const path of read) if (placeOf(path) !== undefined) findLinked(placeOf(path)!);
  for (const path of read) {
    const real = realOf(path);
    if (isGits(path) || (real !== undefined && isGits(real))) continue;
    const inside = real === undefined ? placeOf(path) : below(top, real);
    if (real !== undefined && within(installed, real)) { /* A tool's own file, wherever its folder is. */ }
    else if (inside !== undefined) { if (real === undefined || !isFolder(real)) bind(inside); }
    else {
      const lock = real === undefined ? undefined : lockOutside(path, real);
      if (lock === undefined) outside.add(real ?? path);
      else files.add(lock);
    }
    if (real === undefined || real === path) continue;
    for (const link of linksTo(path, linkAt)) {
      const place = below(top, link);
      if (place !== undefined) bind(place);
    }
  }
  return { files: [...files].sort(), absent: [...absent].sort(), outside: [...outside].sort() };
}
