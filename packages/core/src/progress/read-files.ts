/**
 * Which of the files a gate's run read a receipt must bind, so that no later change to one goes unseen: the project's
 * own. A file of an installed toolchain, or of a dependency folder a lockfile pins, isn't one, but the lockfile is.
 * Loaded only once a gate has passed, so no status line or hook loads it.
 */
import { existsSync, lstatSync, readlinkSync } from "node:fs";
import { homedir } from "node:os";
import { dirname, isAbsolute, join, parse, posix, relative, sep } from "node:path";

import { fromRelative } from "../path-rules.ts";
import { toolsHome } from "../backends/tools-home.ts";
import { realPathAsStored } from "../workflows/lib/repository-paths.ts";

/** The folders a package manager fills from a lockfile beside them, each with the names that lockfile goes by. */
const dependencyFolders: readonly { folder: string; locks: readonly string[] }[] = [
  { folder: "node_modules", locks: ["package-lock.json", "npm-shrinkwrap.json", "pnpm-lock.yaml", "yarn.lock", "bun.lock", "bun.lockb"] },
  { folder: ".lake/packages", locks: ["lake-manifest.json"] },
];

/** `path` from `folder`, with `/` between names, or undefined when it is outside. */
const below = (folder: string, path: string) => {
  const from = relative(folder, path);
  return fromRelative(from, isAbsolute(from), sep);
};

const realOf = (path: string): string | undefined => {
  try {
    return realPathAsStored(path);
  } catch {
    return undefined;
  }
};

/**
 * The folders whose files an installer put there, not the project: PDD Kit's tools, the caches of Cargo, rustup, elan
 * and NuGet, a PAL checkout the person named, and the system's own. One that holds the project itself, as /opt can, is
 * left out, since what is beside the project there may be the person's code.
 */
function installedFolders(top: string, env: NodeJS.ProcessEnv): string[] {
  const cargo = env.CARGO_HOME || join(homedir(), ".cargo");
  const system = process.platform === "win32"
    ? [env.SystemRoot, env.ProgramFiles, env["ProgramFiles(x86)"]]
    : ["/usr/include", "/usr/lib", "/usr/lib32", "/usr/lib64", "/usr/libexec", "/usr/share", "/usr/local/include", "/usr/local/lib", "/usr/local/share", "/usr/local/Cellar", "/lib", "/opt", "/nix/store", "/home/linuxbrew/.linuxbrew", "/Library/Developer", "/Applications", "/System"];
  const folders = [
    toolsHome(env), join(cargo, "registry"), join(cargo, "git"), env.RUSTUP_HOME || join(homedir(), ".rustup"), env.ELAN_HOME || join(homedir(), ".elan"),
    env.NUGET_PACKAGES || join(homedir(), ".nuget", "packages"), env.DOTNET_ROOT, env.PDD_KIT_PAL_HOME, env.PDD_KIT_PALCS_HOME, ...system,
  ];
  return folders.flatMap(folder => (folder ? realOf(folder) : undefined) ?? []).filter(folder => below(folder, top) === undefined);
}

/**
 * The links `path` is reached through, each by its place with no link left on the way to it. `path` is walked name by
 * name as the system does it, so a `..` after a link leaves the folder the link leads to.
 */
function linksTo(path: string, linkAt: (path: string) => string | undefined): string[] {
  const links: string[] = [];
  const namesOf = (text: string) => text.split(sep === "\\" ? /[\\/]/ : "/").filter(name => name !== "" && name !== ".");
  const { root } = parse(path);
  let at = root;
  const names = namesOf(path.slice(root.length));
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

/**
 * Of `read`, the full paths of the files a run read, those the receipt binds, from the project's top at `root` with `/`
 * between names: each file of the project where it really is, each link in the project it was reached through, whose
 * change would lead elsewhere, and each lockfile that pins a file of a dependency folder. A file of such a folder that no
 * lockfile pins is bound itself. `outside` are the files that are neither the project's nor installed, which no
 * fingerprint of the project reads.
 */
export function filesToBind(root: string, read: readonly string[], env: NodeJS.ProcessEnv = process.env): { files: string[]; outside: string[] } {
  const top = realPathAsStored(root);
  const installed = installedFolders(top, env);
  const files = new Set<string>();
  const outside = new Set<string>();
  const targets = new Map<string, string | undefined>();
  const linkAt = (path: string) => {
    if (!targets.has(path)) targets.set(path, lstatSync(path, { throwIfNoEntry: false })?.isSymbolicLink() ? readlinkSync(path) : undefined);
    return targets.get(path);
  };
  /** The lockfile that pins `path`, a file of a dependency folder; undefined when none does, and "" when it is in no such folder. */
  const lockOf = (path: string): string | undefined => {
    for (const { folder, locks } of dependencyFolders) {
      const at = `/${path}`.indexOf(`/${folder}/`);
      if (at < 0) continue;
      for (let dir = path.slice(0, Math.max(0, at - 1)); ; dir = posix.dirname(dir)) {
        const lock = locks.map(name => posix.join(dir, name)).find(name => existsSync(join(top, name)));
        if (lock !== undefined || dir === "" || dir === ".") return lock;
      }
    }
    return "";
  };
  /** Binds what is at `path`, from the top, or what pins it. */
  const bind = (path: string) => {
    // PDD Kit's own installs in the project, which it checks against its pins.
    if (path.startsWith(".pdd-kit/vendor/")) return;
    files.add(lockOf(path) || path);
  };
  for (const path of new Set(read)) {
    const real = realOf(path);
    const inside = real === undefined ? below(top, path) ?? below(root, path) : below(top, real);
    if (inside !== undefined) bind(inside);
    else if (real === undefined || !installed.some(folder => below(folder, real) !== undefined)) outside.add(real ?? path);
    if (real === undefined || real === path) continue;
    for (const link of linksTo(path, linkAt)) {
      const place = below(top, link);
      if (place !== undefined) bind(place);
    }
  }
  return { files: [...files].sort(), outside: [...outside].sort() };
}
