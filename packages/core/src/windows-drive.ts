import { closeSync, constants, existsSync, openSync, readFileSync } from "node:fs";
import { homedir } from "node:os";
import { basename, dirname, isAbsolute, join, resolve } from "node:path";

import { hasOption, isWindowsDrive } from "./mount-rules.ts";
import { toolsHome } from "./backends/tools-home.ts";
import { printedPath } from "./workflows/lib/printed-path.ts";
import { realPathAsStored } from "./workflows/lib/repository-paths.ts";

/**
 * Finds the folders pdd-kit works in that sit on a Windows drive under WSL, and says what that costs and how to move
 * them. Which mount a path is on is the kernel's answer: the mount ID `/proc/self/fdinfo` gives the path opened, whose
 * line of `/proc/self/mountinfo` names the mount, so overmounts, hidden mounts, binds and namespaces need no rule of their
 * own. mount-rules.ts, which LemmaScript proves, decides whether that mount is a Windows drive. It imports only Node's
 * own modules and files that do, so `pdd-kit setup` can load it without `node_modules`.
 */

/** One line of mountinfo: the mount's ID, where it is mounted, its file system's type and super options, and its source, such as `C:\` for drive C:. */
export interface MountLine {
  id: number;
  mountPoint: string;
  fsType: string;
  superOptions: string;
  source: string;
}

/** A mountinfo field with its octal escapes undone: the kernel writes a space, tab, newline and backslash as `\040`, `\011`, `\012` and `\134`. */
export function unescapeField(text: string): string {
  return text.replace(/\\([0-7]{3})/g, (_, octal: string) => String.fromCharCode(parseInt(octal, 8)));
}

/**
 * The mounts `mountinfo`, the text of Linux's `/proc/self/mountinfo`, lists. The first field is the mount's ID and the
 * fifth its mount point; after the optional fields, ` - ` comes before the type, the source and the super options. Every
 * space inside a field is escaped, so ` - ` only ever separates. A line without it is skipped.
 */
export function mountLines(mountinfo: string): MountLine[] {
  const lines: MountLine[] = [];
  for (const line of mountinfo.split("\n")) {
    const separator = line.indexOf(" - ");
    if (separator < 0) continue;
    const fields = line.slice(0, separator).split(" ");
    const id = Number(fields[0]);
    const mountPoint = fields[4];
    const [fsType, source, superOptions = ""] = line.slice(separator + 3).split(" ");
    if (!Number.isSafeInteger(id) || mountPoint === undefined || fsType === undefined || source === undefined) continue;
    lines.push({ id, mountPoint: unescapeField(mountPoint), fsType, superOptions, source: unescapeField(source) });
  }
  return lines;
}

/**
 * `path` with every link followed, read from its nearest folder that exists, which is on the mount anything made at
 * `path` will be on. The path is read as the kernel reads it, each link followed before the `..` after it, and only by
 * the system's own lookup: for a path that doesn't exist yet, Node's own reading can follow such a link for ever.
 */
export function existingRealPath(path: string): string | undefined {
  let at = isAbsolute(path) ? path : `${process.cwd()}/${path}`;
  for (;;) {
    try {
      return realPathAsStored(at, true);
    } catch {
      const up = dirname(at);
      if (up === at) return undefined;
      at = up;
    }
  }
}

/** A folder pdd-kit works in, and what it is to the person, such as "the project" or "TMPDIR". */
export interface Place {
  what: "project" | "lake" | "tools" | "temp" | "work";
  path: string;
}

/** A place on a Windows drive: where it really is, the drive's source and mount point, and whether the drive keeps Linux permissions (`metadata`). */
export interface DrivePlace extends Place {
  real: string;
  source: string;
  mountPoint: string;
  metadata: boolean;
}

/** The text of `/proc/self/mountinfo`, or undefined off Linux or when it can't be read. */
export function readMountinfo(platform: NodeJS.Platform = process.platform): string | undefined {
  if (platform !== "linux") return undefined;
  try {
    return readFileSync("/proc/self/mountinfo", "utf8");
  } catch {
    return undefined;
  }
}

/**
 * The ID of the mount `path`, a path with no links, is on, as the kernel gives it for the folder opened (`mnt_id` in
 * `/proc/self/fdinfo`), or undefined when it can't be read. For a file, it opens the folder that holds it, so an open
 * never waits on a pipe; the open only reads a folder, and creates nothing.
 */
export function mountIdOf(path: string): number | undefined {
  // Only a folder opens, read-only and without waiting, so nothing is checked first that could change before the open.
  const folderOnly = constants.O_RDONLY | constants.O_DIRECTORY | (constants.O_NONBLOCK ?? 0);
  let fd: number;
  try {
    fd = openSync(path, folderOnly);
  } catch (error) {
    if ((error as NodeJS.ErrnoException).code !== "ENOTDIR") return undefined;
    try {
      fd = openSync(dirname(path), folderOnly);
    } catch {
      return undefined;
    }
  }
  try {
    const id = /^mnt_id:\s*(\d+)$/m.exec(readFileSync(`/proc/self/fdinfo/${fd}`, "utf8"))?.[1];
    return id === undefined ? undefined : Number(id);
  } catch {
    return undefined;
  } finally {
    closeSync(fd);
  }
}

/**
 * Each of `places` that is on a Windows drive under WSL: the mount `mountId` gives its nearest existing folder, with
 * every link followed, is one by the line `mountinfo` holds for it. A place whose mount can't be read or has no line is
 * left out: nothing is guessed.
 */
export function onWindowsDrives(places: readonly Place[], mountinfo: string | undefined = readMountinfo(), mountId: (path: string) => number | undefined = mountIdOf): DrivePlace[] {
  if (mountinfo === undefined) return [];
  const lines = mountLines(mountinfo);
  const found: DrivePlace[] = [];
  for (const place of places) {
    const real = existingRealPath(place.path);
    if (real === undefined) continue;
    const id = mountId(real);
    const mount = id === undefined ? undefined : lines.find(line => line.id === id);
    if (mount === undefined || !isWindowsDrive(mount.fsType, mount.superOptions)) continue;
    found.push({ ...place, real, source: mount.source, mountPoint: mount.mountPoint, metadata: hasOption(mount.superOptions, "metadata") });
  }
  return found;
}

/**
 * The folders a backend's checks work in for the project at `root`: the project, the `.lake` of each of its Lake packages,
 * `lakePackages` as folders from `root` (the project itself unless given), the tools folder and TMPDIR.
 */
export function checkPlaces(root: string | undefined, lakePackages: readonly string[] = ["."], env: NodeJS.ProcessEnv = process.env): Place[] {
  return [
    ...root === undefined ? [] : [{ what: "project", path: root }, ...lakePackages.map((folder): Place => ({ what: "lake", path: join(root, folder, ".lake") }))] satisfies Place[],
    { what: "tools", path: toolsHome(env) },
    { what: "temp", path: temporaryFolder(env) },
  ];
}

/** The temporary folder a program started with `env` uses on Linux, as Node's `os.tmpdir()` reads it: TMPDIR, TMP, TEMP, else /tmp. */
export function temporaryFolder(env: NodeJS.ProcessEnv): string {
  let folder = env.TMPDIR || env.TMP || env.TEMP || "/tmp";
  while (folder.length > 1 && folder.endsWith("/")) folder = folder.slice(0, -1);
  return folder;
}

/** The top of the git checkout `cwd` is in, found by its `.git`, without running git; undefined outside one. */
export function checkoutOf(cwd: string): string | undefined {
  for (let at = resolve(cwd); ; at = dirname(at)) {
    if (existsSync(join(at, ".git"))) return at;
    if (dirname(at) === at) return undefined;
  }
}

const named: Record<Place["what"], string> = {
  project: "the project",
  lake: "a Lake package's .lake",
  tools: "pdd-kit's tools folder",
  temp: "TMPDIR",
  work: "mutate's --work",
};

/** `path` as Windows opens it in the WSL distribution `distro`: `\\wsl$\<distro>\home\me\trial`. */
const fromWindows = (path: string, distro: string | undefined) => `\\\\wsl$\\${distro || "<distribution>"}${path.replaceAll("/", "\\")}`;

/**
 * Whether the warning for `found` already says why a receipt can't be written: the project is on a drive mounted without
 * `metadata`, where no folder can be made private. On a drive with `metadata` it says nothing of receipts.
 */
export const explainsReceipts = (found: readonly DrivePlace[]): boolean => found.some(place => place.what === "project" && !place.metadata);

/** How to move `project`, a project on a Windows drive, into the Linux filesystem and still open it from Windows. */
const cloneAdvice = (project: DrivePlace, env: NodeJS.ProcessEnv) => {
  const name = basename(project.real);
  return `Clone the project into the Linux filesystem, such as ~/${printedPath(name)}, and open it from Windows as ${printedPath(fromWindows(join(homedir(), name), env.WSL_DISTRO_NAME))}.`;
};

/**
 * The warning for `found`, the places on a Windows drive, or undefined when there are none: which they are, what the
 * drive costs, and for each the fix: move the project into the Linux filesystem and open it from Windows over `\\wsl$`,
 * and keep the tools folder, TMPDIR and --work there too. A project on a drive mounted without `metadata` can't keep the
 * progress record's receipts, since a folder there can't be made private.
 */
export function windowsDriveWarning(found: readonly DrivePlace[], env: NodeJS.ProcessEnv = process.env): string | undefined {
  if (found.length === 0) return undefined;
  // A .lake inside a project on the drive is there because the project is.
  const shown = found.filter(place => place.what !== "lake" || !found.some(other => other.what === "project" && (place.real + "/").startsWith(other.real + "/")));
  const lines = [
    `pdd-kit: ${shown.length === 1 ? "this folder is" : "these folders are"} on a Windows drive, which WSL reaches through its 9P file server:`,
    ...shown.map(place => `  ${named[place.what]}: ${printedPath(place.real)} (${printedPath(place.source)} at ${printedPath(place.mountPoint)})`),
    "Every file read there crosses to Windows: one proof check took 229 s there instead of 46 s in the Linux filesystem.",
  ];
  const project = found.find(place => place.what === "project");
  if (project !== undefined && explainsReceipts(found)) {
    lines.push(`${printedPath(project.mountPoint)} is mounted without metadata, so a folder there can't be made private to you, and pdd-kit can't write the progress record's receipts in it: a check still runs, but its run can't count toward proved.`);
  }
  if (project !== undefined) lines.push(cloneAdvice(project, env));
  else if (found.some(place => place.what === "lake")) {
    lines.push("Keep each .lake in the Linux filesystem with its package: remove the link or mount that puts it on the Windows drive.");
  }
  if (found.some(place => place.what === "tools")) lines.push("Set PDD_KIT_TOOLS_HOME to a folder in the Linux filesystem, such as ~/.pdd-kit/tools, or unset it.");
  if (found.some(place => place.what === "temp")) lines.push("Set TMPDIR to a folder in the Linux filesystem, such as /tmp.");
  if (found.some(place => place.what === "work")) lines.push("Choose a --work in the Linux filesystem, such as ~/mutate-work.");
  return `${lines.join("\n")}\n`;
}

/**
 * Why no receipt can be written in the project at `root`, and the fix, when it is on a Windows drive mounted without
 * `metadata`; undefined anywhere else, a drive with `metadata` included, where a receipt may be written.
 */
export function receiptsRefusedBecause(root: string, env: NodeJS.ProcessEnv = process.env, mountinfo: string | undefined = readMountinfo(), mountId: (path: string) => number | undefined = mountIdOf): string | undefined {
  return explainsReceipts(onWindowsDrives([{ what: "project", path: root }], mountinfo, mountId)) ? receiptDriveHint(root, env, mountinfo, mountId) : undefined;
}

/**
 * The likely reason a receipt couldn't be written in the project at `root`, and the fix, when the project is on a
 * Windows drive; undefined when it isn't. On a drive mounted without `metadata`, every folder shows every permission
 * bit, so the private folder a receipt is staged in can't be made.
 */
export function receiptDriveHint(root: string, env: NodeJS.ProcessEnv = process.env, mountinfo: string | undefined = readMountinfo(), mountId: (path: string) => number | undefined = mountIdOf): string | undefined {
  const [project] = onWindowsDrives([{ what: "project", path: root }], mountinfo, mountId);
  if (project === undefined) return undefined;
  const why = project.metadata
    ? "where folders may not keep the Linux permissions that make the folder a receipt is staged in private to you"
    : "mounted without metadata, where every folder shows every permission bit, so the folder a receipt is staged in can't be made private to you";
  return `The project is on a Windows drive (${printedPath(project.source)} at ${printedPath(project.mountPoint)}), ${why}. ${cloneAdvice(project, env)}\n`;
}
