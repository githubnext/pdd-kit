/**
 * Opening a file of the project's without following a link, where the native module's folder handle isn't at hand.
 */
import { constants, lstatSync, readlinkSync, statSync, type BigIntStats, type Stats } from "node:fs";
import { lstat, open, readlink, type FileHandle } from "node:fs/promises";
import { dirname, resolve } from "node:path";

import { printedPath } from "../workflows/lib/printed-path.ts";

const gone = (error: unknown) => ["ENOENT", "ENOTDIR"].includes((error as NodeJS.ErrnoException).code ?? "");

/** Whether the nearest thing there is at or above `path` is a link that leads only to links: Windows says nothing is there, where other systems name the loop. */
function belowLoop(path: string): boolean {
  let at = path;
  const passed = new Set<string>();
  for (;;) {
    try {
      if (!lstatSync(at).isSymbolicLink()) return false;
      if (passed.has(at)) return true;
      passed.add(at);
      at = resolve(dirname(at), readlinkSync(at));
    } catch {
      if (passed.size > 0 || dirname(at) === at) return false;
      at = dirname(at);
    }
  }
}

/**
 * What is at `path`, its links followed, or a link that leads nowhere as itself: "none" when nothing is there, as below
 * something that is no folder, and "unreadable" when the system won't say, for a folder no one may enter or a loop of links.
 */
export function statAt(path: string): Stats | "none" | "unreadable" {
  for (const look of [statSync, lstatSync]) {
    try {
      return look(path);
    } catch (error) {
      if (!gone(error)) return "unreadable";
    }
  }
  return belowLoop(path) ? "unreadable" : "none";
}

/** A path below the project's root is reached through a link, `link`, on the way to it, so what is there isn't read. */
export class ReachedThroughLink extends Error {
  readonly link: string;
  constructor(path: string, link: string) {
    super(`${printedPath(path)} is reached through the link ${printedPath(link)}, so it isn't read`);
    this.link = link;
  }
}

/** What is at a path below the project's root, looked at without following a link. */
export type Opened =
  | { kind: "missing" | "folder" | "other" }
  | { kind: "link"; target: string }
  | { kind: "file"; handle: FileHandle; found: BigIntStats };

/**
 * What is at `path`, below the project's root `root`, opened first and then looked at, never through a link: a link on
 * the way below `root` throws {@link ReachedThroughLink} (one above it, as macOS's /var, is the person's own); the open follows no link at
 * `path` where the system can refuse one, and a link there is named by its target's text; the file opened must be the
 * one `path` holds, looked at without following a link (Windows has no refusing open), by device and number. A
 * regular file comes back open, for the caller to read and close. Any error but a missing path throws.
 */
export async function openBelow(root: string, path: string): Promise<Opened> {
  for (let folder = dirname(path); folder.length > root.length; folder = dirname(folder)) {
    const found = await lstat(folder).catch((error: unknown) => {
      if (gone(error)) return undefined;
      throw error;
    });
    if (found?.isSymbolicLink()) throw new ReachedThroughLink(path, folder);
  }
  let handle: FileHandle;
  try {
    handle = await open(path, constants.O_RDONLY | (constants.O_NOFOLLOW ?? 0) | (constants.O_NONBLOCK ?? 0));
  } catch (error) {
    const code = (error as NodeJS.ErrnoException).code;
    if (gone(error)) return { kind: "missing" };
    if (code === "EISDIR") return { kind: "folder" };
    if (code === "ELOOP" || code === "EMLINK") return { kind: "link", target: await readlink(path) };
    throw error;
  }
  try {
    const found = await handle.stat({ bigint: true });
    const named = await lstat(path, { bigint: true });
    if (named.isSymbolicLink()) {
      await handle.close();
      return { kind: "link", target: await readlink(path) };
    }
    if (found.dev !== named.dev || found.ino !== named.ino) throw new Error(`${printedPath(path)} changed while it was opened`);
    if (!found.isFile()) {
      await handle.close();
      return { kind: found.isDirectory() ? "folder" : "other" };
    }
    return { kind: "file", handle, found };
  } catch (error) {
    await handle.close().catch(() => undefined);
    throw error;
  }
}
