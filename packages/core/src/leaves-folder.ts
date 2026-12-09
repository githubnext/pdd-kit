import { realpath } from "node:fs/promises";
import { isAbsolute, relative } from "node:path";

import { insideFolder } from "./mcp/protocol-rules.ts";

/**
 * Whether `relativePath`, what `path.relative(folder, path)` gives, leads out of `folder`: it is absolute, as for a path
 * on another drive, or its first segment, up to the first `/` or `\`, is `..` itself. A name that merely starts with
 * two dots, such as `..cache`, stays inside. It is the roots rule `pdd-kit mcp` proves, `insideFolder`, negated.
 */
export const leavesFolder = (relativePath: string): boolean => !insideFolder(relativePath, isAbsolute(relativePath));

/**
 * Whether `path`, followed through every link, is `folder`, followed through every link, or inside it: a link inside
 * `folder` that leads out of it doesn't count. False when either can't be resolved.
 */
export async function reallyInside(folder: string, path: string): Promise<boolean> {
  const [realFolder, real] = await Promise.all([realpath(folder).catch(() => undefined), realpath(path).catch(() => undefined)]);
  return realFolder !== undefined && real !== undefined && !leavesFolder(relative(realFolder, real));
}
