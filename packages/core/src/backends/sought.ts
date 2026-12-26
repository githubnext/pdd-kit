import { existsSync } from "node:fs";
import { dirname, join, relative } from "node:path";

import { leavesFolder } from "../leaves-folder.ts";

/**
 * The places a tool looks for the nearest file named one of `names`: in `folder`, then in each folder above it up to
 * `top`, the project's, and no further than the first that holds one. A file put at an earlier place later would be read
 * in place of the one there now.
 */
export function nearestPlaces(names: readonly string[], folder: string, top: string): string[] {
  const places: string[] = [];
  for (const dir of foldersUp(folder, top)) {
    const here = names.map(name => join(dir, name));
    places.push(...here);
    if (here.some(path => existsSync(path))) break;
  }
  return places;
}

/** `folder` and each folder above it up to `top`; none when it is outside `top`. */
export function foldersUp(folder: string, top: string): string[] {
  const folders: string[] = [];
  for (let dir = folder; !leavesFolder(relative(top, dir)); dir = dirname(dir)) {
    folders.push(dir);
    if (dirname(dir) === dir) break;
  }
  return folders;
}
