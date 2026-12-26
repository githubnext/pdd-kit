import { delimiter } from "node:path";

import { printedText } from "../workflows/lib/printed-path.ts";
import { whole } from "./whole.ts";

/** One Lean module's name as `lake query` prints it: names with a dot between, one that isn't plain between `«` and `»`. */
const moduleName = /^(?:«[^«»]+»|[^.«»\s]+)(?:\.(?:«[^«»]+»|[^.«»\s]+))*$/u;

/** The modules `lake query +<module>:transImports` lists, one a line, each as the names its path is made of. It throws on a line that names none. */
export function readLakeModules(output: string): string[][] {
  const modules = new Map<string, string[]>();
  const unread: string[] = [];
  for (const line of output.split(/\r?\n/)) {
    if (line === "") continue;
    if (moduleName.test(line)) modules.set(line, [...line.matchAll(/«([^«»]+)»|[^.«»]+/gu)].map(part => part[1] ?? part[0]));
    else unread.push(`"${printedText(line)}" isn't a module's name`);
  }
  return whole("lake query's list of modules", [...modules.values()], unread);
}

/** Node's program that prints where Lake has Lean look, as readLeanPlaces reads it. */
export const leanPlacesProgram = "process.stdout.write(JSON.stringify([process.env.LEAN_SRC_PATH, process.env.LEAN_SYSROOT]))";

/** Where Lake has Lean look, from what `lake env node -e` with {@link leanPlacesProgram} prints: each folder of sources, and the toolchain. It throws when Lake names no toolchain. */
export function readLeanPlaces(output: string): { sources: string[]; toolchain: string } {
  const [sources, toolchain] = JSON.parse(output) as [string | null, string | null];
  if (typeof toolchain !== "string") throw new Error("lake env names no Lean toolchain");
  return { sources: [...new Set((sources ?? "").split(delimiter).filter(Boolean))], toolchain };
}
