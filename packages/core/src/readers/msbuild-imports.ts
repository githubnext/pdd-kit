import { isAbsolute } from "node:path";

import { printedText } from "../workflows/lib/printed-path.ts";
import { whole } from "./whole.ts";

/** The line MSBuild's preprocessor opens and closes each file's header with: 140 of them, long enough that no comment of a project's own is one. */
const rule = /^={140}$/;

/**
 * The project files MSBuild read, from what `msbuild -preprocess` writes: the project with each file it imports put in
 * its place. A header between two rules of `=` names, on its last line, by its full path, the file the lines after it come
 * from, or closes an import with `</Import>` alone. It throws on any other header, on one that isn't closed, and on a text
 * that names no file.
 */
export function readMsbuildImports(text: string): string[] {
  const records = new Set<string>();
  const unread: string[] = [];
  let header: string[] | undefined;
  for (const line of text.replace(/^\uFEFF/, "").split(/\r?\n/)) {
    if (!rule.test(line)) header?.push(line);
    else if (header === undefined) header = [];
    else {
      const said = header;
      header = undefined;
      const file = said.findLast(entry => entry.trim() !== "")?.trim();
      if (file === "</Import>") continue;
      if (file === undefined || !isAbsolute(file)) unread.push(`a header names no file: "${printedText(said.join(" ").trim())}"`);
      else records.add(file);
    }
  }
  if (header !== undefined) unread.push("its last header isn't closed");
  if (records.size === 0) unread.push("it names no file");
  return whole("the project MSBuild put together", [...records], unread);
}

/** The full path `msbuild -getProperty:<name>` prints for one property, on its last line, after what `dotnet` says on its first use. It throws when that is no full path. */
export function readMsbuildProperty(text: string): string {
  const value = text.trim().split(/\r?\n/).at(-1)!.trim();
  if (!isAbsolute(value)) throw new Error(`MSBuild named no full path: "${printedText(value)}"`);
  return value;
}
