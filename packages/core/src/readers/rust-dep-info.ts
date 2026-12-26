import { printedText } from "../workflows/lib/printed-path.ts";
import { whole } from "./whole.ts";

/** Splits a rule's prerequisites at each space no backslash escapes, and undoes the escapes, the only ones rustc and Cargo write: any other blank is part of a name. */
const names = (text: string) => (text.match(/(?:\\ |[^ ])+/g) ?? []).map(unescaped);
const unescaped = (name: string) => name.replaceAll("\\ ", " ");

/**
 * The files a compile read, from the dependency file rustc or Cargo wrote of it: every prerequisite of its rules, as
 * written. Both write `target: file file…`, a space in a name as `\ `; rustc then
 * writes a rule with no prerequisite for each file, and comments that name the environment it read. When those rules
 * are there, they must name the same files. It throws on a line that isn't one of theirs, on rules that disagree, and on a
 * text with no rule, so no file is dropped.
 */
export function readRustDepInfo(text: string): string[] {
  const files = new Set<string>();
  const alone = new Set<string>();
  const unread: string[] = [];
  let rules = 0;
  for (const line of text.split(/\r?\n/)) {
    if (line.trim() === "" || line.startsWith("#")) continue;
    const at = line.indexOf(": ");
    if (at > 0) {
      rules++;
      for (const name of names(line.slice(at + 2))) files.add(name);
    } else if (line.endsWith(":") && line.length > 1) alone.add(unescaped(line.slice(0, -1)));
    else unread.push(`"${printedText(line)}" isn't a rule`);
  }
  if (rules === 0) unread.push("it holds no rule that names a file");
  if (alone.size > 0) {
    for (const name of new Set([...files, ...alone])) if (!files.has(name) || !alone.has(name)) unread.push(`its rules don't agree on "${printedText(name)}"`);
  }
  return whole("a dependency file of rustc's", [...files], unread);
}
