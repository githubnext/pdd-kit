import { resolve } from "node:path";

/** A dependency file read whole: the files its rule names, and each line it holds that can't be read as Make rules. */
export type Depfile = { records: string[]; unread: string[] };

/** Where a line's targets end: the first colon no backslash escapes with a blank or the line's end after it, so a drive letter's (`C:\`) never ends them. */
const separator = /(?<!\\):(?:\s|$)/;

/**
 * The files a compiler opened, from the dependency file `-MD -MF` had it write: every prerequisite of its rule, read
 * from `cwd`, Make's escapes undone; and each line that isn't what GCC or clang write. A `#line` directive or line marker
 * renames lines, never what the compiler opened.
 *
 * GCC and clang write one rule with prerequisites, and with -MP an empty rule for each header after it ("header.h:"),
 * which names no prerequisite. A line that isn't a rule, a second rule with prerequisites, a `$` that isn't Make's `$$`
 * escape, and a file with no rule at all are unread, so what the compiler opened can't be told from it.
 */
export function readDepfile(dependencies: string, cwd: string): Depfile {
  const unread: string[] = [];
  const lines = dependencies.replace(/\\\r?\n/g, " ").split(/\r?\n/).filter(line => line.trim());
  const rules = lines.filter(line => separator.test(line));
  unread.push(...lines.filter(line => !separator.test(line)).map(line => `"${line.trim()}" isn't a rule`));
  const [first, ...rest] = rules.map(line => line.slice(line.search(separator) + 1));
  if (first === undefined) unread.push("it holds no rule");
  unread.push(...rest.filter(rule => rule.trim()).map(rule => `a second rule names "${rule.trim()}"`));
  const files: string[] = [];
  // Make escapes a space as "\ " (GCC a tab too, as "\" and the tab), a # as "\#" (each backslash before them doubled)
  // and $ as "$$", nothing else: the other backslashes of a Windows path are the path's own, and stay. The doubled backslashes that end a name before the space
  // after it are halved too; a prerequisite is a file, whose name never ends in a folder's backslash.
  const unescaped = (word: string) => word.replace(/\$\$/g, "$").replace(/(\\+)([ \t#])/g, (_, slashes: string, char: string) => "\\".repeat(slashes.length >> 1) + char)
    .replace(/\\+$/, slashes => "\\".repeat(slashes.length >> 1));
  for (const word of first?.match(/(?:\\.|[^\s\\])+/g) ?? []) {
    if (/\$(?!\$)/.test(word.replace(/\$\$/g, ""))) unread.push(`"${word}" holds a $ that isn't Make's $$ escape`);
    else files.push(resolve(cwd, unescaped(word)));
  }
  return { records: files, unread };
}
