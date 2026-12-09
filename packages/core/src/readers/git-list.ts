/**
 * The reader of a NUL-separated listing git prints with `-z` (`git ls-files -z`, `git diff --name-only -z`): each entry
 * ends with a NUL, so a path is read exactly as git names it, whatever characters it holds. A listing that doesn't end
 * with a NUL was cut short, and an empty entry is none git prints, so each is unread rather than read as a path or as
 * nothing.
 */

/** The entries of a `-z` listing, in git's order, and each part of it that isn't one. */
export function readNulList(output: string): { records: string[]; unread: string[] } {
  if (output === "") return { records: [], unread: [] };
  const parts = output.split("\0");
  const last = parts.pop()!;
  const unread: string[] = [];
  if (last !== "") unread.push(`"${last}" ends the listing without a NUL, so it may be cut short`);
  const records: string[] = [];
  for (const [at, part] of parts.entries()) {
    if (part === "") unread.push(`entry ${at + 1} is empty, which git never lists`);
    else records.push(part);
  }
  return { records, unread };
}
