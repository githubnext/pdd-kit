/**
 * The reader of git's index as `git ls-files -s -z` prints it: each entry is `<mode> <object> <stage>\t<path>` and
 * ends with a NUL, so a path is read exactly as git names it. With `-v`, a letter and a space come first: `S` for a file
 * marked `--skip-worktree`, and any letter in lower case for one marked `--assume-unchanged`. An entry of any other shape
 * is unread, never guessed at.
 */
import { readNulList } from "./git-list.ts";

/**
 * One entry of git's index: the file's mode, its blob's id (SHA-1 or SHA-256), its merge stage, and its path; and, where
 * `-v` told it, that git was told to assume the file unchanged, or to skip it, as a sparse checkout does with a file it
 * leaves out.
 */
export interface IndexEntry { mode: string; object: string; stage: string; path: string; assumed?: true; skipped?: true }

const entryShape = /^(?:([A-Za-z]) )?([0-7]{6}) ([0-9a-f]{40}|[0-9a-f]{64}) ([0-3])\t([\s\S]+)$/;

/** The entries of `git ls-files -s -z`, with or without `-v`, in git's order, and each part of it that isn't one. */
export function readIndexEntries(output: string | Uint8Array): { records: IndexEntry[]; unread: string[] } {
  const listed = readNulList(output);
  const records: IndexEntry[] = [];
  const unread = [...listed.unread];
  for (const record of listed.records) {
    const read = entryShape.exec(record);
    if (read === null) unread.push(`"${record}" isn't an index entry: <mode> <object> <stage>, a tab, then the path`);
    else records.push({ mode: read[2]!, object: read[3]!, stage: read[4]!, path: read[5]!, .../[a-z]/.test(read[1] ?? "") ? { assumed: true } : {}, .../s/i.test(read[1] ?? "") ? { skipped: true } : {} });
  }
  return { records, unread };
}
