// The decisions behind one SHA-256 over a folder's files, the one scripts/sha256-tree.mjs takes: the line each entry adds
// to the text it hashes, and which entries that text can't tell apart. sha256-tree.mjs walks the folder, sorts the
// entries by path in bytewise order and hashes the text; this file only decides, so LemmaScript proves it
// (tree-digest-rules.proof.lean).

/**
 * One entry of a folder: its path from the folder, "./" first, with / between folders; whether it is a regular file;
 * and the file's SHA-256 in lowercase hex, or empty for an entry that isn't a regular file.
 */
export interface TreeEntry {
  path: string;
  isFile: boolean;
  digest: string;
}

/** A list of entries, as a record a contract can quantify over. */
export interface EntryList {
  entries: TreeEntry[];
}

/** The text the digest is taken of, and whether every entry could be written into it so that it reads back as itself. */
export interface TreeText {
  ok: boolean;
  text: string;
}

/** Whether `c` is one lowercase hex digit. */
//@ pure
export function isHexDigit(c: string): boolean {
  // Note: a call is the rule itself, which isHexFrom relies on.
  //@ ensures \result === isHexDigit(c)
  return c.length === 1 && (c >= "0" && c <= "9" || c >= "a" && c <= "f");
}

/** Whether `s`, from its character at `k` on, holds no line break. */
//@ pure
export function hasNoLineBreakFrom(s: string, k: number): boolean {
  //@ type k nat
  //@ decreases s.length - k
  // Note: a call is the rule itself, which isWritable relies on.
  //@ ensures \result === hasNoLineBreakFrom(s, k)
  if (k >= s.length) return true;
  if (s.slice(k, k + 1) === "\n") return false;
  return hasNoLineBreakFrom(s, k + 1);
}

/** Whether `s`, from its character at `k` on, is all lowercase hex digits. */
//@ pure
export function isHexFrom(s: string, k: number): boolean {
  //@ type k nat
  //@ decreases s.length - k
  // Note: a call is the rule itself, which isWritable relies on.
  //@ ensures \result === isHexFrom(s, k)
  if (k >= s.length) return true;
  if (!isHexDigit(s.slice(k, k + 1))) return false;
  return isHexFrom(s, k + 1);
}

/**
 * Whether `entry` can be written into the text so that it reads back as itself: its path holds no line break, and a
 * file's SHA-256 is 64 lowercase hex digits, while any other entry has none.
 */
//@ pure
export function isWritable(entry: TreeEntry): boolean {
  // Note: a call is the rule itself, which treeText relies on.
  //@ ensures \result === isWritable(entry)
  return hasNoLineBreakFrom(entry.path, 0) && (entry.isFile ? entry.digest.length === 64 && isHexFrom(entry.digest, 0) : entry.digest === "");
}

/** The line `entry` adds to the text: its SHA-256, or `not a file`, then two spaces, its path and a line break. */
//@ pure
export function entryLine(entry: TreeEntry): string {
  // Note: a call is the line itself, which treeText and the spot functions below rely on.
  //@ ensures \result === entryLine(entry)
  return (entry.isFile ? entry.digest : "not a file") + "  " + entry.path + "\n";
}

/** The lines of `entries` from the one at `k` on, in order. */
//@ pure
export function linesFrom(entries: TreeEntry[], k: number): string {
  //@ type k nat
  //@ decreases entries.length - k
  // Note: a call is the text itself.
  //@ ensures \result === linesFrom(entries, k)
  if (k >= entries.length) return "";
  return entryLine(entries[k]!) + linesFrom(entries, k + 1);
}

/**
 * The text the digest of a folder whose entries are `entries`, in the order the walk sorted them, is taken of: each
 * entry's line, in order. It refuses, with `ok` false and no text, when an entry can't be written so that it reads back
 * as itself.
 */
export function treeText(entries: TreeEntry[]): TreeText {
  //@ type i nat
  // The tree text is the line of each entry in the order given, and it is refused when a path holds a line break or a file's SHA-256 isn't 64 lowercase hex digits
  //@ ensures \result.ok <==> forall(i: nat, i < entries.length ==> isWritable(entries[i]))
  //@ ensures \result.ok ==> \result.text === linesFrom(entries, 0)
  //@ ensures !\result.ok ==> \result.text === ""
  // Two lists of entries that the tree text accepts give the same text only when they are the same list
  //@ ensures \result.ok ==> forall(other: EntryList, (forall(i: nat, i < other.entries.length ==> isWritable(other.entries[i])) && linesFrom(other.entries, 0) === \result.text) ==> (other.entries.length === entries.length && forall(i: nat, i < entries.length ==> other.entries[i].path === entries[i].path && other.entries[i].isFile === entries[i].isFile && other.entries[i].digest === entries[i].digest)))
  let ok = true;
  let text = "";
  let i = 0;
  while (i < entries.length) {
    //@ invariant i <= entries.length
    //@ invariant ok <==> forall(k: nat, k < i ==> isWritable(entries[k]))
    //@ invariant text + linesFrom(entries, i) === linesFrom(entries, 0)
    //@ decreases entries.length - i
    if (!isWritable(entries[i]!)) ok = false;
    text = text + entryLine(entries[i]!);
    i = i + 1;
  }
  if (!ok) return { ok: false, text: "" };
  return { ok: true, text };
}

// The spot functions sit here, beside the helpers treeText's contract names: lsc 0.6.6 writes an imported function's
// contract into a test module with those helpers unqualified and without their module, so it can't build there.
// tree-digest-rules.test.ts runs each one, and claims a wrong answer from each in a refuted spot.

// pdd_spot: a file's line is its SHA-256, two spaces, its path and a line break.
//@ ensures \result === "0123456789abcdef0123456789abcdef0123456789abcdef0123456789abcdef  ./a\n"
export function spotFileLine(): string {
  return entryLine({ path: "./a", isFile: true, digest: "0123456789abcdef0123456789abcdef0123456789abcdef0123456789abcdef" });
}

// pdd_spot: an entry that isn't a regular file says so in place of a SHA-256.
//@ ensures \result === "not a file  ./l\n"
export function spotOtherLine(): string {
  return entryLine({ path: "./l", isFile: false, digest: "" });
}

// pdd_spot: the text is each entry's line in the order given, not sorted again.
//@ ensures \result.ok && \result.text === "not a file  ./b\nnot a file  ./a\n"
export function spotInOrder(): TreeText {
  return treeText([{ path: "./b", isFile: false, digest: "" }, { path: "./a", isFile: false, digest: "" }]);
}

// pdd_spot: a file whose SHA-256 is 64 lowercase hex digits is written as its line.
//@ ensures \result.ok && \result.text === "0123456789abcdef0123456789abcdef0123456789abcdef0123456789abcdef  ./a\n"
export function spotFileAccepted(): TreeText {
  return treeText([{ path: "./a", isFile: true, digest: "0123456789abcdef0123456789abcdef0123456789abcdef0123456789abcdef" }]);
}

// pdd_spot: a path that holds a line break is refused, since its line would read as two.
//@ ensures !\result.ok && \result.text === ""
export function spotLineBreak(): TreeText {
  return treeText([{ path: "./a\nnot a file  ./b", isFile: false, digest: "" }]);
}

// pdd_spot: a file's SHA-256 must be lowercase hex.
//@ ensures !\result.ok
export function spotUpperHex(): TreeText {
  return treeText([{ path: "./a", isFile: true, digest: "A123456789abcdef0123456789abcdef0123456789abcdef0123456789abcdef" }]);
}

// pdd_spot: a file's SHA-256 must be 64 hex digits, not fewer.
//@ ensures !\result.ok
export function spotShortDigest(): TreeText {
  return treeText([{ path: "./a", isFile: true, digest: "0123" }]);
}

// pdd_spot: an entry that isn't a regular file has no SHA-256.
//@ ensures !\result.ok
export function spotOtherWithDigest(): TreeText {
  return treeText([{ path: "./l", isFile: false, digest: "0" }]);
}
