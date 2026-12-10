// The decisions behind reading what lsc prints and what it generates: which lines of its output are its warnings and
// errors, the text each carries, and which generated Lean files differ from the project's copies. lsc.ts runs lsc,
// splits its output into lines and reads the files; this file only decides, so LemmaScript proves it
// (drift-rules.proof.lean). Its trim is String.prototype.trim's: the 25 UTF-16 code units in `isTrimmed`, every one in
// the Basic Multilingual Plane. `trimmed` defines it by recursion, for the contracts to read; `trimText`, which the
// readers run, finds the same text with loops, so no length of padding exhausts the stack.

/** A file `lsc gen` wrote: its name, the text it generated, and whether the project held the file before and with what text. */
export interface GeneratedFile {
  name: string;
  text: string;
  committed: boolean;
  committedText: string;
}

/** Whether `c` is one character that trim removes from either end: a tab, a line terminator, a space of any kind, or a byte order mark. */
//@ pure
export function isTrimmed(c: string): boolean {
  return c.length === 1 && "\t\n\v\f\r \u00a0\u1680\u2000\u2001\u2002\u2003\u2004\u2005\u2006\u2007\u2008\u2009\u200a\u2028\u2029\u202f\u205f\u3000\ufeff".indexOf(c) >= 0;
}

/** Where the text trim keeps starts, looking from `at`: the first character there or later that trim doesn't remove, or the text's length. */
export function keptFrom(text: string, at: number): number {
  //@ type at nat
  //@ decreases text.length - at
  return at < text.length && isTrimmed(text.slice(at, at + 1)) ? keptFrom(text, at + 1) : at;
}

/** Where the text trim keeps ends, looking back from `at`: just after the last character before `at` that trim doesn't remove, or 0. */
export function keptTo(text: string, at: number): number {
  //@ type at nat
  //@ decreases at
  return at > 0 && isTrimmed(text.slice(at - 1, at)) ? keptTo(text, at - 1) : at;
}

/** `text` without the characters trim removes from its start and its end: the definition the contracts read. */
export function trimmed(text: string): string {
  return text.slice(keptFrom(text, 0), keptTo(text, text.length));
}

/** `text` trimmed as `trimmed` defines it, found with two loops rather than recursion, so padding of any length is trimmed. */
export function trimText(text: string): string {
  //@ ensures \result === trimmed(text)
  //@ type start nat
  //@ type end nat
  let start = 0;
  let skip = start < text.length && isTrimmed(text.slice(start, start + 1));
  while (skip) {
    //@ invariant start <= text.length
    //@ invariant keptFrom(text, start) === keptFrom(text, 0)
    //@ invariant skip <==> start < text.length && isTrimmed(text.slice(start, start + 1))
    //@ decreases text.length - start
    start = start + 1;
    skip = start < text.length && isTrimmed(text.slice(start, start + 1));
  }
  let end = text.length;
  let drop = end > 0 && isTrimmed(text.slice(end - 1, end));
  while (drop) {
    //@ invariant end <= text.length
    //@ invariant keptTo(text, end) === keptTo(text, text.length)
    //@ invariant drop <==> end > 0 && isTrimmed(text.slice(end - 1, end))
    //@ decreases end
    end = end - 1;
    drop = end > 0 && isTrimmed(text.slice(end - 1, end));
  }
  return text.slice(start, end);
}

/** Whether `text` begins with `start`. */
export function beginsWith(text: string, start: string): boolean {
  return text.slice(0, start.length) === start;
}

/** Whether `line` of lsc's output, trimmed, begins with `marker`, such as `WARNING:`. */
export function isMarked(line: string, marker: string): boolean {
  return beginsWith(trimmed(line), marker);
}

/** What a marked line says: the text after `marker` in the trimmed line, trimmed. */
export function markedText(line: string, marker: string): string {
  return trimmed(trimmed(line).slice(marker.length));
}

/** What each of `lines` that `marker` marks says, in order. */
export function markedTexts(lines: string[], marker: string): string[] {
  // Every line of lsc's output that begins with the marker once trimmed is reported with the trimmed text after the marker, and no other line is
  //@ ensures forall(i: nat, i < lines.length && isMarked(lines[i], marker) ==> exists(k: nat, k < \result.length && \result[k] === markedText(lines[i], marker)))
  //@ ensures forall(k: nat, k < \result.length ==> exists(i: nat, i < lines.length && isMarked(lines[i], marker) && \result[k] === markedText(lines[i], marker)))
  //@ ensures \result.length === 0 <==> forall(i: nat, i < lines.length ==> !isMarked(lines[i], marker))
  //@ type i nat
  const texts: string[] = [];
  for (let i = 0; i < lines.length; i++) {
    //@ invariant i <= lines.length
    //@ invariant forall(j: nat, j < i && isMarked(lines[j], marker) ==> exists(k: nat, k < texts.length && texts[k] === markedText(lines[j], marker)))
    //@ invariant forall(k: nat, k < texts.length ==> exists(j: nat, j < i && isMarked(lines[j], marker) && texts[k] === markedText(lines[j], marker)))
    //@ invariant texts.length === 0 <==> forall(j: nat, j < i ==> !isMarked(lines[j], marker))
    //@ decreases lines.length - i
    const line = trimText(lines[i]!);
    if (beginsWith(line, marker)) texts.push(trimText(line.slice(marker.length)));
  }
  return texts;
}

/** Why a run of lsc failed: what its error lines say, joined with semicolons, or `fallback`, how the process ended, when it printed none. */
export function reasonOf(errors: string[], fallback: string): string {
  // A failed run's reason is what its error lines say, joined with semicolons, or how the process ended when it printed none
  //@ ensures errors.length === 0 ==> \result === fallback
  //@ ensures errors.length !== 0 ==> \result === errors.join("; ")
  return errors.length === 0 ? fallback : errors.join("; ");
}

/** The names of `files` that the project lacks or holds with other text, in order. */
export function driftedNames(files: GeneratedFile[]): string[] {
  // Drift is reported for every generated Lean file the project lacks or holds with other text, and for no other file
  //@ ensures forall(i: nat, i < files.length && (!files[i].committed || files[i].committedText !== files[i].text) ==> exists(k: nat, k < \result.length && \result[k] === files[i].name))
  //@ ensures forall(k: nat, k < \result.length ==> exists(i: nat, i < files.length && (!files[i].committed || files[i].committedText !== files[i].text) && \result[k] === files[i].name))
  //@ type i nat
  const names: string[] = [];
  for (let i = 0; i < files.length; i++) {
    //@ invariant i <= files.length
    //@ invariant forall(j: nat, j < i && (!files[j].committed || files[j].committedText !== files[j].text) ==> exists(k: nat, k < names.length && names[k] === files[j].name))
    //@ invariant forall(k: nat, k < names.length ==> exists(j: nat, j < i && (!files[j].committed || files[j].committedText !== files[j].text) && names[k] === files[j].name))
    //@ decreases files.length - i
    const file = files[i]!;
    if (!file.committed || file.committedText !== file.text) names.push(file.name);
  }
  return names;
}

// pdd_spot: each of the 25 characters trim removes is one isTrimmed takes: tab, the line terminators, every space and the byte order mark.
//@ ensures \result === true
export function spotTrimmedCharacters(): boolean {
  return isTrimmed("\t") && isTrimmed("\n") && isTrimmed("\v") && isTrimmed("\f") && isTrimmed("\r") && isTrimmed(" ")
    && isTrimmed("\u00a0") && isTrimmed("\u1680") && isTrimmed("\u2000") && isTrimmed("\u2001") && isTrimmed("\u2002")
    && isTrimmed("\u2003") && isTrimmed("\u2004") && isTrimmed("\u2005") && isTrimmed("\u2006") && isTrimmed("\u2007")
    && isTrimmed("\u2008") && isTrimmed("\u2009") && isTrimmed("\u200a") && isTrimmed("\u2028") && isTrimmed("\u2029")
    && isTrimmed("\u202f") && isTrimmed("\u205f") && isTrimmed("\u3000") && isTrimmed("\ufeff");
}

// pdd_spot: a letter, the next line character, the zero width space, the word joiner, the Mongolian vowel separator, nothing and two spaces are not one character trim removes.
//@ ensures \result === false
export function spotKeptCharacters(): boolean {
  return isTrimmed("a") || isTrimmed("\u0085") || isTrimmed("\u200b") || isTrimmed("\u2060") || isTrimmed("\u180e")
    || isTrimmed("") || isTrimmed("  ");
}

// pdd_spot: trim removes tabs, spaces and a carriage return from both ends and keeps the spaces inside.
//@ ensures \result === "WARNING: x y"
export function spotTrimmedLine(): string {
  return trimText("\t WARNING: x y \r");
}

// pdd_spot: a line of nothing but characters trim removes trims to nothing.
//@ ensures \result === ""
export function spotTrimmedBlank(): string {
  return trimText(" \t\u3000\r ");
}

// pdd_spot: an indented warning and one after a byte order mark are both reported, with the text after the marker trimmed.
//@ ensures exists(k: nat, k < \result.length && \result[k] === "=== on objects")
//@ ensures exists(k: nat, k < \result.length && \result[k] === "x")
//@ ensures forall(k: nat, k < \result.length ==> \result[k] === "=== on objects" || \result[k] === "x")
export function spotWarningsReported(): string[] {
  return markedTexts(["note: fine", "  WARNING:   === on objects  ", "\ufeffWARNING:x"], "WARNING:");
}

// pdd_spot: a lower-case warning, a marker after other text, and a marker without its colon are not warnings.
//@ ensures \result.length === 0
export function spotNotWarnings(): string[] {
  return markedTexts(["warning: lower case", "a WARNING: later", "WARNING"], "WARNING:");
}

// pdd_spot: a warning with nothing after the marker is still reported, as an empty text.
//@ ensures exists(k: nat, k < \result.length && \result[k] === "")
export function spotEmptyWarning(): string[] {
  return markedTexts(["WARNING:   "], "WARNING:");
}

// pdd_spot: a failed run's error lines are joined with semicolons.
//@ ensures \result === "a; b"
export function spotErrorsJoined(): string {
  return reasonOf(["a", "b"], "exited 1");
}

// pdd_spot: a failed run that printed no error line is explained by how it ended.
//@ ensures \result === "exited 1"
export function spotReasonFallback(): string {
  return reasonOf([], "exited 1");
}

// pdd_spot: a generated file the project lacks drifts, and so does one the project holds with a space more.
//@ ensures exists(k: nat, k < \result.length && \result[k] === "a.def.lean")
//@ ensures exists(k: nat, k < \result.length && \result[k] === "a.types.lean")
export function spotDrifted(): string[] {
  return driftedNames([
    { name: "a.def.lean", text: "x", committed: false, committedText: "" },
    { name: "a.types.lean", text: "x", committed: true, committedText: "x " },
  ]);
}

// pdd_spot: a generated file the project holds with the same text doesn't drift, even when that text is empty.
//@ ensures \result.length === 0
export function spotNotDrifted(): string[] {
  return driftedNames([
    { name: "a.def.lean", text: "x", committed: true, committedText: "x" },
    { name: "a.types.lean", text: "", committed: true, committedText: "" },
  ]);
}
