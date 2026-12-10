/**
 * The rules the derive account reads rustc's record and a source's derives by, apart from the I/O and maps around them
 * so that they are proved with LemmaScript: where a derive's list opens and what each of its entries says, which
 * syntax context an impl's `automatically_derived` names, how a span and a local expansion read, which token a record's
 * comparison drops, which place lies around a stretch, and where an offset in a marked text came from. The proofs read
 * strings as Unicode characters and Node reads them as UTF-16 code units; the rules compare characters only with ASCII
 * or with one-character texts JavaScript's `\s` matches, all of them below U+FFFF, so the two readings agree on every
 * well-formed string, and the tests check lone surrogates in Node. Numbers are whole, and below 2^53 where Node counts
 * them exactly.
 */

/** Whether `c` is one character JavaScript's `\s` matches: a white space or a line terminator, all that `trim` removes. */
//@ pure
export function isSpace(c: string): boolean {
  // Note: a call is the rule itself, which the proofs that call it rely on.
  //@ ensures \result === isSpace(c)
  return c.length === 1 && " \t\n\v\f\r\u00a0\u1680\u2000\u2001\u2002\u2003\u2004\u2005\u2006\u2007\u2008\u2009\u200a\u2028\u2029\u202f\u205f\u3000\ufeff".indexOf(c) >= 0;
}

/** Whether `c` is one ASCII letter, digit or `_`, a character `\w` matches. */
//@ pure
export function isAsciiWordChar(c: string): boolean {
  // Note: a call is the rule itself, which the proofs that call it rely on.
  //@ ensures \result === isAsciiWordChar(c)
  return c.length === 1 && "ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789_".indexOf(c) >= 0;
}

/** The value of `c` as a decimal digit, or -1 when it is none of 0 to 9. */
//@ pure
export function digitOf(c: string): number {
  // Note: a call is the rule itself, which the proofs that call it rely on.
  //@ ensures \result === digitOf(c)
  if (c.length !== 1) return 0 - 1;
  return "0123456789".indexOf(c);
}

/** Where the spaces from `i` of `text` end: the first offset from `i` on that holds no space, or the length of `text`. */
//@ pure
export function spacesEnd(text: string, i: number): number {
  //@ type i nat
  //@ decreases text.length - i
  if (i >= text.length) return i;
  if (!isSpace(text.slice(i, i + 1))) return i;
  return spacesEnd(text, i + 1);
}

/** Where the digits from `i` of `text` end: the first offset from `i` on that holds no digit, or the length of `text`. */
//@ pure
export function digitsEnd(text: string, i: number): number {
  //@ type i nat
  //@ decreases text.length - i
  if (i >= text.length) return i;
  if (digitOf(text.slice(i, i + 1)) < 0) return i;
  return digitsEnd(text, i + 1);
}

/** The decimal value of the digits of `text` from `from` to `to`. */
//@ pure
export function digitsValue(text: string, from: number, to: number): number {
  //@ type to nat
  //@ decreases to
  if (to <= from) return 0;
  return digitsValue(text, from, to - 1) * 10 + digitOf(text.slice(to - 1, to));
}

/** The first offset from `i` that holds no space, read with a loop. */
export function skipSpaces(text: string, i: number): number {
  //@ type i nat
  //@ type pos nat
  // Note: the rule itself, read with a loop so that a long text can't exhaust the stack.
  //@ ensures \result === spacesEnd(text, i)
  let pos = i;
  while (pos < text.length && isSpace(text.slice(pos, pos + 1))) {
    //@ invariant spacesEnd(text, i) === spacesEnd(text, pos)
    //@ decreases text.length - pos
    pos = pos + 1;
  }
  return pos;
}

/** The first offset from `i` that holds no digit, read with a loop. */
export function skipDigits(text: string, i: number): number {
  //@ type i nat
  //@ type pos nat
  // Note: the rule itself, read with a loop so that a long text can't exhaust the stack.
  //@ ensures \result === digitsEnd(text, i)
  let pos = i;
  while (pos < text.length && digitOf(text.slice(pos, pos + 1)) >= 0) {
    //@ invariant digitsEnd(text, i) === digitsEnd(text, pos)
    //@ decreases text.length - pos
    pos = pos + 1;
  }
  return pos;
}

/** The decimal value of the digits of `text` from `from` to `to`, read with a loop. */
export function readDigits(text: string, from: number, to: number): number {
  //@ type from nat
  //@ type to nat
  //@ type pos nat
  //@ requires from <= to
  // Note: the rule itself, read with a loop so that a long text can't exhaust the stack.
  //@ ensures \result === digitsValue(text, from, to)
  let value = 0;
  let pos = from;
  while (pos < to) {
    //@ invariant from <= pos && pos <= to
    //@ invariant value === digitsValue(text, from, pos)
    //@ decreases to - pos
    value = value * 10 + digitOf(text.slice(pos, pos + 1));
    pos = pos + 1;
  }
  return value;
}

/** Whether the word `derive` starts at `i` of `text`, with no letter, digit or `_` right before or after it. */
//@ pure
export function deriveWordAt(text: string, i: number): boolean {
  // Note: a call is the rule itself, which the proofs that call it rely on.
  //@ ensures \result === deriveWordAt(text, i)
  //@ type i nat
  return text.slice(i, i + 6) === "derive" && (i === 0 || !isAsciiWordChar(text.slice(i - 1, i))) && !isAsciiWordChar(text.slice(i + 6, i + 7));
}

/** Where the list of a `derive` at `at` of masked Rust `text` opens: the `(` after the word and any spaces, or -1. */
export function deriveListOpen(text: string, at: number): number {
  //@ type at nat
  // A derive's list opens at the ( right after the word derive and any spaces, where no letter, digit or _ touches the word
  //@ ensures deriveWordAt(text, at) && text.slice(spacesEnd(text, at + 6), spacesEnd(text, at + 6) + 1) === "(" ==> \result === spacesEnd(text, at + 6)
  //@ ensures !(deriveWordAt(text, at) && text.slice(spacesEnd(text, at + 6), spacesEnd(text, at + 6) + 1) === "(") ==> \result === 0 - 1
  if (!deriveWordAt(text, at)) return 0 - 1;
  const open = skipSpaces(text, at + 6);
  if (text.slice(open, open + 1) !== "(") return 0 - 1;
  return open;
}

/** The characters of `text` from `from` to `to` that aren't spaces, in order. */
//@ pure
export function withoutSpaces(text: string, from: number, to: number): string {
  //@ type to nat
  //@ decreases to
  if (to <= from) return "";
  const c = text.slice(to - 1, to);
  if (isSpace(c)) return withoutSpaces(text, from, to - 1);
  return withoutSpaces(text, from, to - 1) + c;
}

/** The first offset from `i` before `to` that holds no space in `text`, or `to` when there is none. */
//@ pure
export function firstNonSpace(text: string, i: number, to: number): number {
  //@ type i nat
  //@ type to nat
  //@ decreases to - i
  if (i >= to) return i;
  if (!isSpace(text.slice(i, i + 1))) return i;
  return firstNonSpace(text, i + 1, to);
}

/** Where the spaces that end the stretch of `text` from `from` to `to` start: past its last character that isn't one. */
//@ pure
export function spacesStart(text: string, from: number, to: number): number {
  //@ type to nat
  //@ decreases to
  if (to <= from) return to;
  if (!isSpace(text.slice(to - 1, to))) return to;
  return spacesStart(text, from, to - 1);
}

/** Where the last of `path`'s pieces starts, splitting it at `::` from the left as `split` does, looking from `i` with the piece that starts at `start`. */
//@ pure
export function lastPieceFrom(path: string, i: number, start: number): number {
  //@ type i nat
  //@ decreases path.length - i
  if (i >= path.length) return start;
  if (path.slice(i, i + 2) === "::") return lastPieceFrom(path, i + 2, i + 2);
  return lastPieceFrom(path, i + 1, start);
}

/** One derive written in a `derive(…)`: the path, spaces left out, its last piece, and where the path is in the code. */
export type EntryRead = { path: string; name: string; start: number; end: number };

/**
 * The derive written from `from` to `to` of masked Rust `text`, between two commas of a `derive(…)` list or a comma and
 * the list's end: its path with the spaces left out, the piece of it after its last `::`, and where it starts and ends.
 * A stretch of spaces alone reads as an empty path.
 */
export function entryAt(text: string, from: number, to: number): EntryRead {
  //@ type from nat
  //@ type to nat
  //@ type pos nat
  //@ type start nat
  //@ type back nat
  //@ type i nat
  // A derive's entry is its path with the spaces left out, the piece of it after its last ::, and where its first and last characters that aren't spaces are
  //@ ensures \result.path === withoutSpaces(text, from, to)
  //@ ensures \result.name === \result.path.slice(lastPieceFrom(\result.path, 0, 0), \result.path.length)
  //@ ensures \result.start === firstNonSpace(text, from, to)
  //@ ensures \result.end === spacesStart(text, from, to)
  let path = "";
  let pos = from;
  while (pos < to) {
    //@ invariant from <= pos && pos <= to
    //@ invariant path === withoutSpaces(text, from, pos)
    //@ decreases to - pos
    const c = text.slice(pos, pos + 1);
    if (!isSpace(c)) path = path + c;
    pos = pos + 1;
  }
  let start = from;
  while (start < to && isSpace(text.slice(start, start + 1))) {
    //@ invariant firstNonSpace(text, from, to) === firstNonSpace(text, start, to)
    //@ decreases to - start
    start = start + 1;
  }
  let back = to;
  while (back > from && isSpace(text.slice(back - 1, back))) {
    //@ invariant spacesStart(text, from, to) === spacesStart(text, from, back)
    //@ decreases back
    back = back - 1;
  }
  let piece = 0;
  let i = 0;
  while (i < path.length) {
    //@ invariant lastPieceFrom(path, 0, 0) === lastPieceFrom(path, i, piece)
    //@ decreases path.length - i
    if (path.slice(i, i + 2) === "::") {
      piece = i + 2;
      i = i + 2;
    } else i = i + 1;
  }
  return { path: path, name: path.slice(piece, path.length), start: start, end: back };
}

/** Whether the word `automatically_derived` starts at `i` of `text`, with no letter, digit or `_` right before it. */
//@ pure
export function derivedWordAt(text: string, i: number): boolean {
  // Note: a call is the rule itself, which the proofs that call it rely on.
  //@ ensures \result === derivedWordAt(text, i)
  //@ type i nat
  return text.slice(i, i + 21) === "automatically_derived" && (i === 0 || !isAsciiWordChar(text.slice(i - 1, i)));
}

/**
 * The syntax context rustc's record names right after the word `automatically_derived` at `i` of `text`, as
 * `automatically_derived /* 442#4 *\/]` names 4, or -1 when what follows the word isn't that shape.
 */
//@ pure
export function derivedContextAt(text: string, i: number): number {
  //@ type i nat
  if (!derivedWordAt(text, i)) return 0 - 1;
  const open = spacesEnd(text, i + 21);
  if (text.slice(open, open + 2) !== "/*") return 0 - 1;
  const first = spacesEnd(text, open + 2);
  const hash = digitsEnd(text, first);
  if (hash === first || text.slice(hash, hash + 1) !== "#") return 0 - 1;
  const last = digitsEnd(text, hash + 1);
  if (last === hash + 1) return 0 - 1;
  const close = spacesEnd(text, last);
  if (text.slice(close, close + 2) !== "*/") return 0 - 1;
  const bracket = spacesEnd(text, close + 2);
  if (text.slice(bracket, bracket + 1) !== "]") return 0 - 1;
  return digitsValue(text, hash + 1, last);
}

/** The context at `i`, as derivedContextAt says, read with loops. */
export function readDerivedContextAt(text: string, i: number): number {
  //@ type i nat
  // Note: the rule itself, read with loops so that a long text can't exhaust the stack.
  //@ ensures \result === derivedContextAt(text, i)
  if (!derivedWordAt(text, i)) return 0 - 1;
  const open = skipSpaces(text, i + 21);
  if (text.slice(open, open + 2) !== "/*") return 0 - 1;
  const first = skipSpaces(text, open + 2);
  const hash = skipDigits(text, first);
  if (hash === first || text.slice(hash, hash + 1) !== "#") return 0 - 1;
  const last = skipDigits(text, hash + 1);
  if (last === hash + 1) return 0 - 1;
  const close = skipSpaces(text, last);
  if (text.slice(close, close + 2) !== "*/") return 0 - 1;
  const bracket = skipSpaces(text, close + 2);
  if (text.slice(bracket, bracket + 1) !== "]") return 0 - 1;
  return readDigits(text, hash + 1, last);
}

/** The syntax context an impl's attributes name after their first `automatically_derived` in that shape, or -1. */
export function derivedContext(attributes: string): number {
  //@ type pos nat
  // An impl's derive is read from the context number after the first automatically_derived its attributes write as automatically_derived /* n#c */ ], c
  //@ ensures \result >= 0 ==> exists(i: nat, i < attributes.length && derivedContextAt(attributes, i) === \result && forall(j: nat, j < i ==> derivedContextAt(attributes, j) < 0))
  //@ ensures \result < 0 ==> forall(j: nat, j < attributes.length ==> derivedContextAt(attributes, j) < 0)
  let found = 0 - 1;
  let pos = 0;
  while (pos < attributes.length && found < 0) {
    //@ invariant pos <= attributes.length
    //@ invariant found >= 0 ==> exists(i: nat, i < pos && derivedContextAt(attributes, i) === found && forall(j: nat, j < i ==> derivedContextAt(attributes, j) < 0))
    //@ invariant found < 0 ==> forall(j: nat, j < pos ==> derivedContextAt(attributes, j) < 0)
    //@ decreases attributes.length - pos
    found = readDerivedContextAt(attributes, pos);
    pos = pos + 1;
  }
  return found;
}

/** A span as rustc prints it, read: the file, the digits of its first line and column, of the line and column past its end, and of its syntax context. */
export type SpanRead = { ok: boolean; file: string; fromLine: string; fromColumn: string; toLine: string; toColumn: string; context: string };

/** Whether `text` is one or more decimal digits. */
//@ pure
export function allDigits(text: string): boolean {
  // Note: a call is the rule itself, which the proofs that call it rely on.
  //@ ensures \result === allDigits(text)
  return text.length > 0 && digitsEnd(text, 0) === text.length;
}

/** Whether `c` ends a line for a regular expression's `.`: a line feed, a carriage return, or U+2028 or U+2029. */
//@ pure
export function isLineEnd(c: string): boolean {
  // Note: a call is the rule itself, which the proofs that call it rely on.
  //@ ensures \result === isLineEnd(c)
  return c === "\n" || c === "\r" || c === "\u2028" || c === "\u2029";
}

/** Where the digits that end at `to` of `text` start: the first of the run of digits right before `to`. */
//@ pure
export function digitsStart(text: string, to: number): number {
  //@ type to nat
  //@ decreases to
  if (to === 0) return 0;
  if (digitOf(text.slice(to - 1, to)) < 0) return to;
  return digitsStart(text, to - 1);
}

/** Whether the first `n` characters of `text` hold no line end. */
//@ pure
export function oneLine(text: string, n: number): boolean {
  //@ type n nat
  //@ decreases n
  if (n === 0) return true;
  return oneLine(text, n - 1) && !isLineEnd(text.slice(n - 1, n));
}

/** The first offset before `to` back from which `text` holds only digits, read with a loop. */
export function backDigits(text: string, to: number): number {
  //@ type to nat
  //@ type pos nat
  // Note: the rule itself, read with a loop so that a long text can't exhaust the stack.
  //@ ensures \result === digitsStart(text, to)
  let pos = to;
  while (pos > 0 && digitOf(text.slice(pos - 1, pos)) >= 0) {
    //@ invariant pos <= to
    //@ invariant digitsStart(text, to) === digitsStart(text, pos)
    //@ decreases pos
    pos = pos - 1;
  }
  return pos;
}

/** Whether the first `n` characters of `text` hold no line end, read with a loop. */
export function readOneLine(text: string, n: number): boolean {
  //@ type n nat
  //@ type pos nat
  // Note: the rule itself, read with a loop so that a long text can't exhaust the stack.
  //@ ensures \result === oneLine(text, n)
  let ok = true;
  let pos = 0;
  while (pos < n) {
    //@ invariant pos <= n
    //@ invariant ok === oneLine(text, pos)
    //@ decreases n - pos
    if (isLineEnd(text.slice(pos, pos + 1))) ok = false;
    pos = pos + 1;
  }
  return ok;
}

/**
 * `text`, trimmed, read as rustc prints a span, `file:line:column: line:column (#context)`, from its end back: the
 * file is everything before the colon its four numbers follow.
 */
export function readSpanText(text: string): SpanRead {
  //@ type n nat
  // A span reads as file:line:column: line:column (#context) exactly, the numbers and the context all digits and the file one line of at least one character
  //@ ensures \result.ok ==> text === \result.file + ":" + \result.fromLine + ":" + \result.fromColumn + ": " + \result.toLine + ":" + \result.toColumn + " (#" + \result.context + ")"
  //@ ensures \result.ok ==> allDigits(\result.fromLine) && allDigits(\result.fromColumn) && allDigits(\result.toLine) && allDigits(\result.toColumn) && allDigits(\result.context)
  //@ ensures \result.ok ==> \result.file.length > 0 && oneLine(\result.file, \result.file.length)
  const none: SpanRead = { ok: false, file: "", fromLine: "", fromColumn: "", toLine: "", toColumn: "", context: "" };
  const n = text.length;
  if (n === 0 || text.slice(n - 1, n) !== ")") return none;
  const c0 = backDigits(text, n - 1);
  if (c0 === n - 1 || c0 < 3 || text.slice(c0 - 3, c0) !== " (#") return none;
  const t1 = c0 - 3;
  const t0 = backDigits(text, t1);
  if (t0 === t1 || t0 < 1 || text.slice(t0 - 1, t0) !== ":") return none;
  const l1 = t0 - 1;
  const l0 = backDigits(text, l1);
  if (l0 === l1 || l0 < 2 || text.slice(l0 - 2, l0) !== ": ") return none;
  const f1 = l0 - 2;
  const f0 = backDigits(text, f1);
  if (f0 === f1 || f0 < 1 || text.slice(f0 - 1, f0) !== ":") return none;
  const e1 = f0 - 1;
  const e0 = backDigits(text, e1);
  if (e0 === e1 || e0 < 1 || text.slice(e0 - 1, e0) !== ":") return none;
  const file = e0 - 1;
  if (file < 1 || !readOneLine(text, file)) return none;
  return { ok: true, file: text.slice(0, file), fromLine: text.slice(e0, e1), fromColumn: text.slice(f0, f1), toLine: text.slice(l0, l1), toColumn: text.slice(t0, t1), context: text.slice(c0, n - 1) };
}

/** The number of a local expansion as rustc prints its id, `crate0::{{expn12}}` with no spaces around it, or -1 for another crate's. */
export function localExpansionOf(text: string): number {
  //@ type n nat
  // A local expansion's number is read only from crate0::{{expn digits }}, and any other id reads as none
  //@ ensures \result >= 0 ==> text === "crate0::{{expn" + text.slice(14, text.length - 2) + "}}" && allDigits(text.slice(14, text.length - 2)) && \result === digitsValue(text, 14, text.length - 2)
  //@ ensures \result < 0 ==> !(text.length > 16 && text.slice(0, 14) === "crate0::{{expn" && text.slice(text.length - 2, text.length) === "}}" && allDigits(text.slice(14, text.length - 2)))
  const n = text.length;
  if (n <= 16 || text.slice(0, 14) !== "crate0::{{expn" || text.slice(n - 2, n) !== "}}") return 0 - 1;
  if (skipDigits(text, 14) !== n - 2) return 0 - 1;
  return readDigits(text, 14, n - 2);
}

/** Whether the token at `i` of `tokens` is kept when an expansion is compared: all but a comma right before a closing brace. */
//@ pure
export function keptToken(tokens: string[], i: number): boolean {
  //@ type i nat
  // An expansion is compared token by token, leaving out only a comma right before a closing brace
  //@ ensures \result === !(tokens[i] === "," && i + 1 < tokens.length && tokens[i + 1] === "}")
  return !(tokens[i] === "," && i + 1 < tokens.length && tokens[i + 1] === "}");
}

/** How many of the first `n` of `starts` are at or before `offset`. */
//@ pure
export function countAtOrBefore(starts: number[], offset: number, n: number): number {
  //@ type n nat
  //@ decreases n
  if (n === 0) return 0;
  if (starts[n - 1]! <= offset) return countAtOrBefore(starts, offset, n - 1) + 1;
  return countAtOrBefore(starts, offset, n - 1);
}

/** How many of `starts`, which never decrease, are at or before `offset`, found by a binary search. */
export function countStartsUpTo(starts: number[], offset: number): number {
  //@ type low nat
  //@ type high nat
  //@ requires forall(k: nat, k + 1 < starts.length ==> starts[k] <= starts[k + 1])
  // Note: the count the lookups below read, found in log time.
  //@ ensures \result >= 0 && \result <= starts.length
  //@ ensures forall(j: nat, j < \result ==> starts[j] <= offset)
  //@ ensures forall(j: nat, \result <= j && j < starts.length ==> starts[j] > offset)
  let low = 0;
  let high = starts.length;
  while (low < high) {
    //@ invariant low <= high && high <= starts.length
    //@ invariant forall(j: nat, j < low ==> starts[j] <= offset)
    //@ invariant forall(j: nat, high <= j && j < starts.length ==> starts[j] > offset)
    //@ decreases high - low
    const middle = Math.floor((low + high) / 2);
    if (starts[middle]! <= offset) low = middle + 1;
    else high = middle;
  }
  return low;
}

/**
 * For each place, in the order of their starts, the index of the place among it and those before it that differs and
 * ends last, the first of those that end last, or -1 when none of them differs.
 */
export function furthestDiffering(ends: number[], differs: boolean[]): number[] {
  //@ type k nat
  //@ requires ends.length === differs.length
  // Note: what the lookup of a place around a stretch reads, built once.
  //@ ensures \result.length === ends.length
  //@ ensures forall(k: nat, k < ends.length ==> \result[k] >= 0 - 1 && \result[k] <= k)
  //@ ensures forall(k: nat, k < ends.length && \result[k] >= 0 ==> differs[\result[k]])
  //@ ensures forall(k: nat, forall(j: nat, j <= k && k < ends.length && differs[j] ==> \result[k] >= 0 && ends[j] <= ends[\result[k]]))
  const result: number[] = [];
  let best = 0 - 1;
  let k = 0;
  while (k < ends.length) {
    //@ invariant k <= ends.length && result.length === k
    //@ invariant best >= 0 - 1 && best < k
    //@ invariant best >= 0 ==> differs[best]
    //@ invariant forall(j: nat, j < k && differs[j] ==> best >= 0 && ends[j] <= ends[best])
    //@ invariant forall(i: nat, i < k ==> result[i] >= 0 - 1 && result[i] <= i)
    //@ invariant forall(i: nat, i < k && result[i] >= 0 ==> differs[result[i]])
    //@ invariant forall(i: nat, forall(j: nat, j <= i && i < k && differs[j] ==> result[i] >= 0 && ends[j] <= ends[result[i]]))
    //@ decreases ends.length - k
    if (differs[k]! && (best < 0 || ends[k]! > ends[best]!)) best = k;
    result.push(best);
    k = k + 1;
  }
  return result;
}

/**
 * Among places whose `starts` never decrease, with `furthest` from furthestDiffering, the index of one that differs and
 * lies around the stretch from `start` to `end`, starting at or before `start` and ending at or after `end`, or -1.
 */
export function aroundOf(starts: number[], ends: number[], differs: boolean[], furthest: number[], start: number, end: number): number {
  //@ requires ends.length === starts.length && differs.length === starts.length && furthest.length === starts.length
  //@ requires forall(k: nat, k + 1 < starts.length ==> starts[k] <= starts[k + 1])
  //@ requires forall(k: nat, k < starts.length ==> furthest[k] >= 0 - 1 && furthest[k] <= k)
  //@ requires forall(k: nat, k < starts.length && furthest[k] >= 0 ==> differs[furthest[k]])
  //@ requires forall(k: nat, forall(j: nat, j <= k && k < starts.length && differs[j] ==> furthest[k] >= 0 && ends[j] <= ends[furthest[k]]))
  // A place lies around a stretch exactly when one that differs starts at or before the stretch's start and ends at or after its end
  //@ ensures \result >= 0 ==> \result < starts.length && differs[\result] && starts[\result] <= start && ends[\result] >= end
  //@ ensures \result < 0 ==> forall(j: nat, j < starts.length && differs[j] && starts[j] <= start ==> ends[j] < end)
  const count = countStartsUpTo(starts, start);
  if (count === 0) return 0 - 1;
  const best = furthest[count - 1]!;
  if (best < 0 || ends[best]! < end) return 0 - 1;
  return best;
}

/** The sum of the first `k` of `lengths`. */
//@ pure
export function lengthsBefore(lengths: number[], k: number): number {
  //@ type k nat
  //@ decreases k
  if (k === 0) return 0;
  return lengthsBefore(lengths, k - 1) + lengths[k - 1]!;
}

/** Where each mark starts in the text with the marks put in: its offset in the text without them, plus the lengths of the marks before it. */
export function markedStarts(ats: number[], lengths: number[]): number[] {
  //@ type k nat
  //@ requires ats.length === lengths.length
  // Note: what the lookup of an offset in a marked text reads, built once.
  //@ ensures \result.length === ats.length
  //@ ensures forall(k: nat, k < ats.length ==> \result[k] === ats[k] + lengthsBefore(lengths, k))
  const result: number[] = [];
  let shift = 0;
  let k = 0;
  while (k < ats.length) {
    //@ invariant k <= ats.length && result.length === k
    //@ invariant shift === lengthsBefore(lengths, k)
    //@ invariant forall(i: nat, i < k ==> result[i] === ats[i] + lengthsBefore(lengths, i))
    //@ decreases ats.length - k
    result.push(ats[k]! + shift);
    shift = shift + lengths[k]!;
    k = k + 1;
  }
  return result;
}

/** An offset in the text without marks, or none when the offset in the marked text is inside a mark. */
export type Unmarked = { inside: boolean; offset: number };

/**
 * For marks put in a text, `ats` and `lengths` in the order of `ats`, with `starts` from markedStarts, the offset in the
 * text without the marks of `offset` in the text with them, or none when it falls inside a mark.
 */
export function unmarkedAt(ats: number[], lengths: number[], starts: number[], offset: number): Unmarked {
  //@ requires lengths.length === ats.length && starts.length === ats.length
  //@ requires forall(k: nat, k < ats.length ==> starts[k] === ats[k] + lengthsBefore(lengths, k))
  //@ requires forall(k: nat, k + 1 < starts.length ==> starts[k] <= starts[k + 1])
  // An offset in a marked text reads back as itself less the lengths of the marks that start at or before it, or as none when it is inside the last of them
  //@ ensures \result.inside === (countAtOrBefore(starts, offset, starts.length) > 0 && offset < starts[countAtOrBefore(starts, offset, starts.length) - 1] + lengths[countAtOrBefore(starts, offset, starts.length) - 1])
  //@ ensures !\result.inside ==> \result.offset === offset - lengthsBefore(lengths, countAtOrBefore(starts, offset, starts.length))
  const count = countStartsUpTo(starts, offset);
  if (count === 0) return { inside: false, offset: offset };
  const last = count - 1;
  if (offset < starts[last]! + lengths[last]!) return { inside: true, offset: 0 };
  return { inside: false, offset: offset - (starts[last]! - ats[last]!) - lengths[last]! };
}

// The spot functions: exact answers, each proved from the contracts above alone, and each run by derive-rules.test.ts.
// They sit here, beside the helpers their contracts name: lsc writes an imported function's contract into another module
// with those helpers unqualified and without their module, so a spot in derive-rules.test.ts can't build.

// pdd_spot: a derive's list opens at the ( after the word and its spaces.
//@ ensures \result === 9
export function spotListOpensAfterSpaces(): number {
  return deriveListOpen("#[derive (Clone)]", 2);
}

// pdd_spot: a word that only ends in derive opens no list.
//@ ensures \result === 0 - 1
export function spotLongerWordOpensNone(): number {
  return deriveListOpen("#[my_derive(Clone)]", 5);
}

// pdd_spot: the word derive with no ( after it opens no list.
//@ ensures \result === 0 - 1
export function spotDeriveWithoutListOpensNone(): number {
  return deriveListOpen("derive = 1", 0);
}

// pdd_spot: an entry's path leaves its spaces out, and its name is the piece after the last ::.
//@ ensures \result.path === "core::cmp::Eq" && \result.name === "Eq" && \result.start === 1 && \result.end === 18
export function spotEntryPathAndName(): EntryRead {
  return entryAt(" core :: cmp :: Eq ", 0, 19);
}

// pdd_spot: a path split at :: from the left, as split does, keeps the third colon in its last piece.
//@ ensures \result.name === ":b"
export function spotTripleColonName(): EntryRead {
  return entryAt("a:::b", 0, 5);
}

// pdd_spot: automatically_derived's comment names the syntax context after its #.
//@ ensures \result === 4
export function spotDerivedContext(): number {
  return derivedContext("#[automatically_derived /* 442#4 */]");
}

// pdd_spot: a longer word that ends in automatically_derived names no context.
//@ ensures \result === 0 - 1
export function spotPrefixedWordNamesNone(): number {
  return derivedContext("#[not_automatically_derived /* 1#2 */]");
}

// pdd_spot: automatically_derived with no comment names no context.
//@ ensures \result === 0 - 1
export function spotNoCommentNamesNone(): number {
  return derivedContext("#[automatically_derived]");
}

// pdd_spot: a span reads its file, numbers and context from the end back.
//@ ensures \result.ok && \result.file === "src/lib.rs" && \result.fromLine === "22" && \result.toColumn === "47" && \result.context === "9"
export function spotSpanRead(): SpanRead {
  return readSpanText("src/lib.rs:22:42: 22:47 (#9)");
}

// pdd_spot: a file whose name holds colons keeps them.
//@ ensures \result.ok && \result.file === "C:/w/a:b.rs"
export function spotSpanFileWithColons(): SpanRead {
  return readSpanText("C:/w/a:b.rs:3:14: 3:19 (#0)");
}

// pdd_spot: a text with no numbers reads as no span.
//@ ensures !\result.ok
export function spotNoSpan(): SpanRead {
  return readSpanText("no-location (#0)");
}

// pdd_spot: a local expansion's id reads as its number.
//@ ensures \result === 12
export function spotLocalExpansion(): number {
  return localExpansionOf("crate0::{{expn12}}");
}

// pdd_spot: another crate's expansion reads as none.
//@ ensures \result === 0 - 1
export function spotOtherCrateExpansion(): number {
  return localExpansionOf("crate1::{{expn12}}");
}

// pdd_spot: a comma right before a closing brace is left out.
//@ ensures \result === false
export function spotCommaBeforeBraceDropped(): boolean {
  return keptToken(["x", ",", "}"], 1);
}

// pdd_spot: a comma before anything else is kept.
//@ ensures \result === true
export function spotCommaBeforeParenKept(): boolean {
  return keptToken([",", ")"], 0);
}

// pdd_spot: a place that differs and lies around the stretch is found.
//@ ensures \result === 1
export function spotPlaceAround(): number {
  const ends = [10, 4, 6];
  const differs = [false, true, true];
  return aroundOf([0, 2, 5], ends, differs, furthestDiffering(ends, differs), 3, 4);
}

// pdd_spot: a place around the stretch that doesn't differ is never found.
//@ ensures \result === 0 - 1
export function spotSamePlaceNotFound(): number {
  const ends = [10, 4, 6];
  const differs = [false, true, true];
  return aroundOf([0, 2, 5], ends, differs, furthestDiffering(ends, differs), 3, 5);
}

// pdd_spot: an offset after marks reads back less their lengths.
//@ ensures !\result.inside && \result.offset === 3
export function spotOffsetAfterMarks(): Unmarked {
  const ats = [0, 3, 3, 10];
  const lengths = [2, 3, 1, 2];
  return unmarkedAt(ats, lengths, markedStarts(ats, lengths), 9);
}

// pdd_spot: an offset inside a mark reads back as none.
//@ ensures \result.inside
export function spotOffsetInsideMark(): Unmarked {
  const ats = [0, 3, 3, 10];
  const lengths = [2, 3, 1, 2];
  return unmarkedAt(ats, lengths, markedStarts(ats, lengths), 6);
}
