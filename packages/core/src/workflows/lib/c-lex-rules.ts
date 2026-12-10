// How the C lexer of mutants.ts, the scanner that finds C's mutation sites and PAL's annotations, reads a C file: which
// offsets it reads once each line that ends in a backslash is joined to the next, as C's phase 2 does, and how it splits
// what it reads into white space, comments, literals, names and punctuation. This is that scanner's reading, not C's full
// grammar: a name is any run of the name characters mutants.ts marks, so a number such as `1.5` is three segments, `r#x`
// is one name and `u8"s"` splits before its quote. mutants.ts hands in each unit's name-character test and code-point
// width, read with Unicode's tables; this file only decides, so LemmaScript proves it (c-lex-rules.proof.lean).

/** An offset into the units. */
//@ type nat
type Offset = number;

/**
 * The C scanner's reading of a spliced text, as segments in order, each from its start to its end with its kind: `space`,
 * `comment`, `literal` (a string or a char), `word` (a run of name characters: a name, a keyword or a number) or `punct`.
 */
export interface CSegments {
  starts: number[];
  ends: number[];
  kinds: string[];
}

/** Whether the unit at `at` is `unit`. */
//@ pure
function unitIs(units: string[], at: number, unit: string): boolean {
  //@ ensures \result === unitIs(units, at, unit)
  return 0 <= at && at < units.length && units[at] === unit;
}

/** Whether the units from `at` spell the two units `first` and `second`. */
//@ pure
function pairAt(units: string[], at: number, first: string, second: string): boolean {
  //@ ensures \result === pairAt(units, at, first, second)
  return unitIs(units, at, first) && unitIs(units, at + 1, second);
}

/**
 * Whether the offset `at` is part of a line splice: a backslash just before a newline, or before a CR and a newline, or
 * that newline or CR.
 */
//@ pure
export function spliceAt(units: string[], at: number): boolean {
  //@ ensures \result === spliceAt(units, at)
  return (unitIs(units, at, "\\") && (unitIs(units, at + 1, "\n") || pairAt(units, at + 1, "\r", "\n")))
    || (unitIs(units, at, "\n") && (unitIs(units, at - 1, "\\") || pairAt(units, at - 2, "\\", "\r")))
    || (unitIs(units, at, "\r") && unitIs(units, at - 1, "\\") && unitIs(units, at + 1, "\n"));
}

/**
 * The offsets C reads in `units` once phase 2 joins each line that ends in a backslash to the next: every offset but a
 * splice's, in order.
 */
export function spliceOffsets(units: string[]): number[] {
  // C reads every offset of the text but each line splice's, once each and in order
  //@ ensures forall(k: nat, k < \result.length ==> 0 <= \result[k] && \result[k] < units.length && !spliceAt(units, \result[k]))
  //@ ensures forall(k: nat, k + 1 < \result.length ==> \result[k] < \result[k + 1])
  //@ ensures forall(p: nat, p < units.length && !spliceAt(units, p) ==> exists(k: nat, k < \result.length && \result[k] === p))
  const offsets: number[] = [];
  let at: Offset = 0;
  while (at < units.length) {
    //@ invariant at <= units.length
    //@ invariant forall(k: nat, k < offsets.length ==> 0 <= offsets[k] && offsets[k] < at && !spliceAt(units, offsets[k]))
    //@ invariant forall(k: nat, k + 1 < offsets.length ==> offsets[k] < offsets[k + 1])
    //@ invariant forall(p: nat, p < at && !spliceAt(units, p) ==> exists(k: nat, k < offsets.length && offsets[k] === p))
    //@ decreases units.length - at
    if (!spliceAt(units, at)) {
      offsets.push(at);
    }
    at = at + 1;
  }
  return offsets;
}

/** Whether a unit is JavaScript white space, as a regex's `\s` reads it. */
//@ pure
function spaceAt(units: string[], at: number): boolean {
  //@ ensures \result === spaceAt(units, at)
  return unitIs(units, at, "\t") || unitIs(units, at, "\n") || unitIs(units, at, "\u000b") || unitIs(units, at, "\f") || unitIs(units, at, "\r")
    || unitIs(units, at, " ") || unitIs(units, at, "\u00a0") || unitIs(units, at, "\u1680") || unitIs(units, at, "\u2000")
    || unitIs(units, at, "\u2001") || unitIs(units, at, "\u2002") || unitIs(units, at, "\u2003") || unitIs(units, at, "\u2004")
    || unitIs(units, at, "\u2005") || unitIs(units, at, "\u2006") || unitIs(units, at, "\u2007") || unitIs(units, at, "\u2008")
    || unitIs(units, at, "\u2009") || unitIs(units, at, "\u200a") || unitIs(units, at, "\u2028") || unitIs(units, at, "\u2029")
    || unitIs(units, at, "\u202f") || unitIs(units, at, "\u205f") || unitIs(units, at, "\u3000") || unitIs(units, at, "\ufeff");
}

/** A rule: where a `//` comment that has reached `at` ends: at the first newline from `at`, which it leaves out, or the end. */
//@ pure
function lineRule(units: string[], at: number): number {
  //@ ensures \result === lineRule(units, at)
  //@ type at nat
  //@ decreases units.length - at
  return at >= units.length ? units.length : (units[at] === "\n" ? at : lineRule(units, at + 1));
}

/** A rule: where a block comment whose close may start at `at` ends: just past its first `*\/` from `at`, or the end. */
//@ pure
function closeRule(units: string[], at: number): number {
  //@ ensures \result === closeRule(units, at)
  //@ type at nat
  //@ decreases units.length - at
  return at + 1 >= units.length ? units.length : (pairAt(units, at, "*", "/") ? at + 2 : closeRule(units, at + 1));
}

/**
 * A rule: where a string or char literal that opens with the quote at `open` ends, read from `scan`: just past the first
 * unescaped quote like its own or the first unescaped newline, or the end. A backslash escapes the unit after it, a
 * newline too, so the literal goes on past an escaped newline that splicing left, as in two backslashes and two newlines.
 */
//@ pure
function quoteRule(units: string[], open: number, scan: number): number {
  //@ ensures \result === quoteRule(units, open, scan)
  //@ type open nat
  //@ type scan nat
  //@ decreases units.length - scan
  return scan >= units.length ? units.length
    : (units[scan] === units[open] || units[scan] === "\n" ? scan + 1
    : (units[scan] === "\\" ? quoteRule(units, open, scan + 2) : quoteRule(units, open, scan + 1)));
}

/** A rule: where a name that has reached `at` ends: past each name character from `at`, a wide one taking two units. */
//@ pure
function nameRule(units: string[], names: boolean[], wides: boolean[], at: number): number {
  //@ ensures \result === nameRule(units, names, wides, at)
  //@ type at nat
  //@ decreases units.length - at
  return at >= units.length ? at
    : (!names[at] ? at : (wides[at] && at + 1 < units.length ? nameRule(units, names, wides, at + 2) : nameRule(units, names, wides, at + 1)));
}

/**
 * How many units the punctuation at `at` takes: the longest of `<==>`, `==>`, `===`, `!==`, `->`, `=>`, `::`, `==`,
 * `!=`, `<=`, `>=`, `&&` and `||` that starts there, or one.
 */
//@ pure
function punctLength(units: string[], at: number): Offset {
  //@ ensures \result === punctLength(units, at)
  return pairAt(units, at, "<", "=") && pairAt(units, at + 2, "=", ">") ? 4
    : ((pairAt(units, at, "=", "=") && (unitIs(units, at + 2, ">") || unitIs(units, at + 2, "=")))
      || (pairAt(units, at, "!", "=") && unitIs(units, at + 2, "=")) ? 3
    : (pairAt(units, at, "-", ">") || pairAt(units, at, "=", ">") || pairAt(units, at, ":", ":") || pairAt(units, at, "=", "=")
      || pairAt(units, at, "!", "=") || pairAt(units, at, "<", "=") || pairAt(units, at, ">", "=") || pairAt(units, at, "&", "&")
      || pairAt(units, at, "|", "|") ? 2 : 1));
}

/** The kind of what C reads at `at`: white space, a comment, a literal, a name (a number reads as one) or punctuation. */
//@ pure
function kindAt(units: string[], names: boolean[], at: number): string {
  //@ ensures \result === kindAt(units, names, at)
  //@ type at nat
  return spaceAt(units, at) ? "space"
    : (pairAt(units, at, "/", "/") || pairAt(units, at, "/", "*") ? "comment"
    : (unitIs(units, at, "\"") || unitIs(units, at, "'") ? "literal"
    : (at < units.length && names[at] ? "word" : "punct")));
}

/**
 * Where what C reads at `at` ends: one unit of white space; a `//` comment at its line's end; a block comment past its
 * first close; a literal past its quote or its line's end; a name past its last name character, after an `r#`; or the
 * punctuation's length.
 */
//@ pure
function endAt(units: string[], names: boolean[], wides: boolean[], at: number): number {
  //@ ensures \result === endAt(units, names, wides, at)
  //@ type at nat
  return spaceAt(units, at) ? at + 1
    : (pairAt(units, at, "/", "/") ? lineRule(units, at)
    : (pairAt(units, at, "/", "*") ? closeRule(units, at + 2)
    : (unitIs(units, at, "\"") || unitIs(units, at, "'") ? quoteRule(units, at, at + 1)
    : (at < units.length && names[at] ? nameRule(units, names, wides, pairAt(units, at, "r", "#") && at + 2 < units.length && names[at + 2] ? at + 2 : at)
    : at + punctLength(units, at)))));
}

/** The offset of the first newline from `at`, or the end. */
function lineEnd(units: string[], at: Offset): Offset {
  //@ requires at <= units.length
  //@ ensures \result === lineRule(units, at)
  let end: Offset = at;
  while (end < units.length && units[end] !== "\n") {
    //@ invariant at <= end && end <= units.length
    //@ invariant lineRule(units, end) === lineRule(units, at)
    //@ decreases units.length - end
    end = end + 1;
  }
  return end;
}

/** The offset just past the first `*\/` from `at`, or the end. */
function closeEnd(units: string[], at: Offset): Offset {
  //@ requires at <= units.length
  //@ ensures \result === closeRule(units, at)
  let scan: Offset = at;
  while (scan + 1 < units.length && !(units[scan] === "*" && units[scan + 1] === "/")) {
    //@ invariant at <= scan && scan <= units.length
    //@ invariant closeRule(units, scan) === closeRule(units, at)
    //@ decreases units.length - scan
    scan = scan + 1;
  }
  return scan + 1 < units.length ? scan + 2 : units.length;
}

/** The offset just past the string or char literal that opens with the quote at `at`. */
function quoteEnd(units: string[], at: Offset): Offset {
  //@ requires at < units.length
  //@ ensures \result === quoteRule(units, at, at + 1)
  let scan: Offset = at + 1;
  while (scan < units.length && units[scan] !== units[at] && units[scan] !== "\n") {
    //@ invariant at + 1 <= scan
    //@ invariant quoteRule(units, at, scan) === quoteRule(units, at, at + 1)
    //@ decreases units.length + 1 - scan
    scan = scan + (units[scan] === "\\" ? 2 : 1);
  }
  return scan < units.length ? scan + 1 : units.length;
}

/** The offset just past the name characters from `at`. */
function nameEnd(units: string[], names: boolean[], wides: boolean[], at: Offset): Offset {
  //@ requires at <= units.length
  //@ ensures \result === nameRule(units, names, wides, at)
  let end: Offset = at;
  while (end < units.length && names[end]) {
    //@ invariant at <= end && end <= units.length
    //@ invariant nameRule(units, names, wides, end) === nameRule(units, names, wides, at)
    //@ decreases units.length - end
    end = end + (wides[end] && end + 1 < units.length ? 2 : 1);
  }
  return end;
}

/**
 * The C scanner's reading of `units`, a spliced text as UTF-16 code units, left to right: at each offset, white space, a
 * comment, a literal, a name or punctuation, as {@link kindAt} and {@link endAt} decide, then on from its end. `names` says
 * which offsets start a name character and `wides` which start one of two units.
 */
export function cSegments(units: string[], names: boolean[], wides: boolean[]): CSegments {
  // The C scanner reads a spliced text as one run of segments from its start to its end, each what kindAt and endAt say it reads at its start
  //@ ensures \result.starts.length === \result.ends.length && \result.starts.length === \result.kinds.length
  //@ ensures units.length === 0 ==> \result.starts.length === 0
  //@ ensures units.length > 0 ==> \result.starts.length > 0 && \result.starts[0] === 0 && \result.ends[\result.ends.length - 1] === units.length
  //@ ensures forall(k: nat, k + 1 < \result.starts.length ==> \result.ends[k] === \result.starts[k + 1])
  //@ ensures forall(k: nat, k < \result.starts.length ==> \result.starts[k] < \result.ends[k])
  //@ ensures forall(k: nat, forall(s: nat, k < \result.starts.length && s === \result.starts[k] ==> s < units.length && \result.kinds[k] === kindAt(units, names, s) && \result.ends[k] === endAt(units, names, wides, s)))
  const starts: number[] = [];
  const ends: number[] = [];
  const kinds: string[] = [];
  // Each offset a callee returns goes through Math.trunc, which lsc reads as the value itself, so every offset an element
  // read is keyed by is a number by how it is built, as the backend's accessor check asks.
  let at: Offset = 0;
  while (at < units.length) {
    //@ invariant at <= units.length
    //@ invariant starts.length === ends.length && starts.length === kinds.length
    //@ invariant starts.length === 0 ==> at === 0
    //@ invariant starts.length > 0 ==> starts[0] === 0 && ends[ends.length - 1] === at
    //@ invariant forall(k: nat, k + 1 < starts.length ==> ends[k] === starts[k + 1])
    //@ invariant forall(k: nat, k < starts.length ==> starts[k] < ends[k])
    //@ invariant forall(k: nat, forall(s: nat, k < starts.length && s === starts[k] ==> s < units.length && kinds[k] === kindAt(units, names, s) && ends[k] === endAt(units, names, wides, s)))
    //@ decreases units.length - at
    let end: Offset = at + 1;
    if (spaceAt(units, at)) {
      end = at + 1;
    } else if (pairAt(units, at, "/", "/")) {
      end = Math.trunc(lineEnd(units, at));
    } else if (pairAt(units, at, "/", "*")) {
      end = Math.trunc(closeEnd(units, at + 2));
    } else if (unitIs(units, at, "\"") || unitIs(units, at, "'")) {
      end = Math.trunc(quoteEnd(units, at));
    } else if (names[at]) {
      end = Math.trunc(nameEnd(units, names, wides, pairAt(units, at, "r", "#") && at + 2 < units.length && names[at + 2] ? at + 2 : at));
    } else {
      end = at + Math.trunc(punctLength(units, at));
    }
    starts.push(at);
    ends.push(end);
    kinds.push(kindAt(units, names, at));
    at = end;
  }
  return { starts, ends, kinds };
}

// pdd_spot: a line splice is left out: of `a`, a backslash, a newline and `b`, C reads offsets 0 and 3.
//@ ensures \result === 3
export function spotSpliceLeftOut(): number {
  const offsets = spliceOffsets(["a", "\\", "\n", "b"]);
  return offsets[1]!;
}

// pdd_spot: a backslash before a CR and a newline is a splice too, so C reads nothing of the three.
//@ ensures \result === 0
export function spotCrLfSpliceLeftOut(): number {
  const offsets = spliceOffsets(["\\", "\r", "\n"]);
  return offsets.length;
}

// pdd_spot: of two backslashes and a newline, the second backslash and the newline are the splice, and C reads the first.
//@ ensures \result === 1
export function spotBackslashBeforeSpliceKept(): number {
  const offsets = spliceOffsets(["\\", "\\", "\n"]);
  return offsets.length;
}

// pdd_spot: a `//` comment ends at its line's newline, unit 3, which it leaves out.
//@ ensures \result === 3
export function spotLineCommentEndsBeforeNewline(): number {
  const segments = cSegments(["/", "/", "x", "\n", "y"], [false, false, true, false, true], [false, false, false, false, false]);
  return segments.ends[0]!;
}

// pdd_spot: a block comment closes at its first `*\/`: `/**/*\/` ends at unit 4.
//@ ensures \result === 4
export function spotBlockCommentClosesAtFirstClose(): number {
  const segments = cSegments(["/", "*", "*", "/", "*", "/"], [false, false, false, false, false, false], [false, false, false, false, false, false]);
  return segments.ends[0]!;
}

// pdd_spot: an escaped quote doesn't close a string: `"\""` is one literal, four units long.
//@ ensures \result === 4
export function spotEscapedQuoteStaysInString(): number {
  const segments = cSegments(["\"", "\\", "\"", "\""], [false, false, false, false], [false, false, false, false]);
  return segments.ends[0]!;
}

// pdd_spot: a char literal left open runs to its line's end and takes the newline: `'a`, a newline and `b` ends at unit 3.
//@ ensures \result === 3
export function spotOpenCharTakesItsNewline(): number {
  const segments = cSegments(["'", "a", "\n", "b"], [false, true, false, true], [false, false, false, false]);
  return segments.ends[0]!;
}

// pdd_spot: punctuation is the longest that starts there: `<==>x` starts with four units of it.
//@ ensures \result === 4
export function spotLongestPunctuation(): number {
  const segments = cSegments(["<", "=", "=", ">", "x"], [false, false, false, false, true], [false, false, false, false, false]);
  return segments.ends[0]!;
}

// pdd_spot: a name character marked wide takes the unit after it, so a name of a wide character and `c` ends at unit 3.
//@ ensures \result === 3
export function spotWideNameCharacterTakesTwoUnits(): number {
  const segments = cSegments(["a", "b", "c", " "], [true, false, true, false], [true, false, false, false]);
  return segments.ends[0]!;
}

// pdd_spot: `r#x` reads as one name, ending at unit 3.
//@ ensures \result === 3
export function spotRawNameIsOneWord(): number {
  const segments = cSegments(["r", "#", "x", " "], [true, false, true, false], [false, false, false, false]);
  return segments.ends[0]!;
}

// pdd_spot: in `a->b` the arrow is its own token, from unit 1 to unit 3.
//@ ensures \result === 3
export function spotArrowIsOneToken(): number {
  const segments = cSegments(["a", "-", ">", "b"], [true, false, false, true], [false, false, false, false]);
  return segments.ends[1]!;
}

// pdd_spot: `x //y`, a newline, `"s"->z` reads as a word, white space, a comment, white space, a literal, punctuation and a
// word, starting at units 0, 1, 2, 5, 6, 9 and 11.
//@ ensures \result === true
export function spotMixedTextSegments(): boolean {
  const segments = cSegments(["x", " ", "/", "/", "y", "\n", "\"", "s", "\"", "-", ">", "z"],
    [true, false, false, false, true, false, false, true, false, false, false, true],
    [false, false, false, false, false, false, false, false, false, false, false, false]);
  return segments.kinds.join(" ") === "word space comment space literal punct word" && segments.starts.length === 7
    && segments.starts[0] === 0 && segments.starts[1] === 1 && segments.starts[2] === 2 && segments.starts[3] === 5
    && segments.starts[4] === 6 && segments.starts[5] === 9 && segments.starts[6] === 11;
}

// pdd_spot: the kinds of `x //y`, a newline, `"s"->z`, in order.
//@ ensures \result === "word space comment space literal punct word"
export function spotMixedTextKinds(): string {
  const segments = cSegments(["x", " ", "/", "/", "y", "\n", "\"", "s", "\"", "-", ">", "z"],
    [true, false, false, false, true, false, false, true, false, false, false, true],
    [false, false, false, false, false, false, false, false, false, false, false, false]);
  return segments.kinds.join(" ");
}
