// The comments and strings of a file's text, for every language mutants.ts reads with one left-to-right scanner: all
// but Rust and C, which have lexers of their own. mutants.ts hands in the text's UTF-16 code units, one string each, and
// fills its masks from the spans this returns; this file only decides, so LemmaScript proves it (mask-rules.proof.lean).

/** An offset into the units. */
//@ type nat
type Offset = number;

/**
 * What {@link maskSpans} finds, as half-open spans of unit offsets. A hidden span is a comment, a string, a spec string's
 * quote or a LemmaScript `//@`; a spec span is a spec written in the code's own file.
 */
export interface MaskSpans {
  hiddenStarts: number[];
  hiddenEnds: number[];
  specStarts: number[];
  specEnds: number[];
}

/** Whether the unit at `at` is `unit`. */
//@ pure
function unitIs(units: string[], at: number, unit: string): boolean {
  return 0 <= at && at < units.length && units[at] === unit;
}

/** Whether the units from `at` spell the two units `first` and `second`. */
//@ pure
function pairAt(units: string[], at: number, first: string, second: string): boolean {
  return unitIs(units, at, first) && unitIs(units, at + 1, second);
}

/** Whether the unit at `at` is a hexadecimal digit. */
//@ pure
function hexAt(units: string[], at: number): boolean {
  return unitIs(units, at, "0") || unitIs(units, at, "1") || unitIs(units, at, "2") || unitIs(units, at, "3") || unitIs(units, at, "4")
    || unitIs(units, at, "5") || unitIs(units, at, "6") || unitIs(units, at, "7") || unitIs(units, at, "8") || unitIs(units, at, "9")
    || unitIs(units, at, "a") || unitIs(units, at, "b") || unitIs(units, at, "c") || unitIs(units, at, "d") || unitIs(units, at, "e")
    || unitIs(units, at, "f") || unitIs(units, at, "A") || unitIs(units, at, "B") || unitIs(units, at, "C") || unitIs(units, at, "D")
    || unitIs(units, at, "E") || unitIs(units, at, "F");
}

/** Whether a unit is at `at` and it ends no line: anything but `\n`, `\r`, U+2028 and U+2029, as a regex's `.` reads. */
//@ pure
function lineUnitAt(units: string[], at: number): boolean {
  return 0 <= at && at < units.length && !unitIs(units, at, "\n") && !unitIs(units, at, "\r") && !unitIs(units, at, "\u2028")
    && !unitIs(units, at, "\u2029");
}

/**
 * Whether the `'` at `at` opens a character literal: `'a'`, or an escape `'\n'`, `'\x41'` or `'\u{1F600}'` with one to six
 * hex digits; not a Lean prime, a Rust lifetime or a lone quote.
 */
//@ pure
function charLiteralAt(units: string[], at: number): boolean {
  return (unitIs(units, at + 1, "\\") && (
    (unitIs(units, at + 2, "u") && unitIs(units, at + 3, "{") && hexAt(units, at + 4) && (
      pairAt(units, at + 5, "}", "'")
      || (hexAt(units, at + 5) && pairAt(units, at + 6, "}", "'"))
      || (hexAt(units, at + 5) && hexAt(units, at + 6) && pairAt(units, at + 7, "}", "'"))
      || (hexAt(units, at + 5) && hexAt(units, at + 6) && hexAt(units, at + 7) && pairAt(units, at + 8, "}", "'"))
      || (hexAt(units, at + 5) && hexAt(units, at + 6) && hexAt(units, at + 7) && hexAt(units, at + 8) && pairAt(units, at + 9, "}", "'"))
      || (hexAt(units, at + 5) && hexAt(units, at + 6) && hexAt(units, at + 7) && hexAt(units, at + 8) && hexAt(units, at + 9)
        && pairAt(units, at + 10, "}", "'"))))
    || (unitIs(units, at + 2, "x") && hexAt(units, at + 3) && hexAt(units, at + 4) && unitIs(units, at + 5, "'"))
    || (lineUnitAt(units, at + 2) && unitIs(units, at + 3, "'"))))
    || (!unitIs(units, at + 1, "\\") && unitIs(units, at + 2, "'") && !unitIs(units, at + 1, "'"));
}

/** Whether `language` reads `/*` block comments and backtick strings: TypeScript, C# and the other C-like languages. */
//@ pure
function cLike(language: string): boolean {
  return language === "c-like" || language === "typescript" || language === "csharp";
}

/** Whether `language`'s block comments nest: Lean's `/-`, and TLA+'s and F*'s `(*`. */
//@ pure
function nests(language: string): boolean {
  return language === "lean" || language === "tla" || language === "fstar";
}

/** Whether a LemmaScript `//@` is at `at`, in TypeScript. */
//@ pure
function specLineAt(units: string[], at: number, language: string): boolean {
  return language === "typescript" && pairAt(units, at, "/", "/") && unitIs(units, at + 2, "@");
}

/** Whether `language`'s line comment opens at `at`: `--` in Lean, `\*` in TLA+, `#` in Python, `//` otherwise. */
//@ pure
function lineCommentAt(units: string[], at: number, language: string): boolean {
  return (language === "lean" && pairAt(units, at, "-", "-")) || (language === "tla" && pairAt(units, at, "\\", "*"))
    || (language === "python" && unitIs(units, at, "#"))
    || (language !== "lean" && language !== "tla" && language !== "python" && pairAt(units, at, "/", "/"));
}

/** Whether `language`'s block comment opens at `at`: `/-` in Lean, `(*` in TLA+ and F*, `/*` in C-like languages. */
//@ pure
function blockOpenAt(units: string[], at: number, language: string): boolean {
  return (language === "lean" && pairAt(units, at, "/", "-")) || ((language === "tla" || language === "fstar") && pairAt(units, at, "(", "*"))
    || (cLike(language) && pairAt(units, at, "/", "*"));
}

/** Whether `language`'s block comment closes at `at`: `-/` in Lean, `*)` in TLA+ and F*, `*\/` otherwise. */
//@ pure
function blockCloseAt(units: string[], at: number, language: string): boolean {
  return (language === "lean" && pairAt(units, at, "-", "/")) || ((language === "tla" || language === "fstar") && pairAt(units, at, "*", ")"))
    || (language !== "lean" && language !== "tla" && language !== "fstar" && pairAt(units, at, "*", "/"));
}

/** Whether a Python triple-quoted string opens at `at`, with `"""` or `'''`. */
//@ pure
function tripleAt(units: string[], at: number, language: string): boolean {
  return language === "python" && ((pairAt(units, at, "\"", "\"") && unitIs(units, at + 2, "\""))
    || (pairAt(units, at, "'", "'") && unitIs(units, at + 2, "'")));
}

/**
 * Whether a one-line or template string opens at `at`: a `"` in every language, a backtick in C-like ones, and a `'` in
 * Python and TypeScript, or where it opens a character literal.
 */
//@ pure
function quoteAt(units: string[], at: number, language: string): boolean {
  return unitIs(units, at, "\"") || (cLike(language) && unitIs(units, at, "`"))
    || (unitIs(units, at, "'") && (language === "python" || language === "typescript" || charLiteralAt(units, at)));
}

/** Whether a comment, a string or a LemmaScript `//@` opens at `at`. */
//@ pure
function opensAt(units: string[], at: number, language: string): boolean {
  return specLineAt(units, at, language) || lineCommentAt(units, at, language) || blockOpenAt(units, at, language)
    || tripleAt(units, at, language) || quoteAt(units, at, language);
}

/** The offset of the first `\n` from `at`, or the end. */
function lineEnd(units: string[], at: Offset): Offset {
  //@ requires at <= units.length
  //@ ensures at <= \result && \result <= units.length
  //@ ensures \result < units.length ==> units[\result] === "\n"
  //@ ensures forall(p: nat, at <= p && p < \result ==> units[p] !== "\n")
  let end: Offset = at;
  while (end < units.length && units[end] !== "\n") {
    //@ invariant at <= end && end <= units.length
    //@ invariant forall(p: nat, at <= p && p < end ==> units[p] !== "\n")
    //@ decreases units.length - end
    end = end + 1;
  }
  return end;
}

/**
 * The offset just past the block comment that opens at `at`: past the close that brings it back to depth 0 where comments
 * nest, past its first close where they don't, or the end when it isn't closed.
 */
function blockEnd(units: string[], at: Offset, language: string): Offset {
  //@ requires blockOpenAt(units, at, language)
  //@ ensures at + 2 <= \result && \result <= units.length
  //@ ensures \result < units.length ==> blockCloseAt(units, \result - 2, language)
  //@ ensures !nests(language) ==> forall(p: nat, at + 2 <= p && p + 2 < \result ==> !blockCloseAt(units, p, language))
  let depth: Offset = 1;
  let scan: Offset = at + 2;
  while (scan < units.length && depth > 0) {
    //@ invariant at + 2 <= scan && scan <= units.length
    //@ invariant depth === 0 ==> blockCloseAt(units, scan - 2, language)
    //@ invariant !nests(language) ==> depth === 1 || depth === 0
    //@ invariant !nests(language) && depth === 1 ==> forall(p: nat, at + 2 <= p && p < scan ==> !blockCloseAt(units, p, language))
    //@ invariant !nests(language) && depth === 0 ==> forall(p: nat, at + 2 <= p && p < scan - 2 ==> !blockCloseAt(units, p, language))
    //@ decreases units.length - scan
    if (nests(language) && blockOpenAt(units, scan, language)) {
      depth = depth + 1;
      scan = scan + 2;
    } else if (blockCloseAt(units, scan, language)) {
      depth = depth - 1;
      scan = scan + 2;
    } else {
      scan = scan + 1;
    }
  }
  return scan;
}

/** The offset just past the Python triple-quoted string that opens at `at`: past its first closing triple, or the end. */
function tripleEnd(units: string[], at: Offset): Offset {
  //@ requires at + 3 <= units.length
  //@ ensures at + 3 <= \result && \result <= units.length
  //@ ensures \result < units.length ==> units[\result - 3] === units[at] && units[\result - 2] === units[at] && units[\result - 1] === units[at]
  //@ ensures forall(p: nat, at + 3 <= p && p + 3 < \result ==> !(units[p] === units[at] && units[p + 1] === units[at] && units[p + 2] === units[at]))
  let scan: Offset = at + 3;
  while (scan + 2 < units.length && !(units[scan] === units[at] && units[scan + 1] === units[at] && units[scan + 2] === units[at])) {
    //@ invariant at + 3 <= scan && scan <= units.length
    //@ invariant forall(p: nat, at + 3 <= p && p < scan ==> !(units[p] === units[at] && units[p + 1] === units[at] && units[p + 2] === units[at]))
    //@ decreases units.length - scan
    scan = scan + 1;
  }
  return scan + 2 < units.length ? scan + 3 : units.length;
}

/** How many backslashes come just before `at`, no further back than `from`: a unit is escaped when the count is odd. */
//@ pure
function backslashesBefore(units: string[], from: number, at: number): number {
  //@ type from nat
  //@ type at nat
  //@ decreases at - from
  return at > from ? (units[at - 1] === "\\" ? 1 + backslashesBefore(units, from, at - 1) : 0) : 0;
}

/**
 * Whether the unit at `at` stops the string that opens with the quote at `open`: its own quote, or a line's end when the
 * string may not run over lines.
 */
//@ pure
function stopsAt(units: string[], open: Offset, at: Offset): boolean {
  return open < units.length && at < units.length
    && (units[at] === units[open] || (units[open] !== "`" && units[at] === "\n"));
}

/**
 * Where the string that opens with the quote at `at` stops: at its closing quote, at a line's end unless it may run over
 * lines, or past the end; a backslash takes the unit after it with it.
 */
function quoteEnd(units: string[], at: Offset): Offset {
  //@ requires at < units.length
  //@ ensures at + 1 <= \result && \result <= units.length + 1
  //@ ensures \result < units.length ==> stopsAt(units, at, \result) && backslashesBefore(units, at + 1, \result) % 2 === 0
  //@ ensures forall(q: nat, at < q && q < \result && backslashesBefore(units, at + 1, q) % 2 === 0 ==> !stopsAt(units, at, q))
  let scan: Offset = at + 1;
  while (scan < units.length && units[scan] !== units[at] && (units[at] === "`" || units[scan] !== "\n")) {
    //@ invariant at + 1 <= scan && scan <= units.length + 1
    //@ invariant backslashesBefore(units, at + 1, scan) % 2 === 0
    //@ invariant forall(q: nat, at < q && q < scan && backslashesBefore(units, at + 1, q) % 2 === 0 ==> !stopsAt(units, at, q))
    //@ decreases units.length + 1 - scan
    scan = scan + (units[scan] === "\\" ? 2 : 1);
  }
  return scan;
}

/** Whether a unit is JavaScript white space, as a regex's `\s` reads it. */
//@ pure
function spaceAt(units: string[], at: number): boolean {
  return unitIs(units, at, "\t") || unitIs(units, at, "\n") || unitIs(units, at, "\u000b") || unitIs(units, at, "\f") || unitIs(units, at, "\r")
    || unitIs(units, at, " ") || unitIs(units, at, "\u00a0") || unitIs(units, at, "\u1680") || unitIs(units, at, "\u2000")
    || unitIs(units, at, "\u2001") || unitIs(units, at, "\u2002") || unitIs(units, at, "\u2003") || unitIs(units, at, "\u2004")
    || unitIs(units, at, "\u2005") || unitIs(units, at, "\u2006") || unitIs(units, at, "\u2007") || unitIs(units, at, "\u2008")
    || unitIs(units, at, "\u2009") || unitIs(units, at, "\u200a") || unitIs(units, at, "\u2028") || unitIs(units, at, "\u2029")
    || unitIs(units, at, "\u202f") || unitIs(units, at, "\u205f") || unitIs(units, at, "\u3000") || unitIs(units, at, "\ufeff");
}

/** Whether a `[` or a `,`, then only white space, comes just before `start`, no further back than `low`. */
function bracketBefore(units: string[], start: Offset, low: Offset): boolean {
  //@ ensures \result ==> exists(p: nat, low <= p && p < start && (units[p] === "[" || units[p] === ",") && forall(q: nat, p < q && q < start ==> spaceAt(units, q)))
  let p: Offset = start;
  let more = p > low && spaceAt(units, p - 1);
  while (more) {
    //@ invariant p <= start
    //@ invariant more ==> p > low && spaceAt(units, p - 1)
    //@ invariant forall(q: nat, p <= q && q < start ==> spaceAt(units, q))
    //@ decreases p
    p = p - 1;
    more = p > low && spaceAt(units, p - 1);
  }
  return p > low && (unitIs(units, p - 1, "[") || unitIs(units, p - 1, ","));
}

/** Whether `name` ends just before `end`, no further back than `low`, with a `[` or a `,` before it. */
function namedBefore(units: string[], end: Offset, low: Offset, name: string): boolean {
  return end >= low + name.length && units.slice(end - name.length, end).join("") === name && bracketBefore(units, end - name.length, low);
}

/**
 * Whether the `"` at `at` opens a pal-csharp spec attribute's string, as in `[Requires("x > 0")]`: within the 60 units
 * before it, a `[` or a `,`, a spec attribute's name, a `(` and then only white space.
 */
function specAttributeBefore(units: string[], at: Offset): boolean {
  //@ requires at <= units.length
  //@ ensures \result ==> exists(p: nat, p < at && units[p] === "(" && forall(q: nat, p < q && q < at ==> spaceAt(units, q)))
  const low: Offset = at >= 60 ? at - 60 : 0;
  let end: Offset = at;
  let more = end > low && spaceAt(units, end - 1);
  while (more) {
    //@ invariant end <= at
    //@ invariant more ==> end > low && spaceAt(units, end - 1)
    //@ invariant forall(q: nat, end <= q && q < at ==> spaceAt(units, q))
    //@ decreases end
    end = end - 1;
    more = end > low && spaceAt(units, end - 1);
  }
  if (end <= low || !unitIs(units, end - 1, "(")) return false;
  return namedBefore(units, end - 1, low, "Requires") || namedBefore(units, end - 1, low, "Ensures")
    || namedBefore(units, end - 1, low, "Invariant") || namedBefore(units, end - 1, low, "LoopInvariant")
    || namedBefore(units, end - 1, low, "Decreases");
}

/**
 * The comments and strings of `units`, a file's text as UTF-16 code units, in `language`, read left to right: each
 * comment or string runs from its opener to its closer, or to the end when it isn't closed. A spec written in the code's
 * own file stays code: a LemmaScript `//@` line hides only its `//@`, and a pal-csharp spec attribute's string only its
 * quotes.
 */
export function maskSpans(units: string[], language: string): MaskSpans {
  //@ ensures \result.hiddenStarts.length === \result.hiddenEnds.length && \result.specStarts.length === \result.specEnds.length
  //@ ensures forall(k: nat, k < \result.hiddenStarts.length ==> 0 <= \result.hiddenStarts[k] && \result.hiddenStarts[k] < \result.hiddenEnds[k] && \result.hiddenEnds[k] <= units.length)
  //@ ensures forall(k: nat, k + 1 < \result.hiddenStarts.length ==> \result.hiddenEnds[k] <= \result.hiddenStarts[k + 1])
  //@ ensures forall(p: nat, p < units.length && forall(k: nat, k < \result.hiddenStarts.length ==> p < \result.hiddenStarts[k] || \result.hiddenEnds[k] <= p) ==> !opensAt(units, p, language))
  //@ ensures forall(k: nat, k < \result.hiddenStarts.length ==> opensAt(units, \result.hiddenStarts[k], language) || (language === "csharp" && unitIs(units, \result.hiddenStarts[k], "\"") && \result.hiddenEnds[k] === \result.hiddenStarts[k] + 1))
  //@ ensures forall(k: nat, k < \result.hiddenStarts.length && specLineAt(units, \result.hiddenStarts[k], language) ==> \result.hiddenEnds[k] === \result.hiddenStarts[k] + 3)
  //@ ensures forall(k: nat, k < \result.hiddenStarts.length && !specLineAt(units, \result.hiddenStarts[k], language) && lineCommentAt(units, \result.hiddenStarts[k], language) ==> (\result.hiddenEnds[k] === units.length || units[\result.hiddenEnds[k]] === "\n") && forall(p: nat, \result.hiddenStarts[k] <= p && p < \result.hiddenEnds[k] ==> units[p] !== "\n"))
  //@ ensures forall(k: nat, k < \result.hiddenStarts.length && !specLineAt(units, \result.hiddenStarts[k], language) && !lineCommentAt(units, \result.hiddenStarts[k], language) && blockOpenAt(units, \result.hiddenStarts[k], language) ==> \result.hiddenStarts[k] + 2 <= \result.hiddenEnds[k] && (\result.hiddenEnds[k] < units.length ==> blockCloseAt(units, \result.hiddenEnds[k] - 2, language)) && (!nests(language) ==> forall(p: nat, \result.hiddenStarts[k] + 2 <= p && p + 2 < \result.hiddenEnds[k] ==> !blockCloseAt(units, p, language))))
  //@ ensures forall(k: nat, k < \result.hiddenStarts.length && !specLineAt(units, \result.hiddenStarts[k], language) && !lineCommentAt(units, \result.hiddenStarts[k], language) && !blockOpenAt(units, \result.hiddenStarts[k], language) && tripleAt(units, \result.hiddenStarts[k], language) ==> \result.hiddenStarts[k] + 3 <= \result.hiddenEnds[k] && (\result.hiddenEnds[k] < units.length ==> units[\result.hiddenEnds[k] - 1] === units[\result.hiddenStarts[k]] && units[\result.hiddenEnds[k] - 2] === units[\result.hiddenStarts[k]] && units[\result.hiddenEnds[k] - 3] === units[\result.hiddenStarts[k]]))
  //@ ensures forall(k: nat, forall(s: nat, forall(e: nat, k < \result.hiddenStarts.length && s === \result.hiddenStarts[k] && e === \result.hiddenEnds[k] && !specLineAt(units, s, language) && !lineCommentAt(units, s, language) && !blockOpenAt(units, s, language) && !tripleAt(units, s, language) ==> forall(q: nat, s < q && q + 1 < e && backslashesBefore(units, s + 1, q) % 2 === 0 ==> !stopsAt(units, s, q)) && (e < units.length ==> (s + 1 < e && stopsAt(units, s, e - 1) && backslashesBefore(units, s + 1, e - 1) % 2 === 0) || (language === "csharp" && unitIs(units, s, "\"") && e === s + 1)))))
  //@ ensures forall(k: nat, k < \result.specStarts.length ==> 0 <= \result.specStarts[k] && \result.specStarts[k] < \result.specEnds[k] && \result.specEnds[k] <= units.length && (specLineAt(units, \result.specStarts[k], language) || (language === "csharp" && unitIs(units, \result.specStarts[k], "\""))))
  //@ ensures forall(k: nat, k + 1 < \result.specStarts.length ==> \result.specStarts[k] < \result.specStarts[k + 1])
  //@ ensures forall(k: nat, k < \result.hiddenStarts.length && specLineAt(units, \result.hiddenStarts[k], language) ==> exists(j: nat, j < \result.specStarts.length && \result.specStarts[j] === \result.hiddenStarts[k]))
  //@ ensures forall(k: nat, k < \result.specStarts.length && specLineAt(units, \result.specStarts[k], language) ==> (\result.specEnds[k] === units.length || units[\result.specEnds[k]] === "\n") && forall(p: nat, \result.specStarts[k] <= p && p < \result.specEnds[k] ==> units[p] !== "\n"))
  //@ ensures forall(k: nat, forall(s: nat, forall(e: nat, k < \result.specStarts.length && s === \result.specStarts[k] && e === \result.specEnds[k] && !specLineAt(units, s, language) ==> forall(q: nat, s < q && q + 1 < e && backslashesBefore(units, s + 1, q) % 2 === 0 ==> !stopsAt(units, s, q)) && (e < units.length ==> s + 1 < e && stopsAt(units, s, e - 1) && backslashesBefore(units, s + 1, e - 1) % 2 === 0))))
  const hiddenStarts: number[] = [];
  const hiddenEnds: number[] = [];
  const specStarts: number[] = [];
  const specEnds: number[] = [];
  let at: Offset = 0;
  let specStringEnd = 0 - 1;
  while (at < units.length) {
    //@ decreases units.length - at
    if (at === specStringEnd) {
      hiddenStarts.push(at);
      hiddenEnds.push(at + 1);
      at = at + 1;
    } else if (specLineAt(units, at, language)) {
      specStarts.push(at);
      specEnds.push(lineEnd(units, at));
      hiddenStarts.push(at);
      hiddenEnds.push(at + 3);
      at = at + 3;
    } else if (lineCommentAt(units, at, language)) {
      const stop = lineEnd(units, at);
      hiddenStarts.push(at);
      hiddenEnds.push(stop);
      at = stop;
    } else if (blockOpenAt(units, at, language)) {
      const stop = blockEnd(units, at, language);
      hiddenStarts.push(at);
      hiddenEnds.push(stop);
      at = stop;
    } else if (tripleAt(units, at, language)) {
      const stop = tripleEnd(units, at);
      hiddenStarts.push(at);
      hiddenEnds.push(stop);
      at = stop;
    } else if (quoteAt(units, at, language)) {
      const scan = quoteEnd(units, at);
      const stop = scan < units.length ? scan + 1 : units.length;
      if (unitIs(units, at, "\"") && language === "csharp" && specAttributeBefore(units, at)) {
        specStarts.push(at);
        specEnds.push(stop);
        hiddenStarts.push(at);
        hiddenEnds.push(at + 1);
        specStringEnd = scan;
        at = at + 1;
      } else {
        hiddenStarts.push(at);
        hiddenEnds.push(stop);
        at = stop;
      }
    } else {
      at = at + 1;
    }
  }
  return { hiddenStarts, hiddenEnds, specStarts, specEnds };
}

// pdd_spot: in `a//b` and a line break, the line comment runs from its `//` to the line's end, unit 4, not past it.
//@ ensures \result === 4
export function spotLineCommentStopsAtLineEnd(): number {
  const spans = maskSpans(["a", "/", "/", "b", "\n", "c"], "c-like");
  return spans.hiddenEnds[0]!;
}

// pdd_spot: a LemmaScript `//@` line hides only its three units.
//@ ensures \result === 3
export function spotSpecLineHidesItsMarker(): number {
  const spans = maskSpans(["/", "/", "@", "x", "\n", "y"], "typescript");
  return spans.hiddenEnds[0]!;
}

// pdd_spot: a LemmaScript `//@` line is spec up to its line's end, unit 4.
//@ ensures \result === 4
export function spotSpecLineIsSpecToItsEnd(): number {
  const spans = maskSpans(["/", "/", "@", "x", "\n", "y"], "typescript");
  return spans.specEnds[0]!;
}

// pdd_spot: in TypeScript, a `"` and a `/*` inside a single-quoted string are part of the one string.
//@ ensures \result === 1
export function spotSingleQuotedStringIsOneSpan(): number {
  const spans = maskSpans(["'", "\"", "/", "*", "'", "x"], "typescript");
  return spans.hiddenStarts.length;
}

// pdd_spot: an escaped quote doesn't close a string: `"\""` is one string, four units long.
//@ ensures \result === 4
export function spotEscapedQuoteStaysInTheString(): number {
  const spans = maskSpans(["\"", "\\", "\"", "\"", "x"], "c-like");
  return spans.hiddenEnds[0]!;
}

// pdd_spot: a C-like block comment doesn't nest: `/*/**/*/` closes at its first `*/`, unit 6.
//@ ensures \result === 6
export function spotBlockCommentClosesAtItsFirstClose(): number {
  const spans = maskSpans(["/", "*", "/", "*", "*", "/", "*", "/"], "c-like");
  return spans.hiddenEnds[0]!;
}

// pdd_spot: a Python triple-quoted string runs to its closing triple, unit 7, past a `#` inside it.
//@ ensures \result === 7
export function spotTripleQuotedStringRunsToItsClose(): number {
  const spans = maskSpans(["'", "'", "'", "#", "'", "'", "'", "#"], "python");
  return spans.hiddenEnds[0]!;
}
