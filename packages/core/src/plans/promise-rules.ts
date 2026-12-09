/**
 * The rules a promise comment is read by, as functions of plain values. A comment's lines read as a plan's sentences
 * when they split, run by run, into sentences each of which the plan allows. The caller reads each run's text and
 * passes in, as a table, which runs read as an allowed sentence: `fits[s][e]` for the run of lines `s` to `e - 1`.
 * A line's comment text is where its comment marks leave it: the caller trims the line, passes the white space it
 * reads lines with, and trims the text the cut names.
 */

/**
 * The start of the first run that a reading of the lines before each boundary ends with, or -1 where no reading of
 * them splits into runs the table allows. Boundary 0 starts every reading, so it reads 0.
 */
export function firstStarts(fits: boolean[][], n: number): number[] {
  //@ requires n >= 0 && fits.length === n
  //@ requires forall(s: nat, s < n ==> fits[s].length === n + 1)
  //@ type e nat
  //@ type s nat
  //@ ensures \result.length === n + 1 && \result[0] === 0
  // The reading rule reaches a boundary only through a run the table allows that starts at a boundary it reaches
  //@ ensures forall(k: nat, 0 < k && k <= n && \result[k] !== -1 ==> 0 <= \result[k] && \result[k] < k && \result[\result[k]] !== -1 && fits[\result[k]][k])
  // The reading rule reaches every boundary that a run the table allows leads to from a boundary it reaches, through the earliest such run
  //@ ensures forall(k: nat, forall(j: nat, j < k && k <= n && \result[j] !== -1 && fits[j][k] ==> \result[k] !== -1 && \result[k] <= j))
  const from: number[] = [0];
  let e = 1;
  while (e <= n) {
    //@ invariant 1 <= e && e <= n + 1 && from.length === e && from[0] === 0
    //@ invariant forall(k: nat, 0 < k && k < e && from[k] !== -1 ==> 0 <= from[k] && from[k] < k && from[from[k]] !== -1 && fits[from[k]][k])
    //@ invariant forall(k: nat, forall(j: nat, j < k && k < e && from[j] !== -1 && fits[j][k] ==> from[k] !== -1 && from[k] <= j))
    //@ decreases fits.length + 1 - e
    let first = -1;
    let s = 0;
    while (s < e) {
      //@ invariant s <= e
      //@ invariant first === -1 ==> forall(j: nat, j < s ==> !(from[j] !== -1 && fits[j][e]))
      //@ invariant first !== -1 ==> 0 <= first && first < s && from[first] !== -1 && fits[first][e] && forall(j: nat, j < first ==> !(from[j] !== -1 && fits[j][e]))
      //@ decreases e - s
      if (first === -1 && from[s] !== -1 && fits[s]![e]) first = s;
      s = s + 1;
    }
    from.push(first);
    e = e + 1;
  }
  return from;
}

/**
 * The boundaries of the reading `firstStarts` found for all `n` lines, from the last back to the first: each one the
 * start of the run that ends at the one before it.
 */
export function cutsOf(from: number[], n: number): number[] {
  //@ requires n >= 0 && from.length === n + 1 && from[0] === 0 && from[n] !== -1
  //@ requires forall(k: nat, 0 < k && k <= n && from[k] !== -1 ==> 0 <= from[k] && from[k] < k && from[from[k]] !== -1)
  // The reading rule's runs end at the last line, start at the first, and each starts where its reading reached the boundary it ends at
  //@ ensures \result.length >= 1 && \result[0] === n && \result[\result.length - 1] === 0 && forall(i: nat, i + 1 < \result.length ==> \result[i + 1] === from[\result[i]] && \result[i + 1] < \result[i])
  const cuts: number[] = [n];
  let k = n;
  while (k > 0) {
    //@ invariant 0 <= k && k <= n && from[k] !== -1
    //@ invariant cuts.length >= 1 && cuts.length + k <= n + 1 && cuts[0] === n && cuts[cuts.length - 1] === k
    //@ invariant forall(i: nat, i + 1 < cuts.length ==> cuts[i + 1] === from[cuts[i]] && cuts[i + 1] < cuts[i])
    //@ decreases from.length - cuts.length
    k = from[k]!;
    cuts.push(k);
  }
  return cuts;
}

/** Whether some run of `n` lines reads as the sentence the table marks: `hits[s][e]` for lines `s` to `e - 1`. */
export function anyRun(hits: boolean[][], n: number): boolean {
  //@ requires n >= 0 && hits.length === n
  //@ requires forall(s: nat, s < n ==> hits[s].length === n + 1)
  //@ type s nat
  //@ type e nat
  // The holding rule finds a sentence in a comment exactly when some run of its lines reads as that sentence
  //@ ensures \result <==> exists(j: nat, exists(k: nat, j < k && k <= n && hits[j][k]))
  let found = false;
  let s = 0;
  while (s < n) {
    //@ invariant s <= n
    //@ invariant found <==> exists(j: nat, exists(k: nat, j < s && j < k && k <= n && hits[j][k]))
    //@ decreases hits.length - s
    let e = s + 1;
    while (e <= n) {
      //@ invariant s + 1 <= e && e <= n + 1
      //@ invariant found <==> (exists(j: nat, exists(k: nat, j < s && j < k && k <= n && hits[j][k])) || exists(k: nat, s < k && k < e && hits[s][k]))
      //@ decreases hits.length + 1 - e
      if (hits[s]![e]) found = true;
      e = e + 1;
    }
    s = s + 1;
  }
  return found;
}

/**
 * The first of the candidates that shares the largest part of its words: `shared[i]` of the `pool[i]` words the text
 * and candidate `i` hold between them, or -1 when there is none.
 */
export function bestIndex(shared: number[], pool: number[]): number {
  //@ requires shared.length === pool.length
  //@ requires forall(i: nat, i < pool.length ==> pool[i] >= 1 && shared[i] >= 0)
  //@ type i nat
  // The nearest-sentence rule names the first candidate whose share of words is the largest
  //@ ensures (shared.length === 0 ==> \result === -1) && (shared.length > 0 ==> 0 <= \result && \result < shared.length && forall(j: nat, j < shared.length ==> shared[j] * pool[\result] <= shared[\result] * pool[j]) && forall(j: nat, j < \result ==> shared[j] * pool[\result] < shared[\result] * pool[j]))
  if (shared.length === 0) return -1;
  let best = 0;
  let i = 1;
  while (i < shared.length) {
    //@ invariant 1 <= i && i <= shared.length && 0 <= best && best < i
    //@ invariant forall(j: nat, j < i ==> shared[j] * pool[best] <= shared[best] * pool[j])
    //@ invariant forall(j: nat, j < best ==> shared[j] * pool[best] < shared[best] * pool[j])
    //@ decreases shared.length - i
    if (shared[i]! * pool[best]! > shared[best]! * pool[i]!) best = i;
    i = i + 1;
  }
  return best;
}

/** Whether `c` is one character of `spaces`, the white space the caller reads lines with. */
export function isSpaceIn(spaces: string, c: string): boolean {
  // Note: the rule itself, so a proof that imports this file can apply it to a given character.
  //@ ensures \result <==> (c.length === 1 && spaces.indexOf(c) >= 0)
  return c.length === 1 && spaces.indexOf(c) >= 0;
}

/** Whether `c` is one character of a word, as a regular expression's `\b` reads it: an ASCII letter or digit, or `_`. */
export function isWordChar(c: string): boolean {
  // Note: the rule itself, so a proof that imports this file can apply it to a given character.
  //@ ensures \result <==> (c.length === 1 && (c >= "A" && c <= "Z" || c >= "a" && c <= "z" || c >= "0" && c <= "9" || c === "_"))
  return c.length === 1 && (c >= "A" && c <= "Z" || c >= "a" && c <= "z" || c >= "0" && c <= "9" || c === "_");
}

/** Where the run of `ch` that starts at `at` in `text` ends. */
export function runEnd(text: string, at: number, ch: string): number {
  //@ type at nat
  //@ type i nat
  //@ requires at <= text.length
  //@ ensures at <= \result && \result <= text.length && forall(k: nat, at <= k && k < \result ==> text.slice(k, k + 1) === ch)
  //@ ensures \result === text.length || text.slice(\result, \result + 1) !== ch
  let i = at;
  while (i < text.length && text.slice(i, i + 1) === ch) {
    //@ invariant at <= i && i <= text.length && forall(k: nat, at <= k && k < i ==> text.slice(k, k + 1) === ch)
    //@ decreases text.length - i
    i = i + 1;
  }
  return i;
}

/** Where the run of white space that starts at `at` in `text` ends. */
export function spaceEnd(text: string, at: number, spaces: string): number {
  //@ type at nat
  //@ type i nat
  //@ requires at <= text.length
  //@ ensures at <= \result && \result <= text.length && forall(k: nat, at <= k && k < \result ==> isSpaceIn(spaces, text.slice(k, k + 1)))
  //@ ensures \result === text.length || !isSpaceIn(spaces, text.slice(\result, \result + 1))
  let i = at;
  let more = i < text.length;
  while (more) {
    //@ invariant at <= i && i <= text.length && forall(k: nat, at <= k && k < i ==> isSpaceIn(spaces, text.slice(k, k + 1)))
    //@ invariant more ==> i < text.length
    //@ invariant !more ==> i === text.length || !isSpaceIn(spaces, text.slice(i, i + 1))
    //@ decreases text.length - i + (more ? 1 : 0)
    if (isSpaceIn(spaces, text.slice(i, i + 1))) {
      i = i + 1;
      more = i < text.length;
    } else {
      more = false;
    }
  }
  return i;
}

/**
 * Where a comment's text starts and ends in a trimmed line, and the closer of the block comment the line leaves open,
 * or `comment` false when the line is code. `style` is 1 for `//` and `/* … *\/`, 2 for `\*` and `(* … *)`, and 0
 * for neither; `closer` is the closer of the block comment the line before left open, or "" for none.
 */
export interface Cut {
  comment: boolean;
  start: number;
  end: number;
  closer: string;
}

/** A block comment's cut, for a line that opens it with a mark and stars: up to `closer`, or open when it isn't there. */
export function blockCut(trimmed: string, closer: string): Cut {
  //@ requires trimmed.length >= 2 && trimmed.slice(1, 2) === "*"
  //@ ensures \result.comment && 2 <= \result.start && \result.start <= trimmed.length && forall(k: nat, 1 <= k && k < \result.start ==> trimmed.slice(k, k + 1) === "*")
  //@ ensures \result.start === trimmed.length || trimmed.slice(\result.start, \result.start + 1) !== "*"
  //@ ensures trimmed.slice(\result.start, trimmed.length).indexOf(closer) >= 0 ==> \result.end === \result.start + trimmed.slice(\result.start, trimmed.length).indexOf(closer) && \result.closer === ""
  //@ ensures trimmed.slice(\result.start, trimmed.length).indexOf(closer) < 0 ==> \result.end === trimmed.length && \result.closer === closer
  const stars = runEnd(trimmed, 1, "*");
  const close = trimmed.slice(stars, trimmed.length).indexOf(closer);
  if (close >= 0) return { comment: true, start: stars, end: stars + close, closer: "" };
  return { comment: true, start: stars, end: trimmed.length, closer: closer };
}

/** Where the text of a `//@ contract` annotation starts in a trimmed line that opens with `//@`, or -1 for any other. */
export function contractEnd(trimmed: string, spaces: string): number {
  //@ requires trimmed.length >= 3 && trimmed.slice(0, 3) === "//@"
  //@ ensures exists(s: nat, 3 <= s && s <= trimmed.length && forall(k: nat, 3 <= k && k < s ==> isSpaceIn(spaces, trimmed.slice(k, k + 1))) && (s === trimmed.length || !isSpaceIn(spaces, trimmed.slice(s, s + 1))) && (trimmed.slice(s, s + 8) === "contract" && (s + 8 === trimmed.length || !isWordChar(trimmed.slice(s + 8, s + 9))) ==> \result === s + 8) && (!(trimmed.slice(s, s + 8) === "contract" && (s + 8 === trimmed.length || !isWordChar(trimmed.slice(s + 8, s + 9)))) ==> \result === -1))
  const s = spaceEnd(trimmed, 3, spaces);
  if (trimmed.slice(s, s + 8) === "contract" && (s + 8 === trimmed.length || !isWordChar(trimmed.slice(s + 8, s + 9)))) return s + 8;
  return -1;
}

/**
 * How a trimmed line reads as a comment in `style` (1 for `//` and `/* … *\/`, 2 for `\*` and `(* … *)`, 0 for
 * neither), given the closer of the block comment the lines before left open, or "" for none.
 */
export function commentCut(trimmed: string, style: number, closer: string, spaces: string): Cut {
  // A line inside an open block comment is a comment that runs to the block's closer, which closes the block, or to the line's end
  //@ ensures closer !== "" ==> \result.comment && \result.end === (trimmed.indexOf(closer) >= 0 ? trimmed.indexOf(closer) : trimmed.length) && \result.start === (\result.end > 0 && trimmed.slice(0, 1) === "*" ? 1 : 0) && \result.closer === (trimmed.indexOf(closer) >= 0 ? "" : closer)
  // Outside a block comment, a //@ line is a comment only when it is a //@ contract line, whose text follows the word contract
  //@ ensures closer === "" && style === 1 && trimmed.slice(0, 3) === "//@" ==> \result.closer === "" && exists(s: nat, 3 <= s && s <= trimmed.length && forall(k: nat, 3 <= k && k < s ==> isSpaceIn(spaces, trimmed.slice(k, k + 1))) && (s === trimmed.length || !isSpaceIn(spaces, trimmed.slice(s, s + 1))) && (\result.comment <==> trimmed.slice(s, s + 8) === "contract" && (s + 8 === trimmed.length || !isWordChar(trimmed.slice(s + 8, s + 9)))) && (\result.comment ==> \result.start === s + 8 && \result.end === trimmed.length))
  // Outside a block comment, a line comment's text is what follows its slashes and the exclamation mark after them, if there is one
  //@ ensures closer === "" && style === 1 && trimmed.slice(0, 2) === "//" && trimmed.slice(0, 3) !== "//@" ==> \result.comment && \result.end === trimmed.length && \result.closer === "" && exists(s: nat, 2 <= s && s <= trimmed.length && forall(k: nat, k < s ==> trimmed.slice(k, k + 1) === "/") && (s === trimmed.length || trimmed.slice(s, s + 1) !== "/") && \result.start === (trimmed.slice(s, s + 1) === "!" ? s + 1 : s))
  // Outside a block comment, a line that opens one reads from after its opening stars to its closer, or to the line's end, which leaves the block open
  //@ ensures closer === "" && style === 1 && trimmed.slice(0, 2) === "/*" ==> \result.comment && 2 <= \result.start && \result.start <= trimmed.length && forall(k: nat, 1 <= k && k < \result.start ==> trimmed.slice(k, k + 1) === "*") && (\result.start === trimmed.length || trimmed.slice(\result.start, \result.start + 1) !== "*") && (trimmed.slice(\result.start, trimmed.length).indexOf("*/") >= 0 ==> \result.end === \result.start + trimmed.slice(\result.start, trimmed.length).indexOf("*/") && \result.closer === "") && (trimmed.slice(\result.start, trimmed.length).indexOf("*/") < 0 ==> \result.end === trimmed.length && \result.closer === "*/")
  //@ ensures closer === "" && style === 2 && trimmed.slice(0, 2) === "(*" ==> \result.comment && 2 <= \result.start && \result.start <= trimmed.length && forall(k: nat, 1 <= k && k < \result.start ==> trimmed.slice(k, k + 1) === "*") && (\result.start === trimmed.length || trimmed.slice(\result.start, \result.start + 1) !== "*") && (trimmed.slice(\result.start, trimmed.length).indexOf("*)") >= 0 ==> \result.end === \result.start + trimmed.slice(\result.start, trimmed.length).indexOf("*)") && \result.closer === "") && (trimmed.slice(\result.start, trimmed.length).indexOf("*)") < 0 ==> \result.end === trimmed.length && \result.closer === "*)")
  // Outside a block comment, a TLA+ line comment's text is what follows its backslash and stars
  //@ ensures closer === "" && style === 2 && trimmed.slice(0, 2) === "\\*" ==> \result.comment && \result.end === trimmed.length && \result.closer === "" && 2 <= \result.start && \result.start <= trimmed.length && forall(k: nat, 1 <= k && k < \result.start ==> trimmed.slice(k, k + 1) === "*") && (\result.start === trimmed.length || trimmed.slice(\result.start, \result.start + 1) !== "*")
  // Outside a block comment, a line that opens with none of its language's comment marks is code, never a comment
  //@ ensures closer === "" && !(style === 1 && (trimmed.slice(0, 2) === "//" || trimmed.slice(0, 2) === "/*")) && !(style === 2 && (trimmed.slice(0, 2) === "\\*" || trimmed.slice(0, 2) === "(*")) ==> !\result.comment && \result.closer === ""
  if (closer !== "") {
    const close = trimmed.indexOf(closer);
    const end = close >= 0 ? close : trimmed.length;
    const start = end > 0 && trimmed.slice(0, 1) === "*" ? 1 : 0;
    return { comment: true, start: start, end: end, closer: close >= 0 ? "" : closer };
  }
  if (style === 1 && trimmed.slice(0, 3) === "//@") {
    const words = contractEnd(trimmed, spaces);
    if (words >= 0) return { comment: true, start: words, end: trimmed.length, closer: "" };
    return { comment: false, start: 0, end: 0, closer: "" };
  }
  if (style === 1 && trimmed.slice(0, 2) === "//") {
    const slashes = runEnd(trimmed, 0, "/");
    const start = trimmed.slice(slashes, slashes + 1) === "!" ? slashes + 1 : slashes;
    return { comment: true, start: start, end: trimmed.length, closer: "" };
  }
  if (style === 1 && trimmed.slice(0, 2) === "/*") return blockCut(trimmed, "*/");
  if (style === 2 && trimmed.slice(0, 2) === "\\*") {
    const stars = runEnd(trimmed, 1, "*");
    return { comment: true, start: stars, end: trimmed.length, closer: "" };
  }
  if (style === 2 && trimmed.slice(0, 2) === "(*") return blockCut(trimmed, "*)");
  return { comment: false, start: 0, end: 0, closer: "" };
}
