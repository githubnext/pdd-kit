/**
 * The flow chart of /pdd-graph, drawn from plain values in LemmaScript's faithful subset and proven in place: the plan's
 * milestones as boxes on one vertical spine, read top to bottom, each jump back a return line on the left into the box
 * it went back to, security's repair loop on the right and its two stops, or, below 57 columns, each jump a branch under
 * its box that names where it went. flow-rules.ts decides where each part goes; this file puts the parts in rows, in
 * Unicode and in ASCII at once, so the two styles take the same rows. flow.ts reads the groups into these values and
 * turns the rows into spans.
 *
 * A row is a list of parts, each a text at a column with its tone. A part is never put over another: a row takes a
 * part only at or past its end.
 */
import { armColumn, arrowLength, boxLeft, jumpFill, keptChars, railColumn, shapeIndex, spineBand, spineColumn, stopsBeside, wideFits } from "./flow-rules.ts";
import { milestoneShortName, statusMarkOf } from "./marks.ts";

/**
 * A milestone as the chart draws it: which it is, where it stands, the selectable item its label is (its place in the
 * items the panel can select, or -1 for none), its tries in words ("" for none), how often it was redone, the repairs
 * of the current round, the stop it ended in ("blocked", "failed", or "" for none), the stage it starts ("" for none)
 * with that stage's status, and the "+N earlier" fold after it (how many moves back it folds, 0 for none) with that
 * fold's item.
 */
export interface FlowBox {
  milestone: number;
  status: "done" | "now" | "to-do" | "stopped";
  item: number;
  tries: string;
  redone: number;
  repairs: number;
  stop: string;
  stage: string;
  stageStatus: "done" | "now" | "to-do" | "stopped";
  folded: number;
  foldItem: number;
}

/** A jump back: the place of the box it left among the boxes, the milestone it left, the milestone it went back to, its time as the chart prints it ("" for none), and its item. */
export interface FlowJump { box: number; from: number; to: number; clock: string; item: number }

/**
 * A part of a row: its text at its column, its tone ("" for none), the selectable item it shows (-1 for none), and the
 * box whose mark it is (-1 for none).
 */
export interface Part { col: number; text: string; tone: string; item: number; box: number }

/**
 * The chart in both styles: its rows in Unicode and in ASCII, what each row draws, and the row each box's mark is on.
 * Rows and kinds are in the same order in both styles.
 */
export interface FlowChart { unicode: Part[][]; ascii: Part[][]; kinds: string[]; boxRows: number[] }

/** The value that marks no item and no box. */
//@ pure
export function noPart(): number {
  // Note: -1, which no item and no box is.
  //@ ensures \result === -1
  return 0 - 1;
}

/** Where a row ends: its last part's column and length, or 0 for an empty row. */
//@ pure
export function rowEnd(row: Part[]): number {
  // Note: the call is the function itself, which the proofs that measure a row rely on.
  //@ ensures \result === rowEnd(row)
  return row.length === 0 ? 0 : row[row.length - 1]!.col + row[row.length - 1]!.text.length;
}

/** Whether the parts of `row` from part `k` on stand in order, each at or past the end of the one before it. */
//@ pure
export function orderedFrom(row: Part[], k: number): boolean {
  //@ type k nat
  //@ decreases row.length - k
  if (k + 1 >= row.length) return true;
  return row[k]!.col + row[k]!.text.length <= row[k + 1]!.col && orderedFrom(row, k + 1);
}

/** Whether no part of `row` stands over another: its first part at column 0 or later, and each at or past the end of the one before. */
//@ pure
export function ordered(row: Part[]): boolean {
  return (row.length === 0 || row[0]!.col >= 0) && orderedFrom(row, 0);
}

/** `row` with the text `text` put at column `col`, or `row` as it is when `col` is before its end. */
export function put(row: Part[], col: number, text: string, tone: string, item: number, box: number): Part[] {
  // No two labels or lines overlap
  //@ ensures ordered(row) ==> ordered(\result)
  // Note: a part at or past the row's end is put, and the row then ends where it does.
  //@ ensures col >= rowEnd(row) && col >= 0 ==> rowEnd(\result) === col + text.length
  //@ ensures col < rowEnd(row) || col < 0 ==> \result === row
  // Note: a part put goes after the row's parts, which stay as they were.
  //@ ensures col >= rowEnd(row) && col >= 0 ==> \result.length === row.length + 1 && \result[row.length].col === col && \result[row.length].text === text && \result[row.length].tone === tone && \result[row.length].item === item && \result[row.length].box === box
  //@ ensures col >= rowEnd(row) && col >= 0 ==> forall(k: nat, k < row.length && k < \result.length ==> \result[k] === row[k])
  if (col < rowEnd(row) || col < 0) return row;
  return [...row, { col, text, tone, item, box }];
}

/** `row` with `piece`, whose parts stand from column 0 on, put from column `col` on. */
export function putPiece(row: Part[], col: number, piece: Part[]): Part[] {
  //@ type k nat
  // No two labels or lines overlap
  //@ ensures ordered(row) ==> ordered(\result)
  let out = row;
  let k = 0;
  while (k < piece.length) {
    //@ invariant k <= piece.length
    //@ invariant ordered(row) ==> ordered(out)
    //@ decreases piece.length - k
    out = put(out, col + piece[k]!.col, piece[k]!.text, piece[k]!.tone, piece[k]!.item, piece[k]!.box);
    k = k + 1;
  }
  return out;
}

/** `piece` with the text `text` put at its end. */
export function cat(piece: Part[], text: string, tone: string, item: number, box: number): Part[] {
  // No two labels or lines overlap
  //@ ensures ordered(piece) ==> ordered(\result)
  // Note: the text goes at the end, which moves by its length.
  //@ ensures ordered(piece) ==> rowEnd(\result) === rowEnd(piece) + text.length
  // Note: the text is a part of its own after the piece's parts, which stay as they were.
  //@ ensures ordered(piece) ==> \result.length === piece.length + 1 && \result[piece.length].text === text && \result[piece.length].tone === tone && \result[piece.length].item === item && \result[piece.length].box === box
  //@ ensures ordered(piece) ==> forall(k: nat, k < piece.length && k < \result.length ==> \result[k] === piece[k])
  return put(piece, rowEnd(piece), text, tone, item, box);
}

/** Whether `text` is spaces only, or empty. */
export function blank(text: string): boolean {
  //@ type k nat
  let k = 0;
  let all = true;
  while (k < text.length) {
    //@ invariant k <= text.length
    //@ decreases text.length - k
    if (text.slice(k, k + 1) !== " ") all = false;
    k = k + 1;
  }
  return all;
}

/** `text` without the spaces it ends with. */
export function trimmed(text: string): string {
  //@ type n nat
  // Note: no longer than the text.
  //@ ensures \result.length <= text.length
  let n = text.length;
  while (n > 0 && text.slice(n - 1, n) === " ") {
    //@ invariant n <= text.length
    //@ decreases n
    n = n - 1;
  }
  return text.slice(0, n);
}

/** The text of `piece`, its parts' texts one after another. */
export function flatText(piece: Part[]): string {
  //@ type k nat
  let out = "";
  let k = 0;
  while (k < piece.length) {
    //@ invariant k <= piece.length
    //@ decreases piece.length - k
    out = out + piece[k]!.text;
    k = k + 1;
  }
  return out;
}

/** Half the length of `text`, rounded down: how far left of the spine a box of that text starts. */
export function halfOfText(text: string): number {
  //@ type k nat
  //@ type half nat
  // Note: half the length, rounded down, as boxLeft requires.
  //@ ensures 2 * \result <= text.length && text.length <= 2 * \result + 1
  let half = 0;
  let k = 0;
  while (k + 2 <= text.length) {
    //@ invariant k === 2 * half && k <= text.length
    //@ decreases text.length - k
    k = k + 2;
    half = half + 1;
  }
  return half;
}

/** A symbol of the chart in a style: `name` names it, and ASCII swaps each for plain characters. */
//@ pure
export function glyph(name: string, ascii: boolean): string {
  if (name === "solid") return ascii ? "=" : "─";
  if (name === "dotted") return ascii ? "." : "┄";
  if (name === "up") return ascii ? "|" : "│";
  if (name === "upDotted") return ascii ? ":" : "┊";
  if (name === "topLeft") return ascii ? "+" : "┌";
  if (name === "bottomLeft") return ascii ? "+" : "└";
  if (name === "tee") return ascii ? "+" : "├";
  if (name === "teeLeft") return ascii ? "+" : "┤";
  if (name === "cross") return ascii ? "+" : "┼";
  if (name === "topRight") return ascii ? "+" : "┐";
  if (name === "bottomRight") return ascii ? "+" : "┘";
  if (name === "right") return ascii ? ">" : "▶";
  if (name === "left") return ascii ? "<" : "◀";
  if (name === "back") return ascii ? "<-" : "↩";
  if (name === "dot") return ascii ? "-" : "·";
  if (name === "times") return ascii ? "x" : "×";
  if (name === "ellipsis") return ascii ? "..." : "…";
  return "";
}

/** `glyph` written `count` times, or nothing for a count of 0 or less. */
export function repeated(glyphText: string, count: number): string {
  let out = "";
  let k = 0;
  while (k < count) {
    //@ invariant k >= 0
    //@ decreases (count - k).toNat
    out = out + glyphText;
    k = k + 1;
  }
  return out;
}

/** A line `count` characters long: solid where the run went, dotted where it hasn't yet. */
export function line(count: number, solid: boolean, ascii: boolean): string {
  return repeated(glyph(solid ? "solid" : "dotted", ascii), count);
}

/** Whether milestone `m` decides something, drawn as a question: the reviewers, the person's approval and security testing. */
//@ pure
export function isQuestion(m: number): boolean {
  // Note: the reviewers, the approval and security testing are the questions.
  //@ ensures \result === (m === 2 || m === 4 || m === 6)
  return m === 2 || m === 4 || m === 6;
}

/** The answer the spine leads down from milestone `m`, after a space, or nothing. */
//@ pure
export function exitWords(m: number): string {
  if (m === 2 || m === 4) return " yes";
  if (m === 6) return " proven";
  return "";
}

/** The tone of a part that shows item `item`: selected when it is the selection, else `tone`. */
//@ pure
export function toneOf(item: number, selected: number, tone: string): string {
  // Note: only the selected item is in the selected tone.
  //@ ensures \result === (item >= 0 && item === selected ? "selected" : tone)
  return item >= 0 && item === selected ? "selected" : tone;
}

/** The tone of a milestone's name: strong while it is under way, muted while it is to do, else none. */
//@ pure
export function nameTone(status: "done" | "now" | "to-do" | "stopped"): string {
  // Note: bold when now, dim when to do, else normal ink.
  //@ ensures \result === (status === "now" ? "strong" : status === "to-do" ? "muted" : "")
  if (status === "now") return "strong";
  if (status === "to-do") return "muted";
  return "";
}

/** A mark one column wide, for a row too narrow for `[x]` in ASCII: x, *, o and !. */
//@ pure
export function narrowMark(status: "done" | "now" | "to-do" | "stopped"): string {
  if (status === "done") return "x";
  if (status === "now") return "*";
  if (status === "to-do") return "o";
  return "!";
}

/**
 * A milestone's shortest distinct name: the shortest start of its short name that starts no other, as `con` for the
 * contracts and `cod` for the code and its proof. A narrow branch ends in it, so branches to different boxes differ.
 */
//@ pure
export function shortestName(m: number): string {
  if (m === 0) return "i";
  if (m === 1) return "con";
  if (m === 2) return "r";
  if (m === 3) return "p";
  if (m === 4) return "a";
  if (m === 5) return "cod";
  if (m === 6) return "se";
  if (m === 7) return "sh";
  return "";
}

/** The milestone with the repair loop and the two stops. */
//@ pure
export function security(): number {
  return 6;
}

/** A box as the wide chart draws it, `[ ✓ intent ]` or `< ● reviewers? >`, for box `index` of the chart. */
export function boxPiece(b: FlowBox, index: number, selected: number, ascii: boolean): Part[] {
  // No two labels or lines overlap
  //@ ensures ordered(\result)
  // A box is its brackets, its mark, a space, its name and its closing bracket
  //@ ensures \result.length === 5 && \result[2].text === " "
  // A question is drawn in angle brackets, any other step in square brackets
  //@ ensures \result[0].text === (b.milestone === 2 || b.milestone === 4 || b.milestone === 6 ? "< " : "[ ") && \result[4].text === (b.milestone === 2 || b.milestone === 4 || b.milestone === 6 ? " >" : " ]")
  // The mark shows the box's status, in its status's tone, and is the box's mark
  //@ ensures \result[1].tone === b.status && \result[1].box === index
  //@ ensures b.status === "done" ==> \result[1].text === (ascii ? "[x]" : "✓")
  //@ ensures b.status === "now" ==> \result[1].text === (ascii ? "[>]" : "●")
  //@ ensures b.status === "to-do" ==> \result[1].text === (ascii ? "[ ]" : "○")
  //@ ensures b.status === "stopped" ==> \result[1].text === (ascii ? "[!]" : "✗")
  // The name is the milestone's short name, a question's with a question mark
  //@ ensures \result[3].text === (b.milestone === 0 ? "intent" : b.milestone === 1 ? "contracts" : b.milestone === 2 ? "reviewers?" : b.milestone === 3 ? "plan" : b.milestone === 4 ? "approval?" : b.milestone === 5 ? "code+proof" : b.milestone === 6 ? "security?" : b.milestone === 7 ? "ship" : "")
  // The name is the box's item, in the selected tone when it is the selection, else bold when now and dim when to do
  //@ ensures \result[3].item === b.item && \result[3].tone === (b.item >= 0 && b.item === selected ? "selected" : b.status === "now" ? "strong" : b.status === "to-do" ? "muted" : "")
  const noItem = noPart();
  const bracket = b.status === "now" ? "now" : "muted";
  const question = isQuestion(b.milestone);
  let p: Part[] = [];
  p = cat(p, question ? "< " : "[ ", bracket, noItem, noItem);
  p = cat(p, statusMarkOf(b.status, ascii), b.status, noItem, index);
  p = cat(p, " ", "", noItem, noItem);
  const baseTone = nameTone(b.status);
  const tone = toneOf(b.item, selected, baseTone);
  p = cat(p, milestoneShortName(b.milestone) + (question ? "?" : ""), tone, b.item, noItem);
  p = cat(p, question ? " >" : " ]", bracket, noItem, noItem);
  return p;
}

/** A box without its brackets, its mark first, as a narrow row shows it; with `oneColumn`, the mark takes one column in ASCII too. */
export function bareBoxPiece(b: FlowBox, index: number, selected: number, ascii: boolean, oneColumn: boolean): Part[] {
  // No two labels or lines overlap
  //@ ensures ordered(\result)
  const noItem = noPart();
  let p: Part[] = [];
  const narrow = narrowMark(b.status);
  const question = isQuestion(b.milestone);
  const baseTone = nameTone(b.status);
  const tone = toneOf(b.item, selected, baseTone);
  p = cat(p, oneColumn && ascii ? narrow : statusMarkOf(b.status, ascii), b.status, noItem, index);
  p = cat(p, " ", "", noItem, noItem);
  p = cat(p, milestoneShortName(b.milestone) + (question ? "?" : ""), tone, b.item, noItem);
  return p;
}

/** A stage's tag, its mark and name; with `oneColumn`, the mark takes one column in ASCII too. */
export function stagePiece(b: FlowBox, ascii: boolean, oneColumn: boolean): Part[] {
  // No two labels or lines overlap
  //@ ensures ordered(\result)
  const noItem = noPart();
  let p: Part[] = [];
  const narrow = narrowMark(b.stageStatus);
  p = cat(p, oneColumn && ascii ? narrow : statusMarkOf(b.stageStatus, ascii), b.stageStatus, noItem, noItem);
  p = cat(p, " ", "", noItem, noItem);
  p = cat(p, b.stage, "strong", noItem, noItem);
  return p;
}

/** The facts beside a box: its tries, and how often it was redone; nothing when it has neither. */
export function notePiece(b: FlowBox, ascii: boolean): Part[] {
  // No two labels or lines overlap
  //@ ensures ordered(\result)
  const noItem = noPart();
  let p: Part[] = [];
  if (b.tries !== "") {
    const counting = b.status === "now";
    const looped = counting && !ascii && b.milestone !== 6 && b.tries.slice(0, 4) === "try ";
    p = cat(p, looped ? "⟲ " + b.tries.slice(4, b.tries.length) : b.tries, counting ? "now" : "muted", noItem, noItem);
  }
  if (b.redone > 0) {
    if (p.length > 0) p = cat(p, ", ", "muted", noItem, noItem);
    const times = glyph("times", ascii);
    p = cat(p, "redone " + times + b.redone, "muted", noItem, noItem);
  }
  return p;
}

/** The answer a jump back takes out of milestone `m`: no, from a question that can refuse, else an edit. */
//@ pure
export function jumpWord(m: number): string {
  // Note: the reviewers and the approval answer no; security testing and the steps edit.
  //@ ensures \result === (m === 2 || m === 4 ? "no" : "edit")
  return m === 2 || m === 4 ? "no" : "edit";
}

/** A jump's time after its arrow, or its arrow alone when the record has no time. */
//@ pure
export function stampText(clock: string, ascii: boolean): string {
  // Note: the arrow back, ↩ or <- in ASCII, then the time when there is one.
  //@ ensures \result === (clock === "" ? (ascii ? "<-" : "↩") : (ascii ? "<-" : "↩") + " " + clock)
  return clock === "" ? glyph("back", ascii) : glyph("back", ascii) + " " + clock;
}

/** A jump's time alone, or its arrow when the record has no time. */
//@ pure
export function clockText(clock: string, ascii: boolean): string {
  return clock === "" ? glyph("back", ascii) : clock;
}

/** What the repair loop says: repair, or how many repairs the current round made. */
//@ pure
export function repairWords(repairs: number): string {
  if (repairs === 0) return "repair";
  return repairs + " repair" + (repairs === 1 ? "" : "s");
}

/** The stop the run ended in, when it stopped in this box: blocked, failed, or "" for none. */
//@ pure
export function stoppedIn(b: FlowBox): string {
  return b.status === "stopped" ? b.stop : "";
}

/** A jump's label as the wide chart shows it on its return line: ` no: ↩ 14:02 `. */
export function jumpLabel(m: number, j: FlowJump, selected: number, ascii: boolean): Part[] {
  // No two labels or lines overlap
  //@ ensures ordered(\result)
  // A jump's label is its answer, its arrow back with its time, and a space
  //@ ensures \result.length === 3 && \result[2].text === " "
  // A jump out of the reviewers or the approval answers no; any other jump is an edit
  //@ ensures \result[0].text === (m === 2 || m === 4 ? " no: " : " edit: ")
  // The arrow back, then the jump's time when it has one
  //@ ensures \result[1].text === (j.clock === "" ? (ascii ? "<-" : "↩") : (ascii ? "<-" : "↩") + " " + j.clock)
  // The arrow and time are the jump's item, in the selected tone when it is the selection
  //@ ensures \result[1].item === j.item && \result[1].tone === (j.item >= 0 && j.item === selected ? "selected" : "done")
  const noItem = noPart();
  let p: Part[] = [];
  const word = jumpWord(m);
  const stamp = stampText(j.clock, ascii);
  const tone = toneOf(j.item, selected, "done");
  p = cat(p, " " + word + ": ", "done", noItem, noItem);
  p = cat(p, stamp, tone, j.item, noItem);
  p = cat(p, " ", "done", noItem, noItem);
  return p;
}

/** A fold's label as the wide chart shows it: ` +2 earlier`. */
export function foldLabel(b: FlowBox, selected: number): Part[] {
  // No two labels or lines overlap
  //@ ensures ordered(\result)
  // A fold's label is a space and how many earlier moves it folds
  //@ ensures \result.length === 2 && \result[0].text === " " && \result[1].text === "+" + b.folded + " earlier"
  // It is the fold's item, in the selected tone when it is the selection
  //@ ensures \result[1].item === b.foldItem && \result[1].tone === (b.foldItem >= 0 && b.foldItem === selected ? "selected" : "muted")
  const noItem = noPart();
  let p: Part[] = [];
  p = cat(p, " ", "", noItem, noItem);
  const tone = toneOf(b.foldItem, selected, "muted");
  p = cat(p, "+" + b.folded + " earlier", tone, b.foldItem, noItem);
  return p;
}

/** The length of the text of `piece`, whose parts stand from column 0 on. */
export function pieceLength(piece: Part[]): number {
  return rowEnd(piece);
}

/** The longest of the jumps' and folds' labels of the wide chart, in a style. */
export function widestLabel(boxes: FlowBox[], jumps: FlowJump[], selected: number, ascii: boolean): number {
  //@ type j nat
  //@ type k nat
  let most = 0;
  let k = 0;
  while (k < boxes.length) {
    //@ invariant k <= boxes.length
    //@ decreases boxes.length - k
    if (boxes[k]!.folded > 0) {
      const fold = pieceLength(foldLabel(boxes[k]!, selected));
      if (fold > most) most = fold;
    }
    k = k + 1;
  }
  let j = 0;
  while (j < jumps.length) {
    //@ invariant j <= jumps.length
    //@ decreases jumps.length - j
    const label = pieceLength(jumpLabel(jumps[j]!.from, jumps[j]!, selected, ascii));
    if (label > most) most = label;
    j = j + 1;
  }
  return most;
}

/** The text of the longest box of the wide chart, in a style: the first of the longest. */
export function widestBox(boxes: FlowBox[], selected: number, ascii: boolean): string {
  //@ type k nat
  let most = "";
  let k = 0;
  while (k < boxes.length) {
    //@ invariant k <= boxes.length
    //@ decreases boxes.length - k
    const text = flatText(boxPiece(boxes[k]!, k, selected, ascii));
    if (text.length > most.length) most = text;
    k = k + 1;
  }
  return most;
}

/** The milestones the jumps went back to, lowest first, each once: each has a return line, ranked from the left. */
export function targetsOf(jumps: FlowJump[]): number[] {
  //@ type k nat
  //@ type m nat
  const out: number[] = [];
  let m = 0;
  while (m < 8) {
    //@ invariant m <= 8
    //@ decreases 8 - m
    let found = false;
    let k = 0;
    while (k < jumps.length) {
    //@ invariant k <= jumps.length
    //@ decreases jumps.length - k
      if (jumps[k]!.to === m) found = true;
      k = k + 1;
    }
    if (found) out.push(m);
    m = m + 1;
  }
  return out;
}

/** The place of the last jump into milestone `t` among the jumps, or -1 for none. */
export function lastInto(jumps: FlowJump[], t: number): number {
  //@ type k nat
  let at = noPart();
  let k = 0;
  while (k < jumps.length) {
    //@ invariant k <= jumps.length
    //@ decreases jumps.length - k
    if (jumps[k]!.to === t) at = k;
    k = k + 1;
  }
  return at;
}

/** The rank of target `t` among `targets`: how many stand left of its return line. */
export function rankOf(targets: number[], t: number): number {
  //@ type k nat
  let rank = 0;
  let k = 0;
  while (k < targets.length) {
    //@ invariant k <= targets.length
    //@ decreases targets.length - k
    if (targets[k]! < t) rank = rank + 1;
    k = k + 1;
  }
  return rank;
}

/**
 * The return lines that pass a row of milestone `m`'s part of the chart, `drawn` jumps in: those into a box above, or,
 * with `own`, into this one below its own row, with a jump still to come.
 */
export function passing(targets: number[], jumps: FlowJump[], m: number, drawn: number, own: boolean): number[] {
  //@ type k nat
  const out: number[] = [];
  let k = 0;
  while (k < targets.length) {
    //@ invariant k <= targets.length
    //@ decreases targets.length - k
    const t = targets[k]!;
    if ((t < m || (own && t === m)) && lastInto(jumps, t) >= drawn) out.push(t);
    k = k + 1;
  }
  return out;
}

/** `row` with a return line put at the column of each of `shown`, which stand lowest first. */
export function putRails(row: Part[], targets: number[], shown: number[], ascii: boolean): Part[] {
  //@ type k nat
  // No two labels or lines overlap
  //@ ensures ordered(row) ==> ordered(\result)
  const noItem = noPart();
  const up = glyph("up", ascii);
  let out = row;
  let k = 0;
  while (k < shown.length) {
    //@ invariant k <= shown.length
    //@ invariant ordered(row) ==> ordered(out)
    //@ decreases shown.length - k
    const rank = rankOf(targets, shown[k]!);
    out = put(out, railColumn(rank, ascii), up, "done", noItem, noItem);
    k = k + 1;
  }
  return out;
}

/** Where the wide chart puts its labels' column and its spine in a style, and how long the left stop is. */
export interface FlowGeometry { free: number; axis: number; leftStop: number }

/** The wide chart's columns at `width` in a style. */
export function geometryOf(boxes: FlowBox[], jumps: FlowJump[], width: number, selected: number, ascii: boolean): FlowGeometry {
  const targets = targetsOf(jumps);
  // The labels start where a return line after the last would stand: railColumn's place for the rank past the last,
  // which is freeColumn's column for that many return lines.
  const free = railColumn(targets.length, ascii);
  const half = halfOfText(widestBox(boxes, selected, ascii));
  const axis = spineColumn(spineBand(width, ascii), free, widestLabel(boxes, jumps, selected, ascii), half);
  const dot = glyph("dot", ascii);
  const leftArrow = glyph("left", ascii);
  const dotted = glyph("dotted", ascii);
  const dots = repeated(dotted, 3);
  const leftStop = ("blocked " + dot + " stop " + leftArrow + dots).length;
  return { free, axis, leftStop };
}

/** The across part of a jump's row: from its return line right to the labels' column, crossing each later return line it passes. */
export function acrossText(targets: number[], others: number[], target: number, free: number, last: boolean, ascii: boolean): string {
  //@ type k nat
  const from = railColumn(rankOf(targets, target), ascii);
  let out = glyph(last ? "bottomLeft" : "tee", ascii);
  let col = from + 1;
  while (col < free) {
    //@ decreases (free - col).toNat
    let crossing = false;
    let k = 0;
    while (k < others.length) {
      //@ invariant k <= others.length
      //@ decreases others.length - k
      const rail = railColumn(rankOf(targets, others[k]!), ascii);
      if (rail > from && rail === col) crossing = true;
      k = k + 1;
    }
    const piece = glyph(crossing ? "cross" : "solid", ascii);
    out = out + piece;
    col = col + 1;
  }
  return out;
}

/** `shown` with `target` left out. */
export function without(shown: number[], target: number): number[] {
  //@ type k nat
  const out: number[] = [];
  let k = 0;
  while (k < shown.length) {
    //@ invariant k <= shown.length
    //@ decreases shown.length - k
    if (shown[k]! !== target) out.push(shown[k]!);
    k = k + 1;
  }
  return out;
}

/** Of `shown`, the return lines left of column `col` in a style. */
export function leftOf(targets: number[], shown: number[], col: number, ascii: boolean): number[] {
  //@ type k nat
  const out: number[] = [];
  let k = 0;
  while (k < shown.length) {
    //@ invariant k <= shown.length
    //@ decreases shown.length - k
    if (railColumn(rankOf(targets, shown[k]!), ascii) < col) out.push(shown[k]!);
    k = k + 1;
  }
  return out;
}

/** What the wide chart draws for box `i` in a style: its rows, top to bottom, and the kind of each. */
export interface FlowSection { rows: Part[][]; kinds: string[] }

/** Where box `i` of the wide chart stands in a style: where it starts and ends, and the column of security's loop arm. */
export interface FlowBoxPlace { left: number; right: number; arm: number }

/** Where box `i` of the wide chart stands in a style. */
export function boxPlace(b: FlowBox, i: number, selected: number, ascii: boolean, at: FlowGeometry): FlowBoxPlace {
  const shape = boxPiece(b, i, selected, ascii);
  const shapeText = flatText(shape);
  const half = halfOfText(shapeText);
  const left = boxLeft(at.axis, shapeText.length, half, at.free);
  const right = left + shapeText.length;
  const repairs = " " + repairWords(b.repairs) + " ";
  const repairLength = repairs.length > 11 ? repairs.length : 11;
  const arm = armColumn(at.axis, right, repairLength);
  return { left, right, arm };
}

/** Box `i`'s own row of the wide chart: its stage's tag, the return lines passing it, the arrow into it, the box, security's loop, and its facts. */
export function headRow(boxes: FlowBox[], jumps: FlowJump[], i: number, drawn: number, selected: number, ascii: boolean, at: FlowGeometry): Part[] {
  //@ requires i >= 0
  //@ type t nat
  // No two labels or lines overlap
  //@ ensures ordered(\result)
  const noItem = noPart();
  const empty: Part[] = [];
  if (i >= boxes.length) return empty;
  const b = boxes[i]!;
  const m = b.milestone;
  const targets = targetsOf(jumps);
  const shape = boxPiece(b, i, selected, ascii);
  const place = boxPlace(b, i, selected, ascii, at);
  const left = place.left;
  const right = place.right;
  const arm = place.arm;
  const note = notePiece(b, ascii);
  const looped = b.repairs > 0;
  const loopTone = looped ? "done" : "muted";
  const hasArm = m === 6;
  const solid = glyph("solid", ascii);
  const rightArrow = glyph("right", ascii);
  const tag = stagePiece(b, ascii, false);
  const aboveIt = passing(targets, jumps, m, drawn, false);
  let head: Part[] = [];
  if (b.stage !== "") head = putPiece(head, 0, tag);
  head = putRails(head, targets, aboveIt, ascii);
  let isTarget = false;
  let t = 0;
  while (t < targets.length) {
    //@ invariant t <= targets.length
    //@ invariant ordered(head)
    //@ decreases targets.length - t
    if (targets[t]! === m) isTarget = true;
    t = t + 1;
  }
  if (isTarget) {
    const ownRank = rankOf(targets, m);
    const ownRail = railColumn(ownRank, ascii);
    if (left >= ownRail + 2) {
      const arrow = glyph("topLeft", ascii) + repeated(solid, arrowLength(ownRail, left)) + rightArrow;
      head = put(head, ownRail, arrow, "done", noItem, noItem);
    }
  }
  head = putPiece(head, left, shape);
  if (hasArm) {
    const loop = glyph("left", ascii) + line(arm - right - 1, looped, ascii) + glyph("topRight", ascii);
    head = put(head, right, loop, loopTone, noItem, noItem);
  }
  if (note.length > 0) head = putPiece(head, (hasArm ? arm : right) + 2, note);
  return head;
}

/** The "+N earlier" fold's row of box `b` of the wide chart, milestone `m`, `drawn` jumps in. */
export function foldRow(b: FlowBox, jumps: FlowJump[], drawn: number, selected: number, ascii: boolean, at: FlowGeometry, arm: number): Part[] {
  // No two labels or lines overlap
  //@ ensures ordered(\result)
  const noItem = noPart();
  const targets = targetsOf(jumps);
  const looped = b.repairs > 0;
  const armText = glyph(looped ? "up" : "upDotted", ascii);
  const up = glyph("up", ascii);
  const passingFold = passing(targets, jumps, b.milestone, drawn, true);
  const foldText = foldLabel(b, selected);
  let fold: Part[] = [];
  fold = putRails(fold, targets, passingFold, ascii);
  fold = putPiece(fold, at.free, foldText);
  fold = put(fold, at.axis, up, "done", noItem, noItem);
  if (b.milestone === 6) fold = put(fold, arm, armText, looped ? "done" : "muted", noItem, noItem);
  return fold;
}

/** The row of jump `j` back out of box `b` of the wide chart, `count` jumps drawn before it; `last` says it ends the chart. */
export function jumpRow(b: FlowBox, jumps: FlowJump[], j: number, count: number, last: boolean, selected: number, ascii: boolean, at: FlowGeometry, arm: number): Part[] {
  //@ requires j >= 0
  // No two labels or lines overlap
  //@ ensures ordered(\result)
  const noItem = noPart();
  const empty: Part[] = [];
  if (j >= jumps.length) return empty;
  const targets = targetsOf(jumps);
  const free = at.free;
  const axis = at.axis;
  const looped = b.repairs > 0;
  const armText = glyph(looped ? "up" : "upDotted", ascii);
  const solid = glyph("solid", ascii);
  const target = jumps[j]!.to;
  const shownHere = passing(targets, jumps, b.milestone, count, true);
  const others = without(shownHere, target);
  const targetRank = rankOf(targets, target);
  const rail = railColumn(targetRank, ascii);
  const label = jumpLabel(b.milestone, jumps[j]!, selected, ascii);
  const labelLength = pieceLength(label);
  const end = last ? glyph("bottomRight", ascii) : glyph("teeLeft", ascii);
  const leftRails = leftOf(targets, others, rail, ascii);
  const lastJump = lastInto(jumps, target);
  const across = acrossText(targets, others, target, free, lastJump === count, ascii);
  let jump: Part[] = [];
  jump = putRails(jump, targets, leftRails, ascii);
  jump = put(jump, rail, across, "done", noItem, noItem);
  jump = putPiece(jump, free, label);
  if (axis >= free + labelLength + 1) {
    const fill = repeated(solid, jumpFill(axis, free, labelLength)) + end;
    jump = put(jump, free + labelLength, fill, "done", noItem, noItem);
  }
  if (b.milestone === 6) jump = put(jump, arm, armText, looped ? "done" : "muted", noItem, noItem);
  return jump;
}

/** Security's repair loop and its stops in the wide chart, below its jumps, `count` jumps drawn: side by side when `beside`. */
export function stopRows(b: FlowBox, jumps: FlowJump[], count: number, ascii: boolean, at: FlowGeometry, arm: number, beside: boolean): Part[][] {
  // The ASCII style changes only the symbols
  //@ ensures \result.length === (beside ? 2 : 3)
  // No two labels or lines overlap
  //@ ensures forall(r: nat, r < \result.length ==> ordered(\result[r]))
  const noItem = noPart();
  const targets = targetsOf(jumps);
  const axis = at.axis;
  const looped = b.repairs > 0;
  const loopTone = looped ? "done" : "muted";
  const tee = glyph("tee", ascii);
  const rightArrow = glyph("right", ascii);
  const bottomRight = glyph("bottomRight", ascii);
  const repairs = " " + repairWords(b.repairs) + " ";
  const passed = passing(targets, jumps, b.milestone, count, true);
  const repairText = tee + line(1, looped, ascii) + repairs + line(arm - axis - 2 - repairs.length, looped, ascii) + bottomRight;
  let repair: Part[] = [];
  repair = putRails(repair, targets, passed, ascii);
  repair = put(repair, axis, repairText, loopTone, noItem, noItem);
  const stop = stoppedIn(b);
  const blockedTone = stop === "blocked" ? "stopped" : "muted";
  const failedTone = stop === "failed" ? "stopped" : "muted";
  const dot = glyph("dot", ascii);
  const blocked = "blocked " + dot + " stop";
  const failed = "failed " + dot + " stop";
  if (beside) {
    const leftText = blocked + " " + glyph("left", ascii) + line(3, stop === "blocked", ascii);
    const cross = glyph("cross", ascii);
    const rightText = line(3, stop === "failed", ascii) + rightArrow + " " + failed;
    let stops: Part[] = [];
    stops = putRails(stops, targets, passed, ascii);
    stops = put(stops, axis - leftText.length, leftText, blockedTone, noItem, noItem);
    stops = cat(stops, cross, stop === "" ? "muted" : "stopped", noItem, noItem);
    stops = cat(stops, rightText, failedTone, noItem, noItem);
    return [repair, stops];
  }
  const oneText = tee + line(1, stop === "blocked", ascii) + rightArrow + " " + blocked;
  const twoText = tee + line(1, stop === "failed", ascii) + rightArrow + " " + failed;
  let one: Part[] = [];
  one = putRails(one, targets, passed, ascii);
  one = put(one, axis, oneText, blockedTone, noItem, noItem);
  let two: Part[] = [];
  two = putRails(two, targets, passed, ascii);
  two = put(two, axis, twoText, failedTone, noItem, noItem);
  return [repair, one, two];
}

/** The spine's row from box `b` down to the next box, `count` jumps drawn: solid once the run reached it. */
export function spineRow(b: FlowBox, next: FlowBox, jumps: FlowJump[], count: number, ascii: boolean, at: FlowGeometry): Part[] {
  // No two labels or lines overlap
  //@ ensures ordered(\result)
  const noItem = noPart();
  const targets = targetsOf(jumps);
  const travelled = next.status !== "to-do";
  const passingSpine = passing(targets, jumps, b.milestone, count, true);
  const spineText = glyph(travelled ? "up" : "upDotted", ascii) + exitWords(b.milestone);
  let spine: Part[] = [];
  spine = putRails(spine, targets, passingSpine, ascii);
  spine = put(spine, at.axis, spineText, travelled ? "done" : "muted", noItem, noItem);
  return spine;
}

/** The rows of box `i`'s part of the wide chart in a style, `drawn` jumps in. */
export function wideSection(boxes: FlowBox[], jumps: FlowJump[], i: number, drawn: number, selected: number, ascii: boolean, at: FlowGeometry, beside: boolean): FlowSection {
  //@ requires i >= 0
  //@ type j nat
  //@ type r nat
  // Note: one kind for each row.
  //@ ensures \result.kinds.length === \result.rows.length
  // No two labels or lines overlap
  //@ ensures forall(r: nat, r < \result.rows.length ==> ordered(\result.rows[r]))
  if (i >= boxes.length) {
    const noRows: Part[][] = [];
    const noKinds: string[] = [];
    return { rows: noRows, kinds: noKinds };
  }
  const rows: Part[][] = [];
  const kinds: string[] = [];
  const b = boxes[i]!;
  const place = boxPlace(b, i, selected, ascii, at);
  const head = headRow(boxes, jumps, i, drawn, selected, ascii, at);
  rows.push(head);
  kinds.push("box");
  if (b.folded > 0) {
    const fold = foldRow(b, jumps, drawn, selected, ascii, at, place.arm);
    rows.push(fold);
    kinds.push("fold");
  }
  let count = drawn;
  let lastOfBox = 0 - 1;
  let j = 0;
  while (j < jumps.length) {
    //@ invariant j <= jumps.length
    //@ decreases jumps.length - j
    if (jumps[j]!.box === i) lastOfBox = j;
    j = j + 1;
  }
  j = 0;
  while (j < jumps.length) {
    //@ invariant j <= jumps.length
    //@ invariant kinds.length === rows.length
    //@ invariant forall(r: nat, r < rows.length ==> ordered(rows[r]))
    //@ decreases jumps.length - j
    if (jumps[j]!.box === i) {
      const jump = jumpRow(b, jumps, j, count, i + 1 === boxes.length && j === lastOfBox, selected, ascii, at, place.arm);
      rows.push(jump);
      kinds.push("jump");
      count = count + 1;
    }
    j = j + 1;
  }
  if (b.milestone === 6) {
    const tail = stopRows(b, jumps, count, ascii, at, place.arm, beside);
    let r = 0;
    while (r < tail.length) {
      //@ invariant r <= tail.length
      //@ invariant kinds.length === rows.length
      //@ invariant forall(g: nat, g < rows.length ==> ordered(rows[g]))
      //@ decreases tail.length - r
      rows.push(tail[r]!);
      kinds.push(r === 0 ? "repair" : beside ? "stops" : "stop");
      r = r + 1;
    }
  }
  if (i + 1 < boxes.length) {
    const spine = spineRow(b, boxes[i + 1]!, jumps, count, ascii, at);
    rows.push(spine);
    kinds.push("spine");
  }
  return { rows, kinds };
}

/** How many jumps leave the boxes before box `i`. */
export function jumpsBefore(jumps: FlowJump[], i: number): number {
  //@ type k nat
  let n = 0;
  let k = 0;
  while (k < jumps.length) {
    //@ invariant k <= jumps.length
    //@ decreases jumps.length - k
    if (jumps[k]!.box < i) n = n + 1;
    k = k + 1;
  }
  return n;
}

/** A row of the narrow chart: its shapes, fullest first, in Unicode and in ASCII, and what it draws. */
export interface FlowShapes { unicode: Part[][]; ascii: Part[][]; kind: string }

/** The shapes of a narrow row, built alike in both styles. */
export function shapesOf(unicode: Part[][], ascii: Part[][], kind: string): FlowShapes {
  // Note: the row holds the shapes it is given.
  //@ ensures \result.unicode === unicode && \result.ascii === ascii && \result.kind === kind
  return { unicode, ascii, kind };
}

/** A stage's tag's shapes in a style. */
export function stageShapes(b: FlowBox, ascii: boolean): Part[][] {
  // No two labels or lines overlap
  //@ ensures \result.length === 2 && forall(k: nat, k < \result.length ==> ordered(\result[k]))
  return [stagePiece(b, ascii, false), stagePiece(b, ascii, true)];
}

/** A box's shapes in a style: with its brackets, without them, and with a one-column mark. */
export function boxShapes(b: FlowBox, index: number, selected: number, ascii: boolean): Part[][] {
  // No two labels or lines overlap
  //@ ensures \result.length === 3 && forall(k: nat, k < \result.length ==> ordered(\result[k]))
  return [boxPiece(b, index, selected, ascii), bareBoxPiece(b, index, selected, ascii, false), bareBoxPiece(b, index, selected, ascii, true)];
}

/** A fold's shapes in a style: on its branch, or alone. */
export function foldShapes(b: FlowBox, joint: string, selected: number, ascii: boolean): Part[][] {
  // No two labels or lines overlap
  //@ ensures \result.length === 2 && forall(k: nat, k < \result.length ==> ordered(\result[k]))
  const noItem = noPart();
  const tone = toneOf(b.foldItem, selected, "muted");
  const lead = glyph(joint, ascii) + glyph("solid", ascii) + " ";
  let alone: Part[] = [];
  alone = cat(alone, "+" + b.folded + " earlier", tone, b.foldItem, noItem);
  let branch: Part[] = [];
  branch = cat(branch, lead, "done", noItem, noItem);
  branch = cat(branch, "+" + b.folded + " earlier", tone, b.foldItem, noItem);
  return [branch, alone];
}

/** A jump's shapes in a style: fullest first, dropping first the answer, then the line, then the arrow and the time, but never the box it went back to. */
export function jumpShapes(m: number, j: FlowJump, joint: string, selected: number, ascii: boolean): Part[][] {
  // No two labels or lines overlap
  //@ ensures \result.length === 7 && forall(k: nat, k < \result.length ==> ordered(\result[k]))
  const noItem = noPart();
  const tone = toneOf(j.item, selected, "done");
  const name = milestoneShortName(j.to);
  const stamp = stampText(j.clock, ascii);
  const clock = clockText(j.clock, ascii);
  const solid = glyph("solid", ascii);
  const jointText = glyph(joint, ascii);
  const word = jumpWord(m);
  const rightArrow = glyph("right", ascii);
  const short = shortestName(j.to);
  let full: Part[] = [];
  full = cat(full, jointText + solid + " " + word + " " + solid + rightArrow + " ", "done", noItem, noItem);
  full = cat(full, stamp, tone, j.item, noItem);
  full = cat(full, " to " + name, "done", noItem, noItem);
  let lined: Part[] = [];
  lined = cat(lined, jointText + solid + " ", "done", noItem, noItem);
  lined = cat(lined, stamp, tone, j.item, noItem);
  lined = cat(lined, " to " + name, "done", noItem, noItem);
  let jointed: Part[] = [];
  jointed = cat(jointed, jointText + " ", "done", noItem, noItem);
  jointed = cat(jointed, stamp, tone, j.item, noItem);
  jointed = cat(jointed, " " + name, "done", noItem, noItem);
  let stamped: Part[] = [];
  stamped = cat(stamped, stamp, tone, j.item, noItem);
  stamped = cat(stamped, " " + name, "done", noItem, noItem);
  let named: Part[] = [];
  named = cat(named, name + " ", "done", noItem, noItem);
  named = cat(named, clock, tone, j.item, noItem);
  let shortened: Part[] = [];
  shortened = cat(shortened, short + " ", "done", noItem, noItem);
  shortened = cat(shortened, clock, tone, j.item, noItem);
  let bare: Part[] = [];
  bare = cat(bare, short, tone, j.item, noItem);
  return [full, lined, jointed, stamped, named, shortened, bare];
}

/** A one-part shape. */
export function single(text: string, tone: string): Part[] {
  // No two labels or lines overlap
  //@ ensures ordered(\result)
  // Note: the text from column 0, so the row ends where the text does.
  //@ ensures rowEnd(\result) === text.length
  // Note: one part, the text in its tone.
  //@ ensures \result.length === 1 && \result[0].text === text && \result[0].tone === tone
  const noItem = noPart();
  let p: Part[] = [];
  p = cat(p, text, tone, noItem, noItem);
  return p;
}

/** The repair loop's shapes in a style. */
export function repairShapes(b: FlowBox, ascii: boolean): Part[][] {
  // No two labels or lines overlap
  //@ ensures \result.length === 4 && forall(k: nat, k < \result.length ==> ordered(\result[k]))
  const looped = b.repairs > 0;
  const tone = looped ? "done" : "muted";
  const words = repairWords(b.repairs);
  return [
    single(glyph("tee", ascii) + line(1, looped, ascii) + " " + words + " " + line(1, looped, ascii) + glyph("right", ascii) + " try again", tone),
    single(glyph("tee", ascii) + " " + words + ": try again", tone),
    single(words + ": try again", tone),
    single(words + ": retry", tone),
  ];
}

/** A stop's shapes in a style: the exit the run stopped in is solid where its line has room, and leads with the stopped mark where it hasn't. */
export function stopShapes(b: FlowBox, outcome: string, ascii: boolean): Part[][] {
  // No two labels or lines overlap
  //@ ensures \result.length === 4 && forall(k: nat, k < \result.length ==> ordered(\result[k]))
  const taken = stoppedIn(b) === outcome;
  const tone = taken ? "stopped" : "muted";
  const mark = taken ? statusMarkOf("stopped", ascii) + " " : "";
  const oneMark = taken ? (ascii ? narrowMark("stopped") : statusMarkOf("stopped", ascii)) + " " : "";
  return [
    single(glyph("tee", ascii) + line(1, taken, ascii) + " " + outcome + " " + line(1, taken, ascii) + glyph("right", ascii) + " stop", tone),
    single(glyph("tee", ascii) + " " + mark + outcome + ": stop", tone),
    single(mark + outcome + ": stop", tone),
    single(oneMark + outcome + ": stop", tone),
  ];
}

/** The narrow rows of box `i`'s part of the chart, each with its shapes in both styles. */
export function narrowSection(boxes: FlowBox[], jumps: FlowJump[], i: number, selected: number): FlowShapes[] {
  //@ requires i >= 0
  //@ type j nat
  // Reading top to bottom visits the boxes in milestone order, none dropped or repeated
  //@ ensures i < boxes.length ==> \result.length >= 1 + (boxes[i].stage !== "" ? 1 : 0)
  // The ASCII style changes only the symbols
  //@ ensures forall(r: nat, r < \result.length ==> \result[r].unicode.length >= 1 && \result[r].ascii.length === \result[r].unicode.length)
  // No two labels or lines overlap
  //@ ensures forall(r: nat, r < \result.length ==> forall(k: nat, k < \result[r].unicode.length && k < \result[r].ascii.length ==> ordered(\result[r].unicode[k]) && ordered(\result[r].ascii[k])))
  const rows: FlowShapes[] = [];
  if (i >= boxes.length) return rows;
  const b = boxes[i]!;
  const last = i + 1 >= boxes.length;
  if (b.stage !== "") {
    const stageU = stageShapes(b, false);
    const stageA = stageShapes(b, true);
    const stage = shapesOf(stageU, stageA, "stage");
    rows.push(stage);
  }
  const boxU = boxShapes(b, i, selected, false);
  const boxA = boxShapes(b, i, selected, true);
  const box = shapesOf(boxU, boxA, "box");
  rows.push(box);
  const noteU = notePiece(b, false);
  const noteA = notePiece(b, true);
  if (noteU.length > 0) {
    const note = shapesOf([noteU], [noteA], "note");
    rows.push(note);
  }
  let jumpCount = 0;
  let lastOfBox = 0 - 1;
  let j = 0;
  while (j < jumps.length) {
    //@ invariant j <= jumps.length
    //@ decreases jumps.length - j
    if (jumps[j]!.box === i) {
      jumpCount = jumpCount + 1;
      lastOfBox = j;
    }
    j = j + 1;
  }
  if (b.folded > 0) {
    const foldJoint = jumpCount === 0 && last ? "bottomLeft" : "tee";
    const foldU = foldShapes(b, foldJoint, selected, false);
    const foldA = foldShapes(b, foldJoint, selected, true);
    const fold = shapesOf(foldU, foldA, "fold");
    rows.push(fold);
  }
  j = 0;
  while (j < jumps.length) {
    //@ invariant j <= jumps.length
    //@ invariant rows.length >= 1 + (b.stage !== "" ? 1 : 0)
    //@ invariant forall(r: nat, r < rows.length ==> rows[r].unicode.length >= 1 && rows[r].ascii.length === rows[r].unicode.length)
    //@ invariant forall(r: nat, r < rows.length ==> forall(k: nat, k < rows[r].unicode.length && k < rows[r].ascii.length ==> ordered(rows[r].unicode[k]) && ordered(rows[r].ascii[k])))
    //@ decreases jumps.length - j
    if (jumps[j]!.box === i) {
      const joint = last && j === lastOfBox ? "bottomLeft" : "tee";
      const jumpU = jumpShapes(b.milestone, jumps[j]!, joint, selected, false);
      const jumpA = jumpShapes(b.milestone, jumps[j]!, joint, selected, true);
      const jump = shapesOf(jumpU, jumpA, "jump");
      rows.push(jump);
    }
    j = j + 1;
  }
  if (b.milestone === 6) {
    const repairU = repairShapes(b, false);
    const repairA = repairShapes(b, true);
    const repair = shapesOf(repairU, repairA, "repair");
    rows.push(repair);
    const blockedU = stopShapes(b, "blocked", false);
    const blockedA = stopShapes(b, "blocked", true);
    const blocked = shapesOf(blockedU, blockedA, "stop");
    rows.push(blocked);
    const failedU = stopShapes(b, "failed", false);
    const failedA = stopShapes(b, "failed", true);
    const failed = shapesOf(failedU, failedA, "stop");
    rows.push(failed);
  }
  if (i + 1 < boxes.length) {
    const travelled = boxes[i + 1]!.status !== "to-do";
    const tone = travelled ? "done" : "muted";
    const words = exitWords(b.milestone);
    const spineU = single(glyph(travelled ? "up" : "upDotted", false) + words, tone);
    const spineA = single(glyph(travelled ? "up" : "upDotted", true) + words, tone);
    const spine = shapesOf([spineU], [spineA], "spine");
    rows.push(spine);
  }
  return rows;
}

/** The lengths of `shapes`' texts. */
export function lengthsOf(shapes: Part[][]): number[] {
  //@ type k nat
  // Note: one length for each shape.
  //@ ensures \result.length === shapes.length
  const out: number[] = [];
  let k = 0;
  while (k < shapes.length) {
    //@ invariant k <= shapes.length
    //@ invariant out.length === k
    //@ decreases shapes.length - k
    const end = rowEnd(shapes[k]!);
    out.push(end);
    k = k + 1;
  }
  return out;
}





/** The first `n` characters of `text`, without the spaces it then ends with. */
export function keptText(text: string, n: number): string {
  // Note: no longer than `n`.
  //@ ensures n >= 0 ==> \result.length <= n
  const head = text.slice(0, n);
  const kept = trimmed(head);
  return kept;
}

/**
 * The first `n` characters of `shape`, whose parts stand from column 0 on: its parts with room, the last of them cut,
 * none empty. Each part from part `from` on shows the selection: the selected tone, and the selected item.
 */
export function prefixOf(shape: Part[], n: number, from: number, selected: number): Part[] {
  //@ requires n >= 0
  //@ type k nat
  // No two labels or lines overlap
  //@ ensures ordered(\result)
  // Note: no longer than `n`.
  //@ ensures rowEnd(\result) <= n
  let out: Part[] = [];
  let left = n;
  let k = 0;
  while (k < shape.length && left > 0) {
    //@ invariant k <= shape.length
    //@ invariant ordered(out)
    //@ invariant left >= 0 && rowEnd(out) + left <= n
    //@ decreases shape.length - k
    const text = shape[k]!.text;
    if (text.length > 0) {
      const take = left < text.length ? left : text.length;
      const shown = out.length >= from;
      out = cat(out, text.slice(0, take), shown ? "selected" : shape[k]!.tone, shown ? selected : shape[k]!.item, shape[k]!.box);
      left = left - take;
    }
    k = k + 1;
  }
  return out;
}

/** `piece`, in order, with the text `text` put at its end, which moves by its length. */
export function catEnd(piece: Part[], text: string, tone: string, item: number, box: number): Part[] {
  //@ requires ordered(piece)
  // No two labels or lines overlap
  //@ ensures ordered(\result)
  // Note: the row then ends past the text.
  //@ ensures rowEnd(\result) === rowEnd(piece) + text.length
  const out = cat(piece, text, tone, item, box);
  return out;
}

/** Whether a part of `row` is in the selected tone. */
export function showsSelection(row: Part[]): boolean {
  //@ type k nat
  let found = false;
  let k = 0;
  while (k < row.length) {
    //@ invariant k <= row.length
    //@ decreases row.length - k
    if (row[k]!.tone === "selected") found = true;
    k = k + 1;
  }
  return found;
}

/** Where the run of parts that `row` ends with, all of its last part's tone, starts. */
export function lastRunStart(row: Part[]): number {
  //@ type from nat
  if (row.length === 0) return 0;
  const tone = row[row.length - 1]!.tone;
  let from = row.length;
  while (from > 0 && row[from - 1]!.tone === tone) {
    //@ invariant from <= row.length
    //@ decreases from
    from = from - 1;
  }
  return from;
}

/**
 * `shape`, whose parts stand from column 0 on, cut to `width` columns: the characters it has room for, an ellipsis when
 * there is room for one, and no spaces at its end. When the cut leaves nothing of the selected item, the run of parts
 * of one tone it ends with shows the selection.
 */
export function cutShape(shape: Part[], width: number, selected: number, ascii: boolean): Part[] {
  //@ requires width >= 1
  // No two labels or lines overlap
  //@ ensures ordered(\result)
  // No row is wider than the width
  //@ ensures rowEnd(\result) <= width
  const noItem = noPart();
  const ellipsis = ascii ? "..." : "…";
  const total = rowEnd(shape);
  if (total < 0) return [];
  const kept = keptChars(total, width, ellipsis.length);
  const never = shape.length + 1;
  // A shape with room keeps every part, rebuilt from column 0 on, the empty ones left out.
  if (kept === total) {
    const whole = prefixOf(shape, total, never, selected);
    return whole;
  }
  const withEllipsis = width > ellipsis.length;
  // Without an ellipsis, the row keeps no spaces at its end.
  const flat = flatText(shape);
  const head = keptText(flat, kept);
  const n = withEllipsis ? kept : head.length;
  const first = prefixOf(shape, n, never, selected);
  const lastTone = first.length > 0 ? first[first.length - 1]!.tone : "";
  const lastItem = first.length > 0 ? first[first.length - 1]!.item : noItem;
  const row = withEllipsis ? catEnd(first, ellipsis, lastTone, lastItem, noItem) : first;
  if (!showsSelection(shape) || showsSelection(row) || row.length === 0) return row;
  // The selection was cut away: the run of parts of one tone the row ends with shows it.
  const from = lastRunStart(row);
  const shown = prefixOf(shape, n, from, selected);
  return withEllipsis ? catEnd(shown, ellipsis, "selected", selected, noItem) : shown;
}

/** Shape `k` of `shapes`, or the first when there is no shape `k`. */
export function shapeAt(shapes: Part[][], k: number): Part[] {
  //@ type q nat
  // Note: shape `k` itself, when there is one.
  //@ ensures 0 <= k && k < shapes.length ==> \result === shapes[k]
  const empty: Part[] = [];
  let chosen = shapes.length > 0 ? shapes[0]! : empty;
  let q = 0;
  while (q < shapes.length) {
    //@ invariant q <= shapes.length
    //@ invariant 0 <= k && k < q ==> chosen === shapes[k]
    //@ decreases shapes.length - q
    if (q === k) chosen = shapes[q]!;
    q = q + 1;
  }
  return chosen;
}

/** The chart in both styles at `width`, from its boxes in milestone order and its jumps back in chart order. */
export function flowChart(boxes: FlowBox[], jumps: FlowJump[], width: number, selected: number): FlowChart {
  //@ requires width >= 1
  //@ type i nat
  //@ type r nat
  //@ type q nat
  // The ASCII style changes only the symbols
  //@ ensures \result.ascii.length === \result.unicode.length && \result.kinds.length === \result.unicode.length
  // No row is wider than the width
  //@ ensures forall(r: nat, r < \result.unicode.length ==> rowEnd(\result.unicode[r]) <= width)
  //@ ensures forall(r: nat, r < \result.ascii.length ==> rowEnd(\result.ascii[r]) <= width)
  // No two labels or lines overlap
  //@ ensures forall(r: nat, r < \result.unicode.length ==> ordered(\result.unicode[r]))
  //@ ensures forall(r: nat, r < \result.ascii.length ==> ordered(\result.ascii[r]))
  // Reading top to bottom visits the boxes in milestone order, none dropped or repeated
  //@ ensures \result.boxRows.length === boxes.length
  //@ ensures forall(k: nat, k < \result.boxRows.length ==> 0 <= \result.boxRows[k] && \result.boxRows[k] < \result.unicode.length)
  //@ ensures forall(k: nat, k + 1 < \result.boxRows.length ==> \result.boxRows[k] < \result.boxRows[k + 1])
  const unicodeAt = geometryOf(boxes, jumps, width, selected, false);
  const asciiAt = geometryOf(boxes, jumps, width, selected, true);
  const beside = stopsBeside(width, unicodeAt.axis, unicodeAt.free, unicodeAt.leftStop, asciiAt.axis, asciiAt.free, asciiAt.leftStop);
  // The wide chart in both styles, row by row, and where each row ends.
  const wideU: Part[][] = [];
  const wideA: Part[][] = [];
  const wideKinds: string[] = [];
  const wideRows: number[] = [];
  const endsU: number[] = [];
  const endsA: number[] = [];
  let i = 0;
  while (i < boxes.length) {
    //@ invariant i <= boxes.length
    //@ invariant wideA.length === wideU.length && wideKinds.length === wideU.length && endsU.length === wideU.length && endsA.length === wideU.length
    //@ invariant forall(g: nat, g < wideU.length ==> endsU[g] === rowEnd(wideU[g]) && endsA[g] === rowEnd(wideA[g]) && ordered(wideU[g]) && ordered(wideA[g]))
    //@ invariant wideRows.length <= i
    //@ invariant forall(k: nat, k < wideRows.length ==> 0 <= wideRows[k] && wideRows[k] < wideU.length)
    //@ invariant forall(k: nat, k + 1 < wideRows.length ==> wideRows[k] < wideRows[k + 1])
    //@ decreases boxes.length - i
    const drawn = jumpsBefore(jumps, i);
    const u = wideSection(boxes, jumps, i, drawn, selected, false, unicodeAt, beside);
    const a = wideSection(boxes, jumps, i, drawn, selected, true, asciiAt, beside);
    // The two styles draw the same rows; each row is taken in both, or in neither.
    if (u.rows.length >= 1 && a.rows.length >= 1 && u.kinds.length >= 1) {
      const base = wideU.length;
      wideRows.push(base);
      let r = 0;
      while (r < u.rows.length && r < a.rows.length && r < u.kinds.length) {
        //@ invariant r <= u.rows.length
        //@ invariant wideU.length === base + r
        //@ invariant wideA.length === wideU.length && wideKinds.length === wideU.length && endsU.length === wideU.length && endsA.length === wideU.length
        //@ invariant forall(g: nat, g < wideU.length ==> endsU[g] === rowEnd(wideU[g]) && endsA[g] === rowEnd(wideA[g]) && ordered(wideU[g]) && ordered(wideA[g]))
        //@ invariant wideRows.length <= i + 1
        //@ invariant forall(k: nat, k < wideRows.length ==> 0 <= wideRows[k] && wideRows[k] <= base)
        //@ invariant forall(k: nat, k + 1 < wideRows.length ==> wideRows[k] < wideRows[k + 1])
        //@ decreases u.rows.length - r
        wideU.push(u.rows[r]!);
        wideA.push(a.rows[r]!);
        wideKinds.push(u.kinds[r]!);
        const endU = rowEnd(u.rows[r]!);
        const endA = rowEnd(a.rows[r]!);
        endsU.push(endU);
        endsA.push(endA);
        r = r + 1;
      }
    }
    i = i + 1;
  }
  if (wideRows.length === boxes.length && wideFits(width, endsU, endsA)) return { unicode: wideU, ascii: wideA, kinds: wideKinds, boxRows: wideRows };
  // Else each jump a branch: each row the fullest shape that fits in both styles, cut to the width.
  const unicode: Part[][] = [];
  const ascii: Part[][] = [];
  const kinds: string[] = [];
  const boxRows: number[] = [];
  i = 0;
  while (i < boxes.length) {
    //@ invariant i <= boxes.length
    //@ invariant ascii.length === unicode.length && kinds.length === unicode.length
    //@ invariant forall(g: nat, g < unicode.length ==> rowEnd(unicode[g]) <= width)
    //@ invariant forall(g: nat, g < ascii.length ==> rowEnd(ascii[g]) <= width)
    //@ invariant forall(g: nat, g < unicode.length ==> ordered(unicode[g]))
    //@ invariant forall(g: nat, g < ascii.length ==> ordered(ascii[g]))
    //@ invariant forall(k: nat, k < boxRows.length ==> 0 <= boxRows[k] && boxRows[k] < unicode.length)
    //@ invariant forall(k: nat, k + 1 < boxRows.length ==> boxRows[k] < boxRows[k + 1])
    //@ invariant boxRows.length === i
    //@ decreases boxes.length - i
    const shapes = narrowSection(boxes, jumps, i, selected);
    const lead = boxes[i]!.stage !== "" ? 1 : 0;
    if (lead < shapes.length) {
      const start = unicode.length;
      boxRows.push(start + lead);
      let q = 0;
      while (q < shapes.length) {
        //@ invariant q <= shapes.length
        //@ invariant unicode.length === start + q
        //@ invariant forall(k: nat, k < boxRows.length ==> 0 <= boxRows[k] && boxRows[k] <= start + lead)
        //@ invariant forall(k: nat, k + 1 < boxRows.length ==> boxRows[k] < boxRows[k + 1])
        //@ invariant boxRows.length === i + 1
        //@ invariant ascii.length === unicode.length && kinds.length === unicode.length
        //@ invariant forall(g: nat, g < unicode.length ==> rowEnd(unicode[g]) <= width)
        //@ invariant forall(g: nat, g < ascii.length ==> rowEnd(ascii[g]) <= width)
        //@ invariant forall(g: nat, g < unicode.length ==> ordered(unicode[g]))
        //@ invariant forall(g: nat, g < ascii.length ==> ordered(ascii[g]))
        //@ decreases shapes.length - q
        const row = shapes[q]!;
        const k = shapeIndex(width, lengthsOf(row.unicode), lengthsOf(row.ascii));
        const shapeU = shapeAt(row.unicode, k);
        const shapeA = shapeAt(row.ascii, k);
        const cutU = cutShape(shapeU, width, selected, false);
        const cutA = cutShape(shapeA, width, selected, true);
        unicode.push(cutU);
        ascii.push(cutA);
        kinds.push(row.kind);
        q = q + 1;
      }
    }
    i = i + 1;
  }
  return { unicode, ascii, kinds, boxRows };
}

// The proof tests of the chart live here, beside the helpers their contracts name.

// pdd_spot: A row 9 long cut to 5 columns ends by column 5.
//@ ensures \result <= 5
export function spotCutFitsWidth(): number {
  const shape = single("redone ×1", "muted");
  const row = cutShape(shape, 5, 0 - 1, false);
  return rowEnd(row);
}

// pdd_spot: A part put before the end of a row is left out, so nothing is drawn over the part already there.
//@ ensures \result === 1
export function spotPutOverIsLeftOut(): number {
  const row = single("intent", "");
  const over = put(row, 3, "x", "", 0 - 1, 0 - 1);
  return over.length;
}

// pdd_spot: A part put at the end of a row is drawn there, and the row then ends after it.
//@ ensures \result === 8
export function spotPutAtEnd(): number {
  const row = single("intent", "");
  const more = put(row, 6, "!!", "", 0 - 1, 0 - 1);
  return rowEnd(more);
}

// pdd_spot: Half of a box 5 long, rounded down, is 2.
//@ ensures \result === 2
export function spotHalfOfFive(): number {
  const half = halfOfText("abcde");
  return half;
}

// pdd_spot: A chart of one box draws the same rows in Unicode and in ASCII, and puts its box on one of them.
//@ ensures \result === true
export function spotOneBoxSameRows(): boolean {
  const noItem = noPart();
  const box: FlowBox = { milestone: 0, status: "now", item: 0, tries: "", redone: 0, repairs: 0, stop: "", stage: "Plan", stageStatus: "now", folded: 0, foldItem: noItem };
  const jumps: FlowJump[] = [];
  const chart = flowChart([box], jumps, 1, 0);
  return chart.unicode.length === chart.ascii.length && chart.boxRows.length === 1;
}

// pdd_spot: A box's row is one of the chart's rows.
//@ ensures \result === true
export function spotBoxRowIsARow(): boolean {
  const noItem = noPart();
  const box: FlowBox = { milestone: 3, status: "to-do", item: 3, tries: "", redone: 0, repairs: 0, stop: "", stage: "", stageStatus: "to-do", folded: 0, foldItem: noItem };
  const jumps: FlowJump[] = [];
  const chart = flowChart([box], jumps, 40, noItem);
  return chart.boxRows.length === 1 && chart.boxRows[0]! < chart.unicode.length;
}

// pdd_spot: In a chart of two boxes the first box's row comes before the second's.
//@ ensures \result === true
export function spotTwoBoxesInOrder(): boolean {
  const noItem = noPart();
  const first: FlowBox = { milestone: 0, status: "done", item: 0, tries: "", redone: 0, repairs: 0, stop: "", stage: "Plan", stageStatus: "now", folded: 0, foldItem: noItem };
  const second: FlowBox = { milestone: 1, status: "now", item: 1, tries: "", redone: 0, repairs: 0, stop: "", stage: "", stageStatus: "now", folded: 0, foldItem: noItem };
  const jumps: FlowJump[] = [];
  const chart = flowChart([first, second], jumps, 40, 0 - 1);
  return chart.boxRows.length === 2 && chart.boxRows[0]! < chart.boxRows[1]!;
}

// pdd_spot: At 3 columns the first row of a chart ends by column 3.
//@ ensures \result <= 3
export function spotChartFitsThree(): number {
  const noItem = noPart();
  const box: FlowBox = { milestone: 0, status: "now", item: 0, tries: "try 2 of 5", redone: 1, repairs: 0, stop: "", stage: "Plan", stageStatus: "now", folded: 0, foldItem: noItem };
  const jumps: FlowJump[] = [];
  const chart = flowChart([box], jumps, 3, 0);
  return chart.unicode.length > 0 ? rowEnd(chart.unicode[0]!) : 0;
}

// pdd_spot: The reviewers are a question, drawn in angle brackets.
//@ ensures \result === "< "
export function spotQuestionInAngles(): string {
  const noItem = noPart();
  const box: FlowBox = { milestone: 2, status: "now", item: 2, tries: "", redone: 0, repairs: 0, stop: "", stage: "", stageStatus: "now", folded: 0, foldItem: noItem };
  const piece = boxPiece(box, 2, 0 - 1, false);
  return piece[0]!.text;
}

// pdd_spot: The plan is a step, drawn in square brackets.
//@ ensures \result === "[ "
export function spotStepInSquareBrackets(): string {
  const noItem = noPart();
  const box: FlowBox = { milestone: 3, status: "to-do", item: 3, tries: "", redone: 0, repairs: 0, stop: "", stage: "", stageStatus: "to-do", folded: 0, foldItem: noItem };
  const piece = boxPiece(box, 3, 0 - 1, false);
  return piece[0]!.text;
}

// pdd_spot: A done box's mark is [x] in ASCII.
//@ ensures \result === "[x]"
export function spotDoneMarkInAscii(): string {
  const noItem = noPart();
  const box: FlowBox = { milestone: 0, status: "done", item: 0, tries: "", redone: 0, repairs: 0, stop: "", stage: "", stageStatus: "done", folded: 0, foldItem: noItem };
  const piece = boxPiece(box, 0, 0 - 1, true);
  return piece[1]!.text;
}

// pdd_spot: The box under way is marked ●.
//@ ensures \result === "●"
export function spotNowMark(): string {
  const noItem = noPart();
  const box: FlowBox = { milestone: 2, status: "now", item: 2, tries: "", redone: 0, repairs: 0, stop: "", stage: "", stageStatus: "now", folded: 0, foldItem: noItem };
  const piece = boxPiece(box, 2, 0 - 1, false);
  return piece[1]!.text;
}

// pdd_spot: A box still to do is marked ○.
//@ ensures \result === "○"
export function spotToDoMark(): string {
  const noItem = noPart();
  const box: FlowBox = { milestone: 5, status: "to-do", item: 5, tries: "", redone: 0, repairs: 0, stop: "", stage: "", stageStatus: "to-do", folded: 0, foldItem: noItem };
  const piece = boxPiece(box, 5, 0 - 1, false);
  return piece[1]!.text;
}

// pdd_spot: A stopped box's mark is [!] in ASCII.
//@ ensures \result === "[!]"
export function spotStoppedMarkInAscii(): string {
  const noItem = noPart();
  const box: FlowBox = { milestone: 6, status: "stopped", item: 6, tries: "", redone: 0, repairs: 0, stop: "", stage: "", stageStatus: "stopped", folded: 0, foldItem: noItem };
  const piece = boxPiece(box, 6, 0 - 1, true);
  return piece[1]!.text;
}

// pdd_spot: A box's mark is the mark of that box.
//@ ensures \result === 4
export function spotMarkIsTheBoxs(): number {
  const noItem = noPart();
  const box: FlowBox = { milestone: 4, status: "to-do", item: 4, tries: "", redone: 0, repairs: 0, stop: "", stage: "", stageStatus: "to-do", folded: 0, foldItem: noItem };
  const piece = boxPiece(box, 4, 0 - 1, false);
  return piece[1]!.box;
}

// pdd_spot: Security testing is named with a question mark.
//@ ensures \result === "security?"
export function spotQuestionName(): string {
  const noItem = noPart();
  const box: FlowBox = { milestone: 6, status: "now", item: 6, tries: "", redone: 0, repairs: 0, stop: "", stage: "", stageStatus: "now", folded: 0, foldItem: noItem };
  const piece = boxPiece(box, 6, 0 - 1, false);
  return piece[3]!.text;
}

// pdd_spot: The selected box's name is in the selected tone.
//@ ensures \result === "selected"
export function spotSelectedName(): string {
  const noItem = noPart();
  const box: FlowBox = { milestone: 1, status: "done", item: 1, tries: "", redone: 0, repairs: 0, stop: "", stage: "", stageStatus: "done", folded: 0, foldItem: noItem };
  const piece = boxPiece(box, 1, 1, false);
  return piece[3]!.tone;
}

// pdd_spot: The name of the box under way is bold when it isn't selected.
//@ ensures \result === "strong"
export function spotNowNameBold(): string {
  const noItem = noPart();
  const box: FlowBox = { milestone: 2, status: "now", item: 2, tries: "", redone: 0, repairs: 0, stop: "", stage: "", stageStatus: "now", folded: 0, foldItem: noItem };
  const piece = boxPiece(box, 2, 0 - 1, false);
  return piece[3]!.tone;
}

// pdd_spot: The name of a box still to do is dim.
//@ ensures \result === "muted"
export function spotToDoNameDim(): string {
  const noItem = noPart();
  const box: FlowBox = { milestone: 7, status: "to-do", item: 7, tries: "", redone: 0, repairs: 0, stop: "", stage: "", stageStatus: "to-do", folded: 0, foldItem: noItem };
  const piece = boxPiece(box, 7, 0 - 1, false);
  return piece[3]!.tone;
}

// pdd_spot: A jump back out of the reviewers answers no.
//@ ensures \result === " no: "
export function spotJumpFromReviewersAnswersNo(): string {
  const jump: FlowJump = { box: 2, from: 2, to: 1, clock: "14:02", item: 3 };
  const label = jumpLabel(2, jump, 0 - 1, false);
  return label[0]!.text;
}

// pdd_spot: A jump back out of security testing is an edit.
//@ ensures \result === " edit: "
export function spotJumpFromSecurityIsEdit(): string {
  const jump: FlowJump = { box: 6, from: 6, to: 1, clock: "16:40", item: 9 };
  const label = jumpLabel(6, jump, 0 - 1, false);
  return label[0]!.text;
}

// pdd_spot: A jump back shows its arrow and its time.
//@ ensures \result === "↩ 14:02"
export function spotJumpTime(): string {
  const jump: FlowJump = { box: 2, from: 2, to: 1, clock: "14:02", item: 3 };
  const label = jumpLabel(2, jump, 0 - 1, false);
  return label[1]!.text;
}

// pdd_spot: A jump back with no time shows its arrow alone, <- in ASCII.
//@ ensures \result === "<-"
export function spotJumpWithoutTimeInAscii(): string {
  const jump: FlowJump = { box: 2, from: 2, to: 1, clock: "", item: 3 };
  const label = jumpLabel(2, jump, 0 - 1, true);
  return label[1]!.text;
}

// pdd_spot: The selected jump's time is in the selected tone.
//@ ensures \result === "selected"
export function spotSelectedJump(): string {
  const jump: FlowJump = { box: 6, from: 6, to: 1, clock: "16:40", item: 9 };
  const label = jumpLabel(6, jump, 9, false);
  return label[1]!.tone;
}

// pdd_spot: A fold of two moves back says +2 earlier.
//@ ensures \result === "+2 earlier"
export function spotFoldLabel(): string {
  const box: FlowBox = { milestone: 2, status: "now", item: 2, tries: "", redone: 0, repairs: 0, stop: "", stage: "", stageStatus: "now", folded: 2, foldItem: 3 };
  const label = foldLabel(box, 0 - 1);
  return label[1]!.text;
}

// pdd_spot: A chart of no boxes has no box rows.
//@ ensures \result === 0
export function spotEmptyChart(): number {
  const boxes: FlowBox[] = [];
  const jumps: FlowJump[] = [];
  const chart = flowChart(boxes, jumps, 40, 0 - 1);
  return chart.boxRows.length;
}
