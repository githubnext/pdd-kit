/**
 * The metro map of /pdd-graph (§5.5 of the design), drawn from plain values in LemmaScript's faithful subset and proven
 * in place. metro.ts reads a plan's groups into these values and turns the drawing back into spans.
 *
 * The map is drawn in three steps. metroLayout places everything from the widths of both styles' texts and never reads
 * the style, so Unicode and ASCII share one layout. metroDraw turns the layout into commands that write text at a line
 * and a column. metroCompose carries the commands out on a canvas of lines, each line's characters with a string of one
 * tone code a character beside it.
 *
 * Tone codes: " " none, "d" done, "n" now, "t" to do, "s" stopped, "m" muted, "g" strong and "S" selected.
 */

import { milestoneShortName, statusMarkOf } from "./marks.ts";
import { clearOfLeg, column, cutKeep, fitsWidth, labelRoom, narrowMap, perRowChoice, rowLength, runsLeft, sharedEnd, shownWidth, stationsPerRow, stubRoom, tagShowsCount, trackLabelGap, trackLabelStart, trackLabelWidth, turnAt, turnColumn } from "./metro-rules.ts";

/**
 * A milestone of the plan, drawn as a station: its status, whether it is selected, its tries in the checklist's words
 * ("" for none), the most tries its loop takes (0 for no loop), and how often it was redone and repaired (0 for none).
 */
export interface MapStation {
  milestone: number;
  status: "done" | "now" | "to-do" | "stopped";
  selected: boolean;
  tries: string;
  cap: number;
  redone: number;
  repairs: number;
}

/**
 * A move back, drawn above the station it left: `from` and `to` are stations' places in the list. A fold is the
 * "+N earlier" of the station's oldest moves back, which folds `folded` of them and has no target. `clock` is when it
 * moved.
 */
export interface MapMove {
  from: number;
  to: number;
  fold: boolean;
  clock: string;
  folded: number;
  selected: boolean;
}

/** A stage's tag, drawn above its first station: the stage's name and status, and how many of its steps are done. */
export interface MapTag {
  station: number;
  name: string;
  status: "done" | "now" | "to-do" | "stopped";
  done: number;
  total: number;
}

/** Each text of the map in one style, as cut to its room, with the tone codes of each character of a tag. */
export interface MapTexts {
  labels: string[];
  noteStation: number[];
  notes: string[];
  noteTones: string[];
  tags: string[];
  tagTones: string[];
  tagWhole: boolean[];
  moves: string[];
}

/**
 * Where everything of the map is, in either style: how many stations each row holds, each station's row, slot and
 * column, each row's first station, length, stage-tag line (-1 for none) and station line, each move's line and the
 * column its text starts at, whether it is a stub, whether each tag shows its count, each line that runs down to a
 * station (its column, its first line and the line of its station), the turn's column and the map's height in lines.
 */
export interface MetroLayout {
  narrow: boolean;
  perRow: number;
  turn: number;
  height: number;
  stationRow: number[];
  stationSlot: number[];
  stationX: number[];
  rowStart: number[];
  rowSize: number[];
  rowTagLine: number[];
  rowLine: number[];
  moveLine: number[];
  moveStart: number[];
  moveCrosses: boolean[];
  tagCount: boolean[];
  legX: number[];
  legFrom: number[];
  legTo: number[];
}

/** One step of drawing: write `text` (one tone code a character in `tones`) at column `x` of line `y`, run a line down column `x` from line `y` to line `to`, or mark where a text a line down may end at starts. */
export interface MapCommand {
  kind: "put" | "down" | "start";
  x: number;
  y: number;
  text: string;
  tones: string;
  to: number;
}

/** The drawn map: its lines, each line's tone codes, and whether one part was drawn over another or a line ran into text. */
export interface MetroDrawing {
  lines: string[];
  tones: string[];
  overlap: boolean;
}

/**
 * The columns from one station to the next, and left of a row's first station: metro-rules.ts's gap and margin. lsc
 * carries no constant of another file into this file's Lean, so they are written here again, and a test checks they
 * are the same.
 */
export const mapGap = 12;
export const mapMargin = 2;

/** A place past every list's ends, for a lookup that finds nothing. */
export const noStation = -1;

/** Another place past every list's ends, so two lookups that find nothing never compare equal. */
export const otherStation = -2;

/** The larger of two numbers. */
//@ pure
export function larger(a: number, b: number): number {
  //@ ensures \result === (a > b ? a : b)
  return a > b ? a : b;
}

/** The smaller of two numbers. */
//@ pure
export function smaller(a: number, b: number): number {
  //@ ensures \result === (a < b ? a : b)
  return a < b ? a : b;
}

/** Element `i` of a list, looked for from element `k` on, or `fallback` past its ends. */
//@ pure
export function numberFrom(xs: number[], i: number, k: number, fallback: number): number {
  //@ type k nat
  //@ decreases xs.length - k
  if (k >= xs.length) return fallback;
  if (k === i) return xs[k]!;
  return numberFrom(xs, i, k + 1, fallback);
}

/**
 * Element `i` of a list, or `fallback` past its ends. It finds the element by counting, so a number read from data is
 * only ever compared, never used as a key.
 */
//@ pure
export function numberAt(xs: number[], i: number, fallback: number): number {
  return numberFrom(xs, i, 0, fallback);
}

/** Element `i` of a list of strings, looked for from element `k` on, or "" past its ends. */
//@ pure
export function textFrom(xs: string[], i: number, k: number): string {
  //@ type k nat
  //@ decreases xs.length - k
  if (k >= xs.length) return "";
  if (k === i) return xs[k]!;
  return textFrom(xs, i, k + 1);
}

/** Element `i` of a list of strings, or "" past its ends, found by counting. */
//@ pure
export function textAt(xs: string[], i: number): string {
  return textFrom(xs, i, 0);
}

/** Element `i` of a list of flags, looked for from element `k` on, or false past its ends. */
//@ pure
export function flagFrom(xs: boolean[], i: number, k: number): boolean {
  //@ type k nat
  //@ decreases xs.length - k
  if (k >= xs.length) return false;
  if (k === i) return xs[k]!;
  return flagFrom(xs, i, k + 1);
}

/** Element `i` of a list of flags, or false past its ends, found by counting. */
//@ pure
export function flagAt(xs: boolean[], i: number): boolean {
  return flagFrom(xs, i, 0);
}

/** numberAt by a loop, which metro-map.ts runs: it never recurses, so no list is too long for the stack. */
export function numberOf(xs: number[], i: number, fallback: number): number {
  //@ type k nat
  //@ ensures \result === numberAt(xs, i, fallback)
  let found = fallback;
  let hit = false;
  let k = 0;
  while (k < xs.length && !hit) {
    //@ invariant k <= xs.length
    //@ invariant hit ==> found === numberAt(xs, i, fallback)
    //@ invariant !hit ==> (found === fallback && numberFrom(xs, i, k, fallback) === numberAt(xs, i, fallback))
    //@ decreases xs.length - k
    if (k === i) {
      found = xs[k]!;
      hit = true;
    }
    k = k + 1;
  }
  return found;
}

/** textAt by a loop, which metro-map.ts runs. */
export function textOf(xs: string[], i: number): string {
  //@ type k nat
  //@ ensures \result === textAt(xs, i)
  let found = "";
  let hit = false;
  let k = 0;
  while (k < xs.length && !hit) {
    //@ invariant k <= xs.length
    //@ invariant hit ==> found === textAt(xs, i)
    //@ invariant !hit ==> (found === "" && textFrom(xs, i, k) === textAt(xs, i))
    //@ decreases xs.length - k
    if (k === i) {
      found = xs[k]!;
      hit = true;
    }
    k = k + 1;
  }
  return found;
}

/** flagAt by a loop, which metro-map.ts runs. */
export function flagOf(xs: boolean[], i: number): boolean {
  //@ type k nat
  //@ ensures \result === flagAt(xs, i)
  let found = false;
  let hit = false;
  let k = 0;
  while (k < xs.length && !hit) {
    //@ invariant k <= xs.length
    //@ invariant hit ==> found === flagAt(xs, i)
    //@ invariant !hit ==> (!found && flagFrom(xs, i, k) === flagAt(xs, i))
    //@ decreases xs.length - k
    if (k === i) {
      found = xs[k]!;
      hit = true;
    }
    k = k + 1;
  }
  return found;
}

/** Station `i`'s milestone, or -1 past the list's ends, found by counting. */
export function milestoneAt(stations: MapStation[], i: number): number {
  //@ type k nat
  //@ ensures \result === (i >= 0 && i < stations.length ? stations[i].milestone : noStation)
  let found = noStation;
  let k = 0;
  while (k < stations.length) {
    //@ invariant k <= stations.length
    //@ invariant found === (i >= 0 && i < k ? stations[i].milestone : noStation)
    //@ decreases stations.length - k
    if (k === i) found = stations[k]!.milestone;
    k = k + 1;
  }
  return found;
}

/** Whether station `i`'s line has reached it, done, now or stopped, found by counting. */
export function reached(stations: MapStation[], i: number): boolean {
  //@ type k nat
  // The line has reached a station that is done, now or stopped, and no station that is to do
  //@ ensures \result === (i >= 0 && i < stations.length && stations[i].status !== "to-do")
  let found = false;
  let k = 0;
  while (k < stations.length) {
    //@ invariant k <= stations.length
    //@ invariant found === (i >= 0 && i < k && stations[i].status !== "to-do")
    //@ decreases stations.length - k
    if (k === i) found = stations[k]!.status !== "to-do";
    k = k + 1;
  }
  return found;
}

/** `text` written `count` times. */
//@ pure
export function repeated(text: string, count: number): string {
  //@ decreases count.toNat
  if (count <= 0) return "";
  return text + repeated(text, count - 1);
}

/** repeated by a loop, which metro-map.ts runs. */
export function repeatOf(text: string, count: number): string {
  //@ ensures \result === repeated(text, count)
  let out = "";
  let n = 0;
  while (n < count) {
    //@ invariant n >= 0 && (n <= count || n === 0) && out === repeated(text, n)
    //@ decreases (count - n).toNat
    out = out + text;
    n = n + 1;
  }
  return out;
}

/** A symbol of the map, in Unicode or in ASCII. Only the symbols differ between the two styles. */
//@ pure
export function glyph(name: string, ascii: boolean): string {
  // Each symbol of the map, in Unicode and in ASCII
  //@ ensures name === "solid" ==> \result === (ascii ? "=" : "━")
  //@ ensures name === "dotted" ==> \result === (ascii ? "-" : "┄")
  //@ ensures name === "up" ==> \result === (ascii ? "|" : "┃")
  //@ ensures name === "upDotted" ==> \result === (ascii ? ":" : "┊")
  //@ ensures name === "back" ==> \result === (ascii ? "<" : "◀")
  //@ ensures name === "forth" ==> \result === (ascii ? ">" : "▶")
  //@ ensures name === "down" ==> \result === (ascii ? "v" : "▼")
  //@ ensures name === "ellipsis" ==> \result === (ascii ? "." : "…")
  //@ ensures name === "trackLeft" ==> \result === (ascii ? "+" : "┏")
  //@ ensures name === "trackRight" ==> \result === (ascii ? "+" : "┓")
  //@ ensures name === "cross" ==> \result === (ascii ? "+" : "╋")
  //@ ensures name === "joinLeft" ==> \result === (ascii ? "+" : "┣")
  //@ ensures name === "joinRight" ==> \result === (ascii ? "+" : "┫")
  //@ ensures name === "turnRightTop" ==> \result === (ascii ? "+" : "┓")
  //@ ensures name === "turnRightBottom" ==> \result === (ascii ? "+" : "┛")
  //@ ensures name === "turnRightDottedTop" ==> \result === (ascii ? "+" : "╮")
  //@ ensures name === "turnRightDottedBottom" ==> \result === (ascii ? "+" : "╯")
  //@ ensures name === "turnLeftTop" ==> \result === (ascii ? "+" : "┏")
  //@ ensures name === "turnLeftBottom" ==> \result === (ascii ? "+" : "┗")
  //@ ensures name === "turnLeftDottedTop" ==> \result === (ascii ? "+" : "╭")
  //@ ensures name === "turnLeftDottedBottom" ==> \result === (ascii ? "+" : "╰")
  //@ ensures name === "jump" ==> \result === (ascii ? "<- " : "↩ ")
  //@ ensures name === "dot" ==> \result === (ascii ? " - " : " · ")
  //@ ensures name === "times" ==> \result === (ascii ? "x" : "×")
  //@ ensures name === "loop" ==> \result === (ascii ? "" : "⟲ ")
  //@ ensures name === "repair" ==> \result === (ascii ? "" : "⇄ ")
  if (name === "solid") return ascii ? "=" : "━";
  if (name === "dotted") return ascii ? "-" : "┄";
  if (name === "up") return ascii ? "|" : "┃";
  if (name === "upDotted") return ascii ? ":" : "┊";
  if (name === "back") return ascii ? "<" : "◀";
  if (name === "forth") return ascii ? ">" : "▶";
  if (name === "down") return ascii ? "v" : "▼";
  if (name === "ellipsis") return ascii ? "." : "…";
  if (name === "trackLeft") return ascii ? "+" : "┏";
  if (name === "trackRight") return ascii ? "+" : "┓";
  if (name === "cross") return ascii ? "+" : "╋";
  if (name === "joinLeft") return ascii ? "+" : "┣";
  if (name === "joinRight") return ascii ? "+" : "┫";
  if (name === "turnRightTop") return ascii ? "+" : "┓";
  if (name === "turnRightBottom") return ascii ? "+" : "┛";
  if (name === "turnRightDottedTop") return ascii ? "+" : "╮";
  if (name === "turnRightDottedBottom") return ascii ? "+" : "╯";
  if (name === "turnLeftTop") return ascii ? "+" : "┏";
  if (name === "turnLeftBottom") return ascii ? "+" : "┗";
  if (name === "turnLeftDottedTop") return ascii ? "+" : "╭";
  if (name === "turnLeftDottedBottom") return ascii ? "+" : "╰";
  if (name === "jump") return ascii ? "<- " : "↩ ";
  if (name === "dot") return ascii ? " - " : " · ";
  if (name === "times") return ascii ? "x" : "×";
  if (name === "loop") return ascii ? "" : "⟲ ";
  if (name === "repair") return ascii ? "" : "⇄ ";
  return "";
}

/** A station's mark on the line, one column wide: ✓ ● ○ ✗, or x * o ! in ASCII. */
//@ pure
export function stationMark(status: "done" | "now" | "to-do" | "stopped", ascii: boolean): string {
  // Each status has its own mark on the line, one column wide in either style
  //@ ensures status === "done" ==> \result === (ascii ? "x" : "✓")
  //@ ensures status === "now" ==> \result === (ascii ? "*" : "●")
  //@ ensures status === "to-do" ==> \result === (ascii ? "o" : "○")
  //@ ensures status === "stopped" ==> \result === (ascii ? "!" : "✗")
  //@ ensures (status !== "done" && status !== "now" && status !== "to-do") ==> \result === (ascii ? "!" : "✗")
  if (status === "done") return ascii ? "x" : "✓";
  if (status === "now") return ascii ? "*" : "●";
  if (status === "to-do") return ascii ? "o" : "○";
  return ascii ? "!" : "✗";
}

/** A status's tone code. */
//@ pure
export function statusTone(status: "done" | "now" | "to-do" | "stopped"): string {
  // Each status has its own tone: done, now, to do and stopped
  //@ ensures status === "done" ==> \result === "d"
  //@ ensures status === "now" ==> \result === "n"
  //@ ensures status === "to-do" ==> \result === "t"
  //@ ensures status === "stopped" ==> \result === "s"
  //@ ensures (status !== "done" && status !== "now" && status !== "to-do") ==> \result === "s"
  if (status === "done") return "d";
  if (status === "now") return "n";
  if (status === "to-do") return "t";
  return "s";
}

/** A station label's tone code, as the checklist's: plain when done or stopped, strong when now and muted when to do. */
//@ pure
export function labelTone(status: "done" | "now" | "to-do" | "stopped"): string {
  // A label is plain when done or stopped, strong when now and muted when to do, as in the checklist
  //@ ensures status === "now" ==> \result === "g"
  //@ ensures status === "to-do" ==> \result === "m"
  //@ ensures (status !== "now" && status !== "to-do") ==> \result === " "
  if (status === "now") return "g";
  if (status === "to-do") return "m";
  return " ";
}

/** `text` cut to `room` columns by metro-rules.ts's cutKeep, ending in an ellipsis when cut. */
export function cut(text: string, room: number, ascii: boolean): string {
  // A text that fits its room is kept whole; a longer one keeps what fits before an ellipsis, and none at no room
  //@ ensures text.length <= room ==> \result === text
  //@ ensures (text.length > room && room >= 1) ==> \result === text.slice(0, room > 1 ? room - 1 : 0) + glyph("ellipsis", ascii)
  //@ ensures (text.length > room && room < 1) ==> \result === ""
  const length = text.length;
  const keep = cutKeep(length, room);
  if (keep === length) return text;
  if (room < 1 || keep < 0) return "";
  return text.slice(0, keep) + glyph("ellipsis", ascii);
}

/** A station's loop note: its tries in words, or how many tries its loop takes before it starts. */
//@ pure
export function triesWord(tries: string, ascii: boolean): string {
  return ascii ? tries : (tries.indexOf("try ") === 0 ? tries.slice(4) : tries);
}

/** The note of a loop that hasn't started: how many tries it takes at most. */
//@ pure
export function capNote(cap: number, ascii: boolean): string {
  return `${glyph("loop", ascii)}up to ${cap}`;
}

/** The note of a station redone `redone` times. */
//@ pure
export function redoneNote(redone: number, ascii: boolean): string {
  return `redone ${glyph("times", ascii)}${redone}`;
}

/** The note of a station repaired `repairs` times. */
//@ pure
export function repairsNote(repairs: number, ascii: boolean): string {
  return `${glyph("repair", ascii)}${repairs} repair${repairs === 1 ? "" : "s"}`;
}

/** Whether a station has a loop note: tries, or a loop that hasn't started. */
//@ pure
export function hasLoopNote(station: MapStation): boolean {
  return station.tries !== "" || (station.cap > 0 && station.status === "to-do");
}

/** Whether "may stop" stands under a station: security testing, before it's done. */
//@ pure
export function mayStop(station: MapStation): boolean {
  return station.milestone === 6 && (station.status === "to-do" || station.status === "now");
}

/** How many notes stand under a station. */
//@ pure
export function notesUnder(station: MapStation): number {
  return (hasLoopNote(station) ? 1 : 0) + (station.redone > 0 ? 1 : 0) + (station.repairs > 0 ? 1 : 0) + (mayStop(station) ? 1 : 0);
}

/** The notes under a station: its loop, how often it was redone, its repairs, and "may stop" under security testing. */
export function noteTexts(station: MapStation, ascii: boolean): string[] {
  // Each note stands under its station in order: the loop's, the redone count's, the repairs', then "may stop"
  //@ ensures \result.length === notesUnder(station)
  //@ ensures station.tries !== "" ==> (\result.length > 0 && \result[0] === glyph("loop", ascii) + triesWord(station.tries, ascii))
  //@ ensures (station.tries === "" && station.cap > 0 && station.status === "to-do") ==> (\result.length > 0 && \result[0] === capNote(station.cap, ascii))
  //@ ensures mayStop(station) ==> (\result.length > 0 && \result[\result.length - 1] === "may stop")
  const notes: string[] = [];
  const word = ascii ? station.tries : (station.tries.indexOf("try ") === 0 ? station.tries.slice(4) : station.tries);
  if (station.tries !== "") notes.push(glyph("loop", ascii) + word);
  else if (station.cap > 0 && station.status === "to-do") notes.push(`${glyph("loop", ascii)}up to ${station.cap}`);
  if (station.redone > 0) notes.push(`redone ${glyph("times", ascii)}${station.redone}`);
  if (station.repairs > 0) notes.push(`${glyph("repair", ascii)}${station.repairs} repair${station.repairs === 1 ? "" : "s"}`);
  if (station.milestone === 6 && (station.status === "to-do" || station.status === "now")) notes.push("may stop");
  return notes;
}

/** The tone of each of a station's notes. */
export function noteTones(station: MapStation): string[] {
  // A running loop's tries are in the now tone, and every other note is muted
  //@ ensures \result.length === notesUnder(station)
  //@ ensures station.tries !== "" ==> (\result.length > 0 && \result[0] === (station.status === "now" ? "n" : "m"))
  //@ ensures forall(k: nat, k < \result.length && (k > 0 || station.tries === "") ==> \result[k] === "m")
  const tones: string[] = [];
  if (station.tries !== "") tones.push(station.status === "now" ? "n" : "m");
  else if (station.cap > 0 && station.status === "to-do") tones.push("m");
  if (station.redone > 0) tones.push("m");
  if (station.repairs > 0) tones.push("m");
  if (station.milestone === 6 && (station.status === "to-do" || station.status === "now")) tones.push("m");
  return tones;
}

/** The text of a move back above its station, uncut: "+N earlier" for a fold, else where it went and when. */
export function moveText(move: MapMove, stations: MapStation[], ascii: boolean): string {
  if (move.fold) return `+${move.folded} earlier`;
  const target = milestoneShortName(milestoneAt(stations, move.to));
  return glyph("jump", ascii) + "to " + target + glyph("dot", ascii) + move.clock;
}

/** Every text of the map in one style, cut to the room `width` gives it. */
export function mapTexts(stations: MapStation[], moves: MapMove[], tags: MapTag[], width: number, ascii: boolean): MapTexts {
  //@ type i nat
  //@ type n nat
  //@ type t nat
  //@ type k nat
  const room = labelRoom(width);
  const longRoom = stubRoom(width);
  const labels: string[] = [];
  const noteStation: number[] = [];
  const notes: string[] = [];
  const toneList: string[] = [];
  let i = 0;
  while (i < stations.length) {
    //@ decreases stations.length - i
    const station = stations[i]!;
    labels.push(cut(milestoneShortName(station.milestone), room, ascii));
    const texts = noteTexts(station, ascii);
    const noteCodes = noteTones(station);
    let n = 0;
    while (n < texts.length) {
      //@ decreases texts.length - n
      noteStation.push(i);
      notes.push(cut(texts[n]!, room, ascii));
      toneList.push(textOf(noteCodes, n));
      n = n + 1;
    }
    i = i + 1;
  }
  const tagTexts: string[] = [];
  const tagToneList: string[] = [];
  const tagWhole: boolean[] = [];
  let t = 0;
  while (t < tags.length) {
    //@ decreases tags.length - t
    const tag = tags[t]!;
    const mark = statusMarkOf(tag.status, ascii);
    const shown = cut(mark + " " + tag.name, room, ascii);
    const tagCodes = repeatOf(statusTone(tag.status), mark.length) + " " + repeatOf("g", tag.name.length);
    tagTexts.push(shown);
    tagToneList.push(tagCodes.slice(0, shown.length));
    tagWhole.push(shown.length > mark.length + 1);
    t = t + 1;
  }
  const moveTexts: string[] = [];
  let k = 0;
  while (k < moves.length) {
    //@ decreases moves.length - k
    moveTexts.push(cut(moveText(moves[k]!, stations, ascii), longRoom, ascii));
    k = k + 1;
  }
  return { labels: labels, noteStation: noteStation, notes: notes, noteTones: toneList, tags: tagTexts, tagTones: tagToneList, tagWhole: tagWhole, moves: moveTexts };
}

/** How many columns a station's label and notes take in one style, at least 1 for its mark. */
export function stationWidth(texts: MapTexts, station: number): number {
  //@ type n nat
  const label = textOf(texts.labels, station);
  let widest = larger(1, label.length);
  let n = 0;
  while (n < texts.notes.length) {
    //@ decreases texts.notes.length - n
    const note = textOf(texts.notes, n);
    if (numberOf(texts.noteStation, n, noStation) === station) widest = larger(widest, note.length);
    n = n + 1;
  }
  return widest;
}

/** How many notes a station has. */
export function noteCount(texts: MapTexts, station: number): number {
  //@ type n nat
  let count = 0;
  let n = 0;
  while (n < texts.noteStation.length) {
    //@ decreases texts.noteStation.length - n
    if (numberOf(texts.noteStation, n, noStation) === station) count = count + 1;
    n = n + 1;
  }
  return count;
}

/** Each station's row and its slot on the row, counted in the order the run reaches them. */
export interface SnakePlaces {
  rows: number[];
  slots: number[];
}

/** The row each station stands on with `perRow` stations a row, and its slot on the row, in the order the run reaches them. */
export function placeSnake(count: number, perRow: number): SnakePlaces {
  //@ requires count >= 0 && perRow >= 1
  //@ type slot nat
  // Reading the rows in snake order visits the stations in milestone order, none dropped or repeated
  //@ ensures \result.rows.length === count && \result.slots.length === count
  //@ ensures count > 0 ==> (\result.rows[0] === 0 && \result.slots[0] === 0)
  //@ ensures forall(i: nat, i + 1 < \result.rows.length && i + 1 < \result.slots.length ==> ((\result.rows[i + 1] === \result.rows[i] && \result.slots[i + 1] === \result.slots[i] + 1) || (\result.rows[i + 1] === \result.rows[i] + 1 && \result.slots[i + 1] === 0)))
  //@ ensures forall(i: nat, i < \result.slots.length ==> (\result.slots[i] >= 0 && \result.slots[i] < perRow))
  //@ ensures forall(i: nat, i < \result.rows.length ==> \result.rows[i] >= 0)
  //@ ensures forall(i: nat, i + 1 < \result.rows.length && i + 1 < \result.slots.length ==> (\result.rows[i + 1] === \result.rows[i] + 1 ==> \result.slots[i] === perRow - 1))
  const rows: number[] = [];
  const slots: number[] = [];
  let start = 0;
  let row = 0;
  while (start < count) {
    //@ invariant start <= count && rows.length === start && slots.length === start && row >= 0
    //@ invariant start === 0 ==> row === 0
    //@ invariant start > 0 ==> (rows[0] === 0 && slots[0] === 0 && rows[start - 1] === row - 1)
    //@ invariant forall(i: nat, i + 1 < rows.length && i + 1 < slots.length ==> ((rows[i + 1] === rows[i] && slots[i + 1] === slots[i] + 1) || (rows[i + 1] === rows[i] + 1 && slots[i + 1] === 0)))
    //@ invariant forall(i: nat, i < slots.length ==> (slots[i] >= 0 && slots[i] < perRow))
    //@ invariant forall(i: nat, i < rows.length ==> rows[i] >= 0)
    //@ invariant (start > 0 && start < count) ==> slots[start - 1] === perRow - 1
    //@ invariant forall(i: nat, i + 1 < rows.length && i + 1 < slots.length ==> (rows[i + 1] === rows[i] + 1 ==> slots[i] === perRow - 1))
    //@ decreases (count - start).toNat
    const size = rowLength(start, count, perRow);
    let slot = 0;
    while (slot < size) {
      //@ invariant slot <= size && size <= perRow && start + size <= count && rows.length === start + slot && slots.length === start + slot
      //@ invariant start < count && row >= 0 && (start === 0 ==> row === 0) && size >= 1
      //@ invariant (start > 0 || slot > 0) ==> (0 < rows.length && 0 < slots.length && rows[0] === 0 && slots[0] === 0)
      //@ invariant slot > 0 ==> (0 < rows.length && 0 < slots.length && rows[rows.length - 1] === row && slots[slots.length - 1] === slot - 1)
      //@ invariant start > 0 ==> rows[start - 1] === row - 1
      //@ invariant forall(i: nat, i + 1 < rows.length && i + 1 < slots.length ==> ((rows[i + 1] === rows[i] && slots[i + 1] === slots[i] + 1) || (rows[i + 1] === rows[i] + 1 && slots[i + 1] === 0)))
      //@ invariant forall(i: nat, i < slots.length ==> (slots[i] >= 0 && slots[i] < perRow))
      //@ invariant forall(i: nat, i < rows.length ==> rows[i] >= 0)
      //@ invariant (start > 0 && start < count) ==> slots[start - 1] === perRow - 1
      //@ invariant forall(i: nat, i + 1 < rows.length && i + 1 < slots.length ==> (rows[i + 1] === rows[i] + 1 ==> slots[i] === perRow - 1))
      //@ invariant start + size < count ==> size === perRow
      //@ invariant start <= rows.length && start <= slots.length
      //@ decreases (size - slot).toNat
      rows.push(row);
      slots.push(slot);
      slot = slot + 1;
    }
    start = start + size;
    row = row + 1;
  }
  return { rows: rows, slots: slots };
}

/** Each station's column with `perRow` stations a row: 0 on a narrow map, else by metro-rules.ts's column. */
export function stationColumns(rows: number[], slots: number[], perRow: number, narrow: boolean): number[] {
  //@ requires rows.length === slots.length
  //@ requires forall(i: nat, i < rows.length ==> rows[i] >= 0)
  //@ type i nat
  // Each station's column follows the way its row runs, 12 columns from the next, and every column is 0 on a narrow map
  //@ ensures \result.length === rows.length
  //@ ensures forall(i: nat, i < \result.length && i < rows.length && i < slots.length ==> \result[i] === (narrow ? 0 : (rows[i] % 2 === 1 ? 2 + 12 * (perRow - 1 - slots[i]) : 2 + 12 * slots[i])))
  const xs: number[] = [];
  let i = 0;
  while (i < rows.length) {
    //@ invariant i <= rows.length && xs.length === i
    //@ invariant forall(m: nat, m < xs.length && m < rows.length && m < slots.length ==> xs[m] === (narrow ? 0 : (rows[m] % 2 === 1 ? 2 + 12 * (perRow - 1 - slots[m]) : 2 + 12 * slots[m])))
    //@ decreases rows.length - i
    const slot = i < slots.length ? slots[i]! : 0;
    const row = rows[i]!;
    xs.push(narrow ? 0 : column(slot, perRow, runsLeft(row)));
    i = i + 1;
  }
  return xs;
}

/** Whether a stage starts at one of the stations from `first` up to `next`, looking from tag `t` on: the spec of tagIn. */
//@ pure
export function tagFrom(tags: MapTag[], first: number, next: number, t: number): boolean {
  //@ type t nat
  //@ decreases tags.length - t
  if (t >= tags.length) return false;
  if (tags[t]!.station >= first && tags[t]!.station < next) return true;
  return tagFrom(tags, first, next, t + 1);
}

/** Whether a stage starts at one of the stations from `first` up to `next`, which gives its row a line for the tag. */
export function tagIn(tags: MapTag[], first: number, next: number): boolean {
  //@ type t nat
  // A row has a tag line exactly when one of its own stations starts a stage
  //@ ensures \result === tagFrom(tags, first, next, 0)
  let found = false;
  let t = 0;
  while (t < tags.length && !found) {
    //@ invariant t <= tags.length
    //@ invariant found ==> tagFrom(tags, first, next, 0)
    //@ invariant !found ==> tagFrom(tags, first, next, t) === tagFrom(tags, first, next, 0)
    //@ decreases tags.length - t
    if (tags[t]!.station >= first && tags[t]!.station < next) found = true;
    t = t + 1;
  }
  return found;
}

/** Whether a move back's two stations stand on different rows, as a fold, which has no target, does. */
export function crossesRows(move: MapMove, rows: number[]): boolean {
  // A fold, a move back to its own station and a move between rows are drawn as stubs, never as side tracks
  //@ ensures \result === (move.fold || move.from === move.to || numberAt(rows, move.from, noStation) !== numberAt(rows, move.to, otherStation))
  return move.fold || move.from === move.to || numberOf(rows, move.from, noStation) !== numberOf(rows, move.to, otherStation);
}

/**
 * Where each fold's and stub's text starts with `perRow` stations a row: at its station's column, or past each line
 * that runs down from a move above it on its row and that the text would cover, left to right, by clearOfLeg.
 * A side track keeps its station's column.
 */
export function moveStarts(moves: MapMove[], rows: number[], xs: number[], uni: MapTexts, asc: MapTexts, perRow: number, narrow: boolean): number[] {
  //@ type k nat
  //@ type slot nat
  //@ type l nat
  const starts: number[] = [];
  let legs: number[] = [];
  let legRow = noStation;
  let k = 0;
  while (k < moves.length) {
    //@ decreases moves.length - k
    const move = moves[k]!;
    const row = numberOf(rows, move.from, noStation);
    if (row !== legRow) {
      legs = [];
      legRow = row;
    }
    const x = numberOf(xs, move.from, 0);
    if (!crossesRows(move, rows)) {
      legs.push(x);
      legs.push(numberOf(xs, move.to, 0));
      starts.push(x);
    } else {
      const uniText = textOf(uni.moves, k);
      const ascText = textOf(asc.moves, k);
      const textWidth = larger(uniText.length, ascText.length);
      let start = x;
      let slot = 0;
      while (slot < perRow) {
        //@ decreases (perRow - slot).toNat
        const leg = narrow ? 0 : mapMargin + mapGap * slot;
        let seen = false;
        let l = 0;
        while (l < legs.length) {
          //@ decreases legs.length - l
          if (legs[l]! === leg) seen = true;
          l = l + 1;
        }
        if (leg !== x && seen) start = clearOfLeg(start, textWidth, leg);
        slot = slot + 1;
      }
      starts.push(start);
      if (!move.fold) legs.push(x);
    }
    k = k + 1;
  }
  return starts;
}

/** Where each text of the map ends with `perRow` stations a row, in both styles: each station's, each tag's and each fold's and stub's. */
export function textEnds(moves: MapMove[], tags: MapTag[], rows: number[], xs: number[], starts: number[], uni: MapTexts, asc: MapTexts, width: number): number[] {
  //@ type i nat
  //@ type t nat
  //@ type k nat
  const room = labelRoom(width);
  const ends: number[] = [];
  let i = 0;
  while (i < xs.length) {
    //@ decreases xs.length - i
    ends.push(sharedEnd(numberOf(xs, i, 0), stationWidth(uni, i), stationWidth(asc, i)));
    i = i + 1;
  }
  let t = 0;
  while (t < tags.length) {
    //@ decreases tags.length - t
    const tag = tags[t]!;
    const reserve = smaller(room, tag.name.length + 4);
    const tagX = numberOf(xs, tag.station, 0);
    const uniTag = textOf(uni.tags, t);
    const ascTag = textOf(asc.tags, t);
    const uniWidth = larger(uniTag.length, reserve);
    const ascWidth = larger(ascTag.length, reserve);
    ends.push(sharedEnd(tagX, uniWidth, ascWidth));
    t = t + 1;
  }
  let k = 0;
  while (k < moves.length) {
    //@ decreases moves.length - k
    const crosses = crossesRows(moves[k]!, rows);
    const moveX = numberOf(starts, k, 0);
    const uniMove = textOf(uni.moves, k);
    const ascMove = textOf(asc.moves, k);
    if (crosses) ends.push(sharedEnd(moveX, uniMove.length, ascMove.length));
    k = k + 1;
  }
  return ends;
}

/** Whether the map fits `width` columns with `perRow` stations a row. */
export function layoutFits(stations: MapStation[], moves: MapMove[], tags: MapTag[], uni: MapTexts, asc: MapTexts, width: number, perRow: number, narrow: boolean): boolean {
  //@ requires perRow >= 1
  const places = placeSnake(stations.length, perRow);
  const xs = stationColumns(places.rows, places.slots, perRow, narrow);
  const starts = moveStarts(moves, places.rows, xs, uni, asc, perRow, narrow);
  return fitsWidth(turnColumn(textEnds(moves, tags, places.rows, xs, starts, uni, asc, width)), width);
}

/** The first and last station of each row, as a list of first stations, from each station's row. */
export function rowStarts(rows: number[]): number[] {
  //@ type i nat
  const starts: number[] = [];
  let i = 0;
  while (i < rows.length) {
    //@ decreases rows.length - i
    if (i === 0 || rows[i]! !== numberOf(rows, i - 1, 0)) starts.push(i);
    i = i + 1;
  }
  return starts;
}

/** Whether each move back crosses rows. */
export function crossings(moves: MapMove[], rows: number[]): boolean[] {
  //@ type k nat
  const out: boolean[] = [];
  let k = 0;
  while (k < moves.length) {
    //@ decreases moves.length - k
    out.push(crossesRows(moves[k]!, rows));
    k = k + 1;
  }
  return out;
}

/** A tag's count, as "  2 of 5 done". */
export function tagCountText(tag: MapTag): string {
  return `  ${tag.done} of ${tag.total} done`;
}

/**
 * The column a tag on `row` at column `x` may run up to: the next tag right of it on its row, or the turn, looking
 * from tag `u` on with the nearest so far `best`: the spec of tagCounts' search.
 */
//@ pure
export function nextTagFrom(tags: MapTag[], rows: number[], xs: number[], row: number, x: number, u: number, best: number): number {
  //@ type u nat
  //@ decreases tags.length - u
  if (u >= tags.length) return best;
  if (numberAt(rows, tags[u]!.station, otherStation) === row && numberAt(xs, tags[u]!.station, 0) > x) return nextTagFrom(tags, rows, xs, row, x, u + 1, smaller(best, numberAt(xs, tags[u]!.station, 0)));
  return nextTagFrom(tags, rows, xs, row, x, u + 1, best);
}

/**
 * Whether each stage tag shows its count, by metro-rules.ts's tagShowsCount: only when neither style cut its mark and
 * name, and the count ends before the next tag on its row and before the turn.
 */
export function tagCounts(tags: MapTag[], rows: number[], xs: number[], uni: MapTexts, asc: MapTexts, turn: number): boolean[] {
  //@ type t nat
  //@ type u nat
  // A tag shows its count only when neither style cut it, and the count ends before the next tag on its row and the turn
  //@ ensures \result.length === tags.length
  //@ ensures forall(i: nat, i < \result.length && i < tags.length ==> \result[i] === (flagAt(uni.tagWhole, i) && flagAt(asc.tagWhole, i) && tagShowsCount(numberAt(xs, tags[i].station, 0), larger(textAt(uni.tags, i).length, textAt(asc.tags, i).length), tagCountText(tags[i]).length, nextTagFrom(tags, rows, xs, numberAt(rows, tags[i].station, noStation), numberAt(xs, tags[i].station, 0), 0, turn), turn)))
  const out: boolean[] = [];
  let t = 0;
  while (t < tags.length) {
    //@ invariant t <= tags.length && out.length === t
    //@ invariant forall(i: nat, i < out.length && i < tags.length ==> out[i] === (flagAt(uni.tagWhole, i) && flagAt(asc.tagWhole, i) && tagShowsCount(numberAt(xs, tags[i].station, 0), larger(textAt(uni.tags, i).length, textAt(asc.tags, i).length), tagCountText(tags[i]).length, nextTagFrom(tags, rows, xs, numberAt(rows, tags[i].station, noStation), numberAt(xs, tags[i].station, 0), 0, turn), turn)))
    //@ decreases tags.length - t
    const tag = tags[t]!;
    const x = numberOf(xs, tag.station, 0);
    const row = numberOf(rows, tag.station, noStation);
    let nextTag = turn;
    let u = 0;
    while (u < tags.length) {
      //@ invariant u <= tags.length
      //@ invariant nextTagFrom(tags, rows, xs, row, x, u, nextTag) === nextTagFrom(tags, rows, xs, row, x, 0, turn)
      //@ decreases tags.length - u
      const other = numberOf(xs, tags[u]!.station, 0);
      if (numberOf(rows, tags[u]!.station, otherStation) === row && other > x) nextTag = smaller(nextTag, other);
      u = u + 1;
    }
    const uniTag = textOf(uni.tags, t);
    const ascTag = textOf(asc.tags, t);
    const bare = larger(uniTag.length, ascTag.length);
    const count = `  ${tag.done} of ${tag.total} done`;
    const uniWhole = flagOf(uni.tagWhole, t);
    const ascWhole = flagOf(asc.tagWhole, t);
    out.push(uniWhole && ascWhole && tagShowsCount(x, bare, count.length, nextTag, turn));
    t = t + 1;
  }
  return out;
}

/**
 * The metro map's layout: each station's place and each move's, from both styles' texts, so it never reads the style.
 * metro-rules.ts decides each number: how many stations a row holds, each column, each room, the turn and the starts.
 */
export function metroLayout(stations: MapStation[], moves: MapMove[], tags: MapTag[], width: number): MetroLayout {
  // Note: the moves come in their stations' order, as progressGroups lists them; each row takes the next of them.
  //@ requires forall(k: nat, k + 1 < moves.length ==> moves[k].from <= moves[k + 1].from)
  //@ ensures \result.height >= 0
  // A map narrower than 5 columns puts one station on each row, at column 0
  //@ ensures \result.narrow <==> width < 5
  //@ ensures \result.narrow ==> \result.perRow === 1
  // Reading the rows in snake order visits the stations in milestone order, none dropped or repeated, and each station stands at its column on a row that runs its way
  //@ ensures \result.perRow >= 1 && \result.stationRow.length === stations.length && \result.stationSlot.length === stations.length && \result.stationX.length === stations.length
  //@ ensures stations.length > 0 ==> (\result.stationRow[0] === 0 && \result.stationSlot[0] === 0)
  //@ ensures forall(i: nat, i + 1 < \result.stationRow.length && i + 1 < \result.stationSlot.length ==> ((\result.stationRow[i + 1] === \result.stationRow[i] && \result.stationSlot[i + 1] === \result.stationSlot[i] + 1) || (\result.stationRow[i + 1] === \result.stationRow[i] + 1 && \result.stationSlot[i + 1] === 0)))
  //@ ensures forall(i: nat, i < \result.stationSlot.length ==> (\result.stationSlot[i] >= 0 && \result.stationSlot[i] < \result.perRow))
  //@ ensures forall(i: nat, i + 1 < \result.stationRow.length && i + 1 < \result.stationSlot.length ==> (\result.stationRow[i + 1] === \result.stationRow[i] + 1 ==> \result.stationSlot[i] === \result.perRow - 1))
  //@ ensures forall(i: nat, i < \result.stationX.length && i < \result.stationRow.length && i < \result.stationSlot.length ==> \result.stationX[i] === (\result.narrow ? 0 : (\result.stationRow[i] % 2 === 1 ? 2 + 12 * (\result.perRow - 1 - \result.stationSlot[i]) : 2 + 12 * \result.stationSlot[i])))
  //@ type j nat
  //@ type r nat
  //@ type moveAt nat
  //@ type leg nat
  const uni = mapTexts(stations, moves, tags, width, false);
  const asc = mapTexts(stations, moves, tags, width, true);
  const narrow = narrowMap(width);
  const fits: boolean[] = [];
  let j = 0;
  while (j < 7) {
    //@ decreases 7 - j
    const choice = perRowChoice(j);
    fits.push(choice >= 1 && layoutFits(stations, moves, tags, uni, asc, width, choice, narrow));
    j = j + 1;
  }
  const perRow = narrow ? 1 : larger(1, stationsPerRow(fits));
  const places = placeSnake(stations.length, perRow);
  const rows = places.rows;
  const slots = places.slots;
  const xs = stationColumns(rows, slots, perRow, narrow);
  const starts = moveStarts(moves, rows, xs, uni, asc, perRow, narrow);
  const ends = textEnds(moves, tags, rows, xs, starts, uni, asc, width);
  const turn = turnColumn(ends);
  const firsts = rowStarts(rows);
  const rowSize: number[] = [];
  const rowTagLine: number[] = [];
  const rowLine: number[] = [];
  const moveLine: number[] = [];
  const legX: number[] = [];
  const legFrom: number[] = [];
  const legTo: number[] = [];
  let y = 0;
  let r = 0;
  let moveAt = 0;
  while (r < firsts.length) {
    //@ invariant y >= 0
    //@ decreases firsts.length - r
    const first = numberOf(firsts, r, 0);
    const next = r + 1 < firsts.length ? numberOf(firsts, r + 1, 0) : stations.length;
    rowSize.push(next - first);
    if (r > 0) y = y + 1;
    const hasTag = tagIn(tags, first, next);
    rowTagLine.push(hasTag ? y : noStation);
    if (hasTag) y = y + 1;
    const legsFromHere = legX.length;
    while (moveAt < moves.length && moves[moveAt]!.from < next) {
      //@ invariant y >= 0
      //@ decreases moves.length - moveAt
      const move = moves[moveAt]!;
      const x = numberOf(xs, move.from, 0);
      moveLine.push(y);
      if (move.fold) {
        y = y + 1;
      } else if (crossesRows(move, rows)) {
        legX.push(x);
        legFrom.push(y + 2);
        y = y + 2;
      } else {
        const other = numberOf(xs, move.to, 0);
        legX.push(smaller(x, other));
        legFrom.push(y + 2);
        legX.push(larger(x, other));
        legFrom.push(y + 2);
        y = y + 2;
      }
      moveAt = moveAt + 1;
    }
    let leg = legsFromHere;
    while (leg < legX.length) {
      //@ decreases legX.length - leg
      legTo.push(y);
      leg = leg + 1;
    }
    rowLine.push(y);
    let most = 0;
    let s = first;
    while (s < next) {
      //@ invariant most >= 0
      //@ decreases (next - s).toNat
      const notesHere = noteCount(uni, s);
      most = larger(most, notesHere);
      s = s + 1;
    }
    y = y + 2 + most;
    r = r + 1;
  }
  return {
    narrow: narrow, perRow: perRow, turn: turn, height: y,
    stationRow: rows, stationSlot: slots, stationX: xs,
    rowStart: firsts, rowSize: rowSize, rowTagLine: rowTagLine, rowLine: rowLine,
    moveLine: moveLine, moveStart: starts, moveCrosses: crossings(moves, rows),
    tagCount: tagCounts(tags, rows, xs, uni, asc, turn), legX: legX, legFrom: legFrom, legTo: legTo,
  };
}

/** A command that writes `text`, each character in the tone `tone`, at column `x` of line `y`. */
export function putCommand(x: number, y: number, text: string, tone: string): MapCommand {
  return { kind: "put", x: x, y: y, text: text, tones: repeatOf(tone, text.length), to: 0 };
}

/** The commands that draw a row's stage tags, its moves back and the lines down from them, its stations' line and its turns. */
export function rowCommands(stations: MapStation[], moves: MapMove[], tags: MapTag[], layout: MetroLayout, texts: MapTexts, r: number, ascii: boolean): MapCommand[] {
  //@ requires r >= 0
  //@ type t nat
  //@ type k nat
  //@ type leg nat
  //@ type slot nat
  const out: MapCommand[] = [];
  const first = numberOf(layout.rowStart, r, 0);
  const size = numberOf(layout.rowSize, r, 0);
  const line = numberOf(layout.rowLine, r, 0);
  const tagLine = numberOf(layout.rowTagLine, r, noStation);
  const leftward = runsLeft(r);
  const solid = glyph("solid", ascii);
  if (tagLine >= 0) {
    let t = 0;
    while (t < tags.length) {
      //@ decreases tags.length - t
      const tag = tags[t]!;
      if (tag.station >= first && tag.station < first + size) {
        const count = flagOf(layout.tagCount, t) ? tagCountText(tag) : "";
        const text = textOf(texts.tags, t) + count;
        const tones = textOf(texts.tagTones, t) + repeatOf("m", count.length);
        out.push({ kind: "put", x: numberOf(layout.stationX, tag.station, 0), y: tagLine, text: text, tones: tones, to: 0 });
      }
      t = t + 1;
    }
  }
  let k = 0;
  while (k < moves.length) {
    //@ decreases moves.length - k
    const move = moves[k]!;
    if (move.from >= first && move.from < first + size) {
      const x = numberOf(layout.stationX, move.from, 0);
      const start = numberOf(layout.moveStart, k, x);
      const y = numberOf(layout.moveLine, k, 0);
      const moveWords = textOf(texts.moves, k);
      const toX = numberOf(layout.stationX, move.to, 0);
      const fromSlot = numberOf(layout.stationSlot, move.from, 0);
      const toSlot = numberOf(layout.stationSlot, move.to, 0);
      const span = fromSlot > toSlot ? fromSlot - toSlot : toSlot - fromSlot;
      if (flagOf(layout.moveCrosses, k) || span < 1) {
        out.push({ kind: "start", x: start, y: y, text: "", tones: "", to: 0 });
        if (start > x) out.push(putCommand(x, y, (move.fold ? solid : glyph("trackLeft", ascii)) + repeatOf(solid, start - x - 2), "d"));
        if (move.fold) out.push(putCommand(start, y, moveWords, move.selected ? "S" : "m"));
        else {
          out.push(putCommand(start, y, moveWords, move.selected ? "S" : "d"));
          out.push(putCommand(x, y + 1, glyph("up", ascii), "d"));
        }
      } else {
        const a = smaller(x, toX);
        const b = larger(x, toX);
        //@ assert span >= 1
        const left = a + mapGap * trackLabelGap(span);
        const label = ascii ? ` <-${move.clock} ` : ` ${glyph("jump", ascii)}${move.clock} `;
        const shown = trackLabelWidth(left, left + mapGap, label.length);
        //@ assert mapGap - 1 - shown >= 0
        const labelStart = trackLabelStart(left, mapGap - 1 - shown);
        out.push(putCommand(a, y, glyph("trackLeft", ascii) + repeatOf(solid, labelStart - a - 1), "d"));
        out.push(putCommand(labelStart, y, cut(label, shown, ascii), move.selected ? "S" : "d"));
        out.push(putCommand(labelStart + shown, y, repeatOf(solid, b - labelStart - shown) + glyph("trackRight", ascii), "d"));
        out.push(putCommand(toX, y + 1, glyph("down", ascii), "d"));
        out.push(putCommand(x, y + 1, glyph("up", ascii), "d"));
      }
    }
    k = k + 1;
  }
  let leg = 0;
  while (leg < layout.legX.length) {
    //@ decreases layout.legX.length - leg
    if (numberOf(layout.legTo, leg, noStation) === line) out.push({ kind: "down", x: numberOf(layout.legX, leg, 0), y: numberOf(layout.legFrom, leg, 0), text: "", tones: "", to: line });
    leg = leg + 1;
  }
  let slot = 0;
  while (slot + 1 < size) {
    //@ decreases (size - slot).toNat
    const station = first + slot;
    const markX = numberOf(layout.stationX, station, 0);
    const nextX = numberOf(layout.stationX, station + 1, 0);
    const reach = reached(stations, station + 1);
    const segment = repeatOf(reach ? solid : glyph("dotted", ascii), mapGap - 1);
    out.push(putCommand(smaller(markX, nextX) + 1, line, leftward ? glyph("back", ascii) + segment.slice(1) : segment, reach ? "d" : "m"));
    slot = slot + 1;
  }
  if (r > 0 && !layout.narrow) {
    const firstX = numberOf(layout.stationX, first, 0);
    const isSolid = reached(stations, first);
    const tone = isSolid ? "d" : "m";
    const along = isSolid ? solid : glyph("dotted", ascii);
    const down = isSolid ? glyph("up", ascii) : glyph("upDotted", ascii);
    const edge = turnAt(r - 1, layout.turn);
    if (edge === 0) out.push(putCommand(0, line, glyph(isSolid ? "turnLeftBottom" : "turnLeftDottedBottom", ascii) + glyph("forth", ascii), tone));
    else out.push(putCommand(firstX + 1, line, (leftward ? glyph("back", ascii) : along) + repeatOf(along, edge - firstX - 2) + glyph(isSolid ? "turnRightBottom" : "turnRightDottedBottom", ascii), tone));
    let between = numberOf(layout.rowLine, r - 1, 0) + 1;
    while (between < line) {
      //@ decreases (line - between).toNat
      out.push(putCommand(edge, between, down, tone));
      between = between + 1;
    }
  }
  if (r + 1 < layout.rowStart.length && !layout.narrow) {
    const lastX = numberOf(layout.stationX, first + size - 1, 0);
    const nextFirst = numberOf(layout.rowStart, r + 1, 0);
    const reachNext = reached(stations, nextFirst);
    const nextTone = reachNext ? "d" : "m";
    const nextAlong = reachNext ? solid : glyph("dotted", ascii);
    const nextEdge = turnAt(r, layout.turn);
    if (nextEdge === 0) out.push(putCommand(0, line, glyph(reachNext ? "turnLeftTop" : "turnLeftDottedTop", ascii) + repeatOf(nextAlong, lastX - 1), nextTone));
    else out.push(putCommand(lastX + 1, line, repeatOf(nextAlong, nextEdge - lastX - 1) + glyph(reachNext ? "turnRightTop" : "turnRightDottedTop", ascii), nextTone));
  }
  return out;
}

/** The line of station `i`'s row. */
//@ pure
export function stationLine(layout: MetroLayout, i: number): number {
  return numberAt(layout.rowLine, numberAt(layout.stationRow, i, 0), 0);
}

/** stationLine by loops, which metro-map.ts runs. */
export function lineOf(layout: MetroLayout, i: number): number {
  //@ ensures \result === stationLine(layout, i)
  return numberOf(layout.rowLine, numberOf(layout.stationRow, i, 0), 0);
}

/** A label's tone code: selected for the selected station, else the checklist's tone for its status. */
//@ pure
export function labelCode(station: MapStation): string {
  // The selected station's label is in the selected tone, and every other label in its status's
  //@ ensures station.selected ==> \result === "S"
  //@ ensures !station.selected ==> \result === labelTone(station.status)
  return station.selected ? "S" : labelTone(station.status);
}

/** The commands that draw each station's label, under its mark. */
export function labelCommands(stations: MapStation[], layout: MetroLayout, texts: MapTexts): MapCommand[] {
  //@ type i nat
  // The selected station's label is drawn in the selected tone, under its mark, and every other label in its status's tone
  //@ ensures \result.length === stations.length
  //@ ensures forall(i: nat, i < \result.length && i < stations.length ==> (\result[i].kind === "put" && \result[i].x === numberAt(layout.stationX, i, 0) && \result[i].y === stationLine(layout, i) + 1 && \result[i].text === textAt(texts.labels, i) && \result[i].tones === repeated(labelCode(stations[i]), textAt(texts.labels, i).length)))
  const out: MapCommand[] = [];
  let i = 0;
  while (i < stations.length) {
    //@ invariant i <= stations.length && out.length === i
    //@ invariant forall(m: nat, m < out.length && m < stations.length ==> (out[m].kind === "put" && out[m].x === numberAt(layout.stationX, m, 0) && out[m].y === stationLine(layout, m) + 1 && out[m].text === textAt(texts.labels, m) && out[m].tones === repeated(labelCode(stations[m]), textAt(texts.labels, m).length)))
    //@ decreases stations.length - i
    const label = textOf(texts.labels, i);
    out.push({ kind: "put", x: numberOf(layout.stationX, i, 0), y: lineOf(layout, i) + 1, text: label, tones: repeatOf(labelCode(stations[i]!), label.length), to: 0 });
    i = i + 1;
  }
  return out;
}

/** The commands that draw each station's notes, one a line under its label. */
export function noteCommands(stations: MapStation[], layout: MetroLayout, texts: MapTexts): MapCommand[] {
  //@ type i nat
  //@ type n nat
  const out: MapCommand[] = [];
  let i = 0;
  while (i < stations.length) {
    //@ decreases stations.length - i
    const x = numberOf(layout.stationX, i, 0);
    const line = lineOf(layout, i);
    let below = 0;
    let n = 0;
    while (n < texts.notes.length) {
      //@ decreases texts.notes.length - n
      if (numberOf(texts.noteStation, n, noStation) === i) {
        out.push(putCommand(x, line + 2 + below, textOf(texts.notes, n), textOf(texts.noteTones, n)));
        below = below + 1;
      }
      n = n + 1;
    }
    i = i + 1;
  }
  return out;
}

/** The commands that draw each station's mark, at its column on its row's line, in its status's tone. */
export function markCommands(stations: MapStation[], layout: MetroLayout, ascii: boolean): MapCommand[] {
  //@ type i nat
  // Each milestone's station is drawn once, in milestone order: its mark at its column on its row's line, in its status's tone
  //@ ensures \result.length === stations.length
  //@ ensures forall(i: nat, i < \result.length && i < stations.length ==> (\result[i].kind === "put" && \result[i].x === numberAt(layout.stationX, i, 0) && \result[i].y === stationLine(layout, i) && \result[i].text === stationMark(stations[i].status, ascii) && \result[i].tones === statusTone(stations[i].status)))
  const out: MapCommand[] = [];
  let i = 0;
  while (i < stations.length) {
    //@ invariant i <= stations.length && out.length === i
    //@ invariant forall(m: nat, m < out.length && m < stations.length ==> (out[m].kind === "put" && out[m].x === numberAt(layout.stationX, m, 0) && out[m].y === stationLine(layout, m) && out[m].text === stationMark(stations[m].status, ascii) && out[m].tones === statusTone(stations[m].status)))
    //@ decreases stations.length - i
    const station = stations[i]!;
    out.push({ kind: "put", x: numberOf(layout.stationX, i, 0), y: lineOf(layout, i), text: stationMark(station.status, ascii), tones: statusTone(station.status), to: 0 });
    i = i + 1;
  }
  return out;
}

/** Every command that draws the map in one style: each row's tags, moves, lines down, stations' line and turns, then the labels and notes, then the marks. */
export function metroDraw(stations: MapStation[], moves: MapMove[], tags: MapTag[], layout: MetroLayout, width: number, ascii: boolean): MapCommand[] {
  //@ type r nat
  const texts = mapTexts(stations, moves, tags, width, ascii);
  let out: MapCommand[] = [];
  let r = 0;
  while (r < layout.rowStart.length) {
    //@ decreases layout.rowStart.length - r
    out = [...out, ...rowCommands(stations, moves, tags, layout, texts, r, ascii)];
    r = r + 1;
  }
  return [...out, ...labelCommands(stations, layout, texts), ...noteCommands(stations, layout, texts), ...markCommands(stations, layout, ascii)];
}

/** `text` with spaces after it up to `count` characters. */
export function padded(text: string, count: number): string {
  let out = text;
  while (out.length < count) {
    //@ decreases (count - out.length).toNat
    out = out + " ";
  }
  return out;
}

/** A canvas of lines: each line's characters and its tone codes, whether one part was drawn over another, and where texts a line down may end at start. */
export interface MapCanvas {
  chars: string[];
  tones: string[];
  overlap: boolean;
  startX: number[];
  startY: number[];
}

/** `lines` with line `y` replaced by `line`. */
export function withLine(lines: string[], y: number, line: string): string[] {
  //@ type i nat
  //@ ensures \result.length === lines.length
  const out: string[] = [];
  let i = 0;
  while (i < lines.length) {
    //@ invariant i <= lines.length && out.length === i
    //@ decreases lines.length - i
    out.push(i === y ? line : lines[i]!);
    i = i + 1;
  }
  return out;
}

/**
 * The canvas with `text` written at column `x` of line `y`. A space never covers a character. A character over a
 * different one marks an overlap, which the layout rules out.
 */
export function canvasPut(canvas: MapCanvas, x: number, y: number, text: string, tones: string): MapCanvas {
  //@ type k nat
  //@ ensures \result.chars.length === canvas.chars.length && \result.tones.length === canvas.tones.length
  if (y < 0 || y >= canvas.chars.length || x < 0 || text.length === 0) return canvas;
  const chars = padded(textOf(canvas.chars, y), x + text.length);
  const codes = padded(textOf(canvas.tones, y), x + text.length);
  let mergedChars = "";
  let mergedTones = "";
  let overlap = canvas.overlap;
  let k = 0;
  while (k < text.length) {
    //@ decreases text.length - k
    const ch = text.slice(k, k + 1);
    const old = chars.slice(x + k, x + k + 1);
    if (ch !== " " && old !== " " && old !== ch) overlap = true;
    if (ch !== " " || old === " ") {
      mergedChars = mergedChars + ch;
      mergedTones = mergedTones + (k < tones.length ? tones.slice(k, k + 1) : " ");
    } else {
      mergedChars = mergedChars + old;
      mergedTones = mergedTones + codes.slice(x + k, x + k + 1);
    }
    k = k + 1;
  }
  const lineChars = chars.slice(0, x) + mergedChars + chars.slice(x + text.length);
  const lineTones = codes.slice(0, x) + mergedTones + codes.slice(x + text.length);
  return { chars: withLine(canvas.chars, y, lineChars), tones: withLine(canvas.tones, y, lineTones), overlap: overlap, startX: canvas.startX, startY: canvas.startY };
}

/** Whether a text a line down may end at starts at column `x` of line `y`. */
export function startsAt(canvas: MapCanvas, x: number, y: number): boolean {
  //@ type i nat
  let found = false;
  let i = 0;
  while (i < canvas.startX.length) {
    //@ decreases canvas.startX.length - i
    if (numberOf(canvas.startX, i, noStation) === x && numberOf(canvas.startY, i, noStation) === y) found = true;
    i = i + 1;
  }
  return found;
}

/**
 * The canvas with a line run down column `x` from line `y` to the line before `to`: it crosses a side track's or a
 * stub's line, joins a corner it meets and runs on past another line down. It stops at a text a line down may end
 * at, and any other text it meets marks an overlap.
 */
export function canvasDown(canvas: MapCanvas, x: number, y: number, to: number, ascii: boolean): MapCanvas {
  //@ ensures \result.chars.length === canvas.chars.length && \result.tones.length === canvas.tones.length
  let out = canvas;
  let below = y;
  while (below < to) {
    //@ invariant out.chars.length === canvas.chars.length && out.tones.length === canvas.tones.length
    //@ decreases (to - below).toNat
    const line = textOf(out.chars, below);
    const ch = x < line.length ? line.slice(x, x + 1) : " ";
    const up = glyph("up", ascii);
    if (ch === up || ch === glyph("down", ascii) || ch === glyph("cross", ascii) || ch === glyph("joinLeft", ascii) || ch === glyph("joinRight", ascii)) {
      below = below + 1;
    } else {
      const drawn = ch === " " ? up : ch === glyph("solid", ascii) ? glyph("cross", ascii) : ch === glyph("trackLeft", ascii) ? glyph("joinLeft", ascii) : ch === glyph("trackRight", ascii) ? glyph("joinRight", ascii) : "";
      if (drawn === "") {
        if (!startsAt(out, x, below)) out = { chars: out.chars, tones: out.tones, overlap: true, startX: out.startX, startY: out.startY };
        below = to;
      } else {
        const chars = padded(line, x + 1);
        const codes = padded(textOf(out.tones, below), x + 1);
        out = { chars: withLine(out.chars, below, chars.slice(0, x) + drawn + chars.slice(x + 1)), tones: withLine(out.tones, below, codes.slice(0, x) + "d" + codes.slice(x + 1)), overlap: out.overlap, startX: out.startX, startY: out.startY };
        below = below + 1;
      }
    }
  }
  return out;
}

/** How long a line is once the blank characters after its last drawn one are left off: a selected space is drawn. */
export function drawnLength(chars: string, tones: string, end: number): number {
  //@ ensures \result <= end && (end >= 0 ==> \result >= 0)
  let length = end;
  while (length > 0 && chars.slice(length - 1, length) === " " && tones.slice(length - 1, length) !== "S") {
    //@ invariant length <= end && (end >= 0 ==> length >= 0)
    //@ decreases length.toNat
    length = length - 1;
  }
  return length;
}

/** The map the commands draw on `height` lines, each line cut to `width` columns by metro-rules.ts's shownWidth. */
export function metroCompose(commands: MapCommand[], height: number, width: number, ascii: boolean): MetroDrawing {
  //@ requires height >= 0
  //@ type c nat
  //@ type y nat
  // No row is wider than the width, and the map has its layout's height
  //@ ensures \result.lines.length === height && \result.tones.length === height
  //@ ensures forall(y: nat, y < \result.lines.length ==> \result.lines[y].length <= (width > 0 ? width : 0))
  //@ ensures forall(y: nat, y < \result.tones.length ==> \result.tones[y].length <= (width > 0 ? width : 0))
  const empty: string[] = [];
  let made = 0;
  while (made < height) {
    //@ invariant made <= height && empty.length === made
    //@ decreases (height - made).toNat
    empty.push("");
    made = made + 1;
  }
  let canvas: MapCanvas = { chars: empty, tones: empty, overlap: false, startX: [], startY: [] };
  let c = 0;
  while (c < commands.length) {
    //@ invariant c <= commands.length && canvas.chars.length === height && canvas.tones.length === height
    //@ decreases commands.length - c
    const command = commands[c]!;
    if (command.kind === "put") canvas = canvasPut(canvas, command.x, command.y, command.text, command.tones);
    else if (command.kind === "start") canvas = { chars: canvas.chars, tones: canvas.tones, overlap: canvas.overlap, startX: [...canvas.startX, command.x], startY: [...canvas.startY, command.y] };
    else canvas = canvasDown(canvas, command.x, command.y, command.to, ascii);
    c = c + 1;
  }
  const lines: string[] = [];
  const tones: string[] = [];
  let y = 0;
  while (y < canvas.chars.length) {
    //@ invariant y <= canvas.chars.length && lines.length === y && tones.length === y
    //@ invariant forall(m: nat, m < lines.length ==> lines[m].length <= (width > 0 ? width : 0))
    //@ invariant forall(m: nat, m < tones.length ==> tones[m].length <= (width > 0 ? width : 0))
    //@ decreases canvas.chars.length - y
    const chars = textOf(canvas.chars, y);
    const codes = textOf(canvas.tones, y);
    const natural = drawnLength(chars, codes, chars.length);
    const shown = drawnLength(chars, codes, shownWidth(natural, width));
    lines.push(chars.slice(0, shown));
    tones.push(codes.slice(0, shown));
    y = y + 1;
  }
  return { lines: lines, tones: tones, overlap: canvas.overlap };
}

/**
 * The map drawn from `layout` in `ascii`'s symbols. The layout holds every line and column, so in either style the map
 * has the layout's height and each station's mark stands where the layout puts it (markCommands).
 */
export function metroDrawn(stations: MapStation[], moves: MapMove[], tags: MapTag[], layout: MetroLayout, width: number, ascii: boolean): MetroDrawing {
  //@ requires layout.height >= 0
  // ASCII changes only the symbols: in either style the map has its layout's rows, and no row is wider than the width
  //@ ensures \result.lines.length === layout.height && \result.tones.length === layout.height
  //@ ensures forall(y: nat, y < \result.lines.length ==> \result.lines[y].length <= (width > 0 ? width : 0))
  return metroCompose(metroDraw(stations, moves, tags, layout, width, ascii), layout.height, width, ascii);
}

/** The metro map: laid out once from both styles' texts, drawn in `ascii`'s symbols, each line at most `width` columns. */
export function metroMap(stations: MapStation[], moves: MapMove[], tags: MapTag[], width: number, ascii: boolean): MetroDrawing {
  // Note: the moves come in their stations' order, as progressGroups lists them.
  //@ requires forall(k: nat, k + 1 < moves.length ==> moves[k].from <= moves[k + 1].from)
  // No row is wider than the width, and a plan with no stations draws nothing
  //@ ensures \result.lines.length === \result.tones.length
  //@ ensures stations.length === 0 ==> \result.lines.length === 0
  //@ ensures forall(y: nat, y < \result.lines.length ==> \result.lines[y].length <= (width > 0 ? width : 0))
  if (stations.length === 0) return { lines: [], tones: [], overlap: false };
  const layout = metroLayout(stations, moves, tags, width);
  return metroDrawn(stations, moves, tags, layout, width, ascii);
}

// The proof tests of these rules live here: their contracts name the helpers above, which lsc carries only within this file.

// pdd_spot: With three stations a row, the fourth of five starts the second row.
//@ ensures \result === 1
export function spotFourthStationWraps(): number {
  const places = placeSnake(5, 3);
  return 3 < places.rows.length ? places.rows[3]! : 0;
}

// pdd_spot: With three stations a row, the fifth of five stands in the second slot of the second row.
//@ ensures \result === 1
export function spotFifthStationSlot(): number {
  const places = placeSnake(5, 3);
  return 4 < places.slots.length ? places.slots[4]! : 0;
}

// pdd_spot: The first station of a row that runs right to left stands at its right end, column 26 of three.
//@ ensures \result === 26
export function spotLeftwardRowStartsRight(): number {
  const xs = stationColumns([0, 0, 0, 1], [0, 1, 2, 0], 3, false);
  return 3 < xs.length ? xs[3]! : 0;
}

// pdd_spot: On a narrow map every station stands at column 0.
//@ ensures \result === 0
export function spotNarrowColumn(): number {
  const xs = stationColumns([0, 1], [0, 0], 1, true);
  return 1 < xs.length ? xs[1]! : 1;
}

// pdd_spot: The second station's mark stands at its column, 14.
//@ ensures \result === 14
export function spotSecondMarkColumn(): number {
  const layout: MetroLayout = {
    narrow: false, perRow: 2, turn: 20, height: 3,
    stationRow: [0, 0], stationSlot: [0, 1], stationX: [2, 14],
    rowStart: [0], rowSize: [2], rowTagLine: [-1], rowLine: [0],
    moveLine: [], moveStart: [], moveCrosses: [], tagCount: [], legX: [], legFrom: [], legTo: [],
  };
  const stations: MapStation[] = [
    { milestone: 0, status: "done", selected: false, tries: "", cap: 0, redone: 0, repairs: 0 },
    { milestone: 1, status: "now", selected: true, tries: "", cap: 0, redone: 0, repairs: 0 },
  ];
  const marks = markCommands(stations, layout, false);
  return 1 < marks.length ? marks[1]!.x : 0;
}

// pdd_spot: The second station, now, is marked ● in Unicode.
//@ ensures \result === "●"
export function spotSecondMark(): string {
  const layout: MetroLayout = {
    narrow: false, perRow: 2, turn: 20, height: 3,
    stationRow: [0, 0], stationSlot: [0, 1], stationX: [2, 14],
    rowStart: [0], rowSize: [2], rowTagLine: [-1], rowLine: [0],
    moveLine: [], moveStart: [], moveCrosses: [], tagCount: [], legX: [], legFrom: [], legTo: [],
  };
  const stations: MapStation[] = [
    { milestone: 0, status: "done", selected: false, tries: "", cap: 0, redone: 0, repairs: 0 },
    { milestone: 1, status: "now", selected: true, tries: "", cap: 0, redone: 0, repairs: 0 },
  ];
  const marks = markCommands(stations, layout, false);
  return 1 < marks.length ? marks[1]!.text : "";
}

// pdd_spot: The second station, now, is marked * in ASCII, at the same column.
//@ ensures \result === "*"
export function spotSecondMarkAscii(): string {
  const layout: MetroLayout = {
    narrow: false, perRow: 2, turn: 20, height: 3,
    stationRow: [0, 0], stationSlot: [0, 1], stationX: [2, 14],
    rowStart: [0], rowSize: [2], rowTagLine: [-1], rowLine: [0],
    moveLine: [], moveStart: [], moveCrosses: [], tagCount: [], legX: [], legFrom: [], legTo: [],
  };
  const stations: MapStation[] = [
    { milestone: 0, status: "done", selected: false, tries: "", cap: 0, redone: 0, repairs: 0 },
    { milestone: 1, status: "now", selected: true, tries: "", cap: 0, redone: 0, repairs: 0 },
  ];
  const marks = markCommands(stations, layout, true);
  return 1 < marks.length ? marks[1]!.text : "";
}

// pdd_spot: The selected station's label is drawn all in the selected tone.
//@ ensures \result === "SSSSSSSSS"
export function spotSelectedLabel(): string {
  const layout: MetroLayout = {
    narrow: false, perRow: 2, turn: 20, height: 3,
    stationRow: [0, 0], stationSlot: [0, 1], stationX: [2, 14],
    rowStart: [0], rowSize: [2], rowTagLine: [-1], rowLine: [0],
    moveLine: [], moveStart: [], moveCrosses: [], tagCount: [], legX: [], legFrom: [], legTo: [],
  };
  const stations: MapStation[] = [
    { milestone: 0, status: "done", selected: false, tries: "", cap: 0, redone: 0, repairs: 0 },
    { milestone: 1, status: "now", selected: true, tries: "", cap: 0, redone: 0, repairs: 0 },
  ];
  const texts: MapTexts = { labels: ["intent", "contracts"], noteStation: [], notes: [], noteTones: [], tags: [], tagTones: [], tagWhole: [], moves: [] };
  const labels = labelCommands(stations, layout, texts);
  return 1 < labels.length ? labels[1]!.tones : "";
}

// pdd_spot: A done station's label that isn't selected is drawn in no tone.
//@ ensures \result === "      "
export function spotPlainLabel(): string {
  const layout: MetroLayout = {
    narrow: false, perRow: 2, turn: 20, height: 3,
    stationRow: [0, 0], stationSlot: [0, 1], stationX: [2, 14],
    rowStart: [0], rowSize: [2], rowTagLine: [-1], rowLine: [0],
    moveLine: [], moveStart: [], moveCrosses: [], tagCount: [], legX: [], legFrom: [], legTo: [],
  };
  const stations: MapStation[] = [
    { milestone: 0, status: "done", selected: false, tries: "", cap: 0, redone: 0, repairs: 0 },
    { milestone: 1, status: "now", selected: true, tries: "", cap: 0, redone: 0, repairs: 0 },
  ];
  const texts: MapTexts = { labels: ["intent", "contracts"], noteStation: [], notes: [], noteTones: [], tags: [], tagTones: [], tagWhole: [], moves: [] };
  const labels = labelCommands(stations, layout, texts);
  return 0 < labels.length ? labels[0]!.tones : "";
}

// pdd_spot: A text six columns wide, drawn at 3 columns of width, shows at most 3.
//@ ensures \result <= 3
export function spotRowCut(): number {
  const drawing = metroCompose([{ kind: "put", x: 0, y: 0, text: "abcdef", tones: "      ", to: 0 }], 1, 3, false);
  return 0 < drawing.lines.length ? drawing.lines[0]!.length : 0;
}

// pdd_spot: The map has as many lines as its layout's height, even where nothing is drawn.
//@ ensures \result === 3
export function spotHeight(): number {
  const layout: MetroLayout = {
    narrow: false, perRow: 2, turn: 20, height: 3,
    stationRow: [0, 0], stationSlot: [0, 1], stationX: [2, 14],
    rowStart: [0], rowSize: [2], rowTagLine: [-1], rowLine: [0],
    moveLine: [], moveStart: [], moveCrosses: [], tagCount: [], legX: [], legFrom: [], legTo: [],
  };
  const stations: MapStation[] = [
    { milestone: 0, status: "done", selected: false, tries: "", cap: 0, redone: 0, repairs: 0 },
    { milestone: 1, status: "now", selected: true, tries: "", cap: 0, redone: 0, repairs: 0 },
  ];
  const drawing = metroDrawn(stations, [], [], layout, 40, false);
  return drawing.lines.length;
}

// pdd_spot: Done, now, to do and stopped are marked ✓ ● ○ ✗ in Unicode.
//@ ensures \result === "✓●○✗"
export function spotMarksUnicode(): string {
  const layout: MetroLayout = {
    narrow: false, perRow: 2, turn: 20, height: 3,
    stationRow: [0, 0], stationSlot: [0, 1], stationX: [2, 14],
    rowStart: [0], rowSize: [2], rowTagLine: [-1], rowLine: [0],
    moveLine: [], moveStart: [], moveCrosses: [], tagCount: [], legX: [], legFrom: [], legTo: [],
  };
  const stations: MapStation[] = [
    { milestone: 0, status: "done", selected: false, tries: "", cap: 0, redone: 0, repairs: 0 },
    { milestone: 1, status: "now", selected: false, tries: "", cap: 0, redone: 0, repairs: 0 },
    { milestone: 2, status: "to-do", selected: false, tries: "", cap: 0, redone: 0, repairs: 0 },
    { milestone: 3, status: "stopped", selected: false, tries: "", cap: 0, redone: 0, repairs: 0 },
  ];
  const marks = markCommands(stations, layout, false);
  return marks.length === 4 ? marks[0]!.text + marks[1]!.text + marks[2]!.text + marks[3]!.text : "";
}

// pdd_spot: Done, now, to do and stopped are marked x * o ! in ASCII.
//@ ensures \result === "x*o!"
export function spotMarksAscii(): string {
  const layout: MetroLayout = {
    narrow: false, perRow: 2, turn: 20, height: 3,
    stationRow: [0, 0], stationSlot: [0, 1], stationX: [2, 14],
    rowStart: [0], rowSize: [2], rowTagLine: [-1], rowLine: [0],
    moveLine: [], moveStart: [], moveCrosses: [], tagCount: [], legX: [], legFrom: [], legTo: [],
  };
  const stations: MapStation[] = [
    { milestone: 0, status: "done", selected: false, tries: "", cap: 0, redone: 0, repairs: 0 },
    { milestone: 1, status: "now", selected: false, tries: "", cap: 0, redone: 0, repairs: 0 },
    { milestone: 2, status: "to-do", selected: false, tries: "", cap: 0, redone: 0, repairs: 0 },
    { milestone: 3, status: "stopped", selected: false, tries: "", cap: 0, redone: 0, repairs: 0 },
  ];
  const marks = markCommands(stations, layout, true);
  return marks.length === 4 ? marks[0]!.text + marks[1]!.text + marks[2]!.text + marks[3]!.text : "";
}

// pdd_spot: Each mark is in its status's tone: done, now, to do and stopped.
//@ ensures \result === "dnts"
export function spotMarkTones(): string {
  const layout: MetroLayout = {
    narrow: false, perRow: 2, turn: 20, height: 3,
    stationRow: [0, 0], stationSlot: [0, 1], stationX: [2, 14],
    rowStart: [0], rowSize: [2], rowTagLine: [-1], rowLine: [0],
    moveLine: [], moveStart: [], moveCrosses: [], tagCount: [], legX: [], legFrom: [], legTo: [],
  };
  const stations: MapStation[] = [
    { milestone: 0, status: "done", selected: false, tries: "", cap: 0, redone: 0, repairs: 0 },
    { milestone: 1, status: "now", selected: false, tries: "", cap: 0, redone: 0, repairs: 0 },
    { milestone: 2, status: "to-do", selected: false, tries: "", cap: 0, redone: 0, repairs: 0 },
    { milestone: 3, status: "stopped", selected: false, tries: "", cap: 0, redone: 0, repairs: 0 },
  ];
  const marks = markCommands(stations, layout, false);
  return marks.length === 4 ? marks[0]!.tones + marks[1]!.tones + marks[2]!.tones + marks[3]!.tones : "";
}

// pdd_spot: Labels are plain when done or stopped, strong when now and muted when to do.
//@ ensures \result === " gm "
export function spotLabelTones(): string {
  const layout: MetroLayout = {
    narrow: false, perRow: 2, turn: 20, height: 3,
    stationRow: [0, 0], stationSlot: [0, 1], stationX: [2, 14],
    rowStart: [0], rowSize: [2], rowTagLine: [-1], rowLine: [0],
    moveLine: [], moveStart: [], moveCrosses: [], tagCount: [], legX: [], legFrom: [], legTo: [],
  };
  const stations: MapStation[] = [
    { milestone: 0, status: "done", selected: false, tries: "", cap: 0, redone: 0, repairs: 0 },
    { milestone: 1, status: "now", selected: false, tries: "", cap: 0, redone: 0, repairs: 0 },
    { milestone: 2, status: "to-do", selected: false, tries: "", cap: 0, redone: 0, repairs: 0 },
    { milestone: 3, status: "stopped", selected: false, tries: "", cap: 0, redone: 0, repairs: 0 },
  ];
  const texts: MapTexts = { labels: ["a", "b", "c", "d"], noteStation: [], notes: [], noteTones: [], tags: [], tagTones: [], tagWhole: [], moves: [] };
  const labels = labelCommands(stations, layout, texts);
  return labels.length === 4 ? labels[0]!.tones + labels[1]!.tones + labels[2]!.tones + labels[3]!.tones : "";
}

// pdd_spot: A plan with no stations draws no lines.
//@ ensures \result === 0
export function spotEmptyMap(): number {
  const drawing = metroMap([], [], [], 40, false);
  return drawing.lines.length;
}

// pdd_spot: A plan with one station lays it out alone, in the first slot of the first row.
//@ ensures \result === 1
export function spotOneStation(): number {
  const one: MapStation[] = [{ milestone: 0, status: "now", selected: true, tries: "", cap: 0, redone: 0, repairs: 0 }];
  const layout = metroLayout(one, [], [], 40);
  return layout.stationRow.length === 1 && layout.stationSlot.length === 1 && layout.stationRow[0]! === 0 && layout.stationSlot[0]! === 0 ? 1 : 0;
}

// pdd_spot: A plan with no stations still lays out at least one station a row.
//@ ensures \result === 1
export function spotEmptyLayout(): number {
  const layout = metroLayout([], [], [], 40);
  return layout.perRow >= 1 && layout.stationRow.length === 0 ? 1 : 0;
}
