import { test } from "node:test";
import assert from "node:assert/strict";
import { blankedBytes, byteWindow, compareBytes, type ByteWindow } from "./byte-rules.ts";

// pdd_spot: a window inside the file takes exactly the bytes it names.
//@ ensures \result.from === 2 && \result.to === 7
export function spotWindowInsideFile(): ByteWindow {
  return byteWindow(10n, 2n, 7n);
}
test("spotWindowInsideFile", () => assert.deepEqual(spotWindowInsideFile(), { from: 2n, to: 7n }));

// pdd_spot: a window that runs past the file, as 200 bytes after a match near its end does, stops at the file's end.
//@ ensures \result.from === 3 && \result.to === 10
export function spotWindowStopsAtFileEnd(): ByteWindow {
  return byteWindow(10n, 3n, 203n);
}
test("spotWindowStopsAtFileEnd", () => assert.deepEqual(spotWindowStopsAtFileEnd(), { from: 3n, to: 10n }));

// pdd_spot: a window whose end comes before its start takes no bytes.
//@ ensures \result.from === 7 && \result.to === 7
export function spotReversedWindowIsEmpty(): ByteWindow {
  return byteWindow(10n, 7n, 3n);
}
test("spotReversedWindowIsEmpty", () => assert.deepEqual(spotReversedWindowIsEmpty(), { from: 7n, to: 7n }));

// pdd_spot: a window that starts past the file takes no bytes, at the file's end.
//@ ensures \result.from === 10 && \result.to === 10
export function spotWindowPastFileIsEmpty(): ByteWindow {
  return byteWindow(10n, 12n, 20n);
}
test("spotWindowPastFileIsEmpty", () => assert.deepEqual(spotWindowPastFileIsEmpty(), { from: 10n, to: 10n }));

// pdd_spot: blanking a range makes its bytes spaces, keeps its line feed, and leaves the bytes after it.
//@ ensures \result.length === 4 && \result[0] === 32 && \result[1] === 10 && \result[2] === 32 && \result[3] === 99
export function spotBlankingKeepsLineFeed(): number[] {
  return blankedBytes([97, 10, 98, 99], [{ start: 0, end: 3 }]);
}
test("spotBlankingKeepsLineFeed", () => assert.deepEqual(spotBlankingKeepsLineFeed(), [32, 10, 32, 99]));

// pdd_spot: blanking keeps a carriage return and a line feed.
//@ ensures \result.length === 3 && \result[0] === 13 && \result[1] === 10 && \result[2] === 32
export function spotBlankingKeepsCarriageReturn(): number[] {
  return blankedBytes([13, 10, 120], [{ start: 0, end: 3 }]);
}
test("spotBlankingKeepsCarriageReturn", () => assert.deepEqual(spotBlankingKeepsCarriageReturn(), [13, 10, 32]));

// pdd_spot: a range that runs past the bytes blanks only the bytes there are, and adds none.
//@ ensures \result.length === 2 && \result[0] === 97 && \result[1] === 32
export function spotBlankingStopsAtLastByte(): number[] {
  return blankedBytes([97, 98], [{ start: 1, end: 10 }]);
}
test("spotBlankingStopsAtLastByte", () => assert.deepEqual(spotBlankingStopsAtLastByte(), [97, 32]));

// pdd_spot: with no ranges, blanking changes no byte.
//@ ensures \result.length === 2 && \result[0] === 97 && \result[1] === 98
export function spotNoRangesChangeNothing(): number[] {
  return blankedBytes([97, 98], []);
}
test("spotNoRangesChangeNothing", () => assert.deepEqual(spotNoRangesChangeNothing(), [97, 98]));

// pdd_spot: an earlier offset sorts first.
//@ ensures \result === -1
export function spotEarlierOffsetFirst(): number {
  return compareBytes(4n, 9n);
}
test("spotEarlierOffsetFirst", () => assert.equal(spotEarlierOffsetFirst(), -1));

// pdd_spot: equal offsets compare equal.
//@ ensures \result === 0
export function spotEqualOffsetsTie(): number {
  return compareBytes(9n, 9n);
}
test("spotEqualOffsetsTie", () => assert.equal(spotEqualOffsetsTie(), 0));

// pdd_spot: a later offset sorts last.
//@ ensures \result === 1
export function spotLaterOffsetLast(): number {
  return compareBytes(9n, 4n);
}
test("spotLaterOffsetLast", () => assert.equal(spotLaterOffsetLast(), 1));

// pdd_refute: window_runs_past_file_end
//@ skip
//@ ensures \result.to === 203
export function refuteWindowRunsPastFileEnd(): ByteWindow {
  return byteWindow(10n, 3n, 203n);
}

// pdd_refute: reversed_window_is_swapped
//@ skip
//@ ensures \result.from === 3 && \result.to === 7
export function refuteReversedWindowIsSwapped(): ByteWindow {
  return byteWindow(10n, 7n, 3n);
}

// pdd_refute: blanking_drops_line_feed
//@ skip
//@ ensures \result[1] === 32
export function refuteBlankingDropsLineFeed(): number[] {
  return blankedBytes([97, 10, 98, 99], [{ start: 0, end: 3 }]);
}

// pdd_refute: blanking_includes_range_end
//@ skip
//@ ensures \result[3] === 32
export function refuteBlankingIncludesRangeEnd(): number[] {
  return blankedBytes([97, 10, 98, 99], [{ start: 0, end: 3 }]);
}

// pdd_refute: blanking_grows_to_range_end
//@ skip
//@ ensures \result.length === 10
export function refuteBlankingGrowsToRangeEnd(): number[] {
  return blankedBytes([97, 98], [{ start: 1, end: 10 }]);
}

// pdd_refute: equal_offsets_sort_first
//@ skip
//@ ensures \result === -1
export function refuteEqualOffsetsSortFirst(): number {
  return compareBytes(9n, 9n);
}

// pdd_refute: comparator_reversed
//@ skip
//@ ensures \result === -1
export function refuteComparatorReversed(): number {
  return compareBytes(9n, 4n);
}
