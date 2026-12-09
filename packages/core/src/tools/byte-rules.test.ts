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

// pdd_spot: a window from the file's first byte to its length takes the whole file.
//@ ensures \result.from === 0 && \result.to === 10
export function spotWholeFile(): ByteWindow {
  return byteWindow(10n, 0n, 10n);
}
test("spotWholeFile", () => assert.deepEqual(spotWholeFile(), { from: 0n, to: 10n }));

// pdd_spot: a window from byte 0 to byte 0 takes no bytes, at the file's start.
//@ ensures \result.from === 0 && \result.to === 0
export function spotEmptyWindowAtFileStart(): ByteWindow {
  return byteWindow(10n, 0n, 0n);
}
test("spotEmptyWindowAtFileStart", () => assert.deepEqual(spotEmptyWindowAtFileStart(), { from: 0n, to: 0n }));

// pdd_spot: a window that starts at the file's end takes no bytes, there.
//@ ensures \result.from === 10 && \result.to === 10
export function spotWindowStartingAtFileEnd(): ByteWindow {
  return byteWindow(10n, 10n, 12n);
}
test("spotWindowStartingAtFileEnd", () => assert.deepEqual(spotWindowStartingAtFileEnd(), { from: 10n, to: 10n }));

// pdd_spot: a window that ends where it starts takes no bytes.
//@ ensures \result.from === 4 && \result.to === 4
export function spotWindowEndingWhereItStarts(): ByteWindow {
  return byteWindow(10n, 4n, 4n);
}
test("spotWindowEndingWhereItStarts", () => assert.deepEqual(spotWindowEndingWhereItStarts(), { from: 4n, to: 4n }));

// pdd_spot: an end of 0 after a later start takes no bytes, at the start.
//@ ensures \result.from === 5 && \result.to === 5
export function spotZeroEndBeforeStart(): ByteWindow {
  return byteWindow(10n, 5n, 0n);
}
test("spotZeroEndBeforeStart", () => assert.deepEqual(spotZeroEndBeforeStart(), { from: 5n, to: 5n }));

// pdd_spot: a negative start counts back from the file's end.
//@ ensures \result.from === 7 && \result.to === 10
export function spotNegativeStartCountsFromEnd(): ByteWindow {
  return byteWindow(10n, 0n - 3n, 10n);
}
test("spotNegativeStartCountsFromEnd", () => assert.deepEqual(spotNegativeStartCountsFromEnd(), { from: 7n, to: 10n }));

// pdd_spot: a start exactly the file's length back is the file's first byte.
//@ ensures \result.from === 0 && \result.to === 5
export function spotStartOneFileBackIsFileStart(): ByteWindow {
  return byteWindow(10n, 0n - 10n, 5n);
}
test("spotStartOneFileBackIsFileStart", () => assert.deepEqual(spotStartOneFileBackIsFileStart(), { from: 0n, to: 5n }));

// pdd_spot: a start further back than the file is the file's first byte.
//@ ensures \result.from === 0 && \result.to === 5
export function spotStartBeforeFileIsFileStart(): ByteWindow {
  return byteWindow(10n, 0n - 12n, 5n);
}
test("spotStartBeforeFileIsFileStart", () => assert.deepEqual(spotStartBeforeFileIsFileStart(), { from: 0n, to: 5n }));

// pdd_spot: a negative end counts back from the file's end.
//@ ensures \result.from === 2 && \result.to === 7
export function spotNegativeEndCountsFromEnd(): ByteWindow {
  return byteWindow(10n, 2n, 0n - 3n);
}
test("spotNegativeEndCountsFromEnd", () => assert.deepEqual(spotNegativeEndCountsFromEnd(), { from: 2n, to: 7n }));

// pdd_spot: a negative end that counts back to the start takes no bytes.
//@ ensures \result.from === 7 && \result.to === 7
export function spotNegativeEndAtStartIsEmpty(): ByteWindow {
  return byteWindow(10n, 7n, 0n - 3n);
}
test("spotNegativeEndAtStartIsEmpty", () => assert.deepEqual(spotNegativeEndAtStartIsEmpty(), { from: 7n, to: 7n }));

// pdd_spot: a negative end that counts back before the start takes no bytes, at the start.
//@ ensures \result.from === 8 && \result.to === 8
export function spotNegativeEndBeforeStartIsEmpty(): ByteWindow {
  return byteWindow(10n, 8n, 0n - 5n);
}
test("spotNegativeEndBeforeStartIsEmpty", () => assert.deepEqual(spotNegativeEndBeforeStartIsEmpty(), { from: 8n, to: 8n }));

// pdd_spot: in an empty file, every window is empty.
//@ ensures \result.from === 0 && \result.to === 0
export function spotEmptyFile(): ByteWindow {
  return byteWindow(0n, 0n, 5n);
}
test("spotEmptyFile", () => assert.deepEqual(spotEmptyFile(), { from: 0n, to: 0n }));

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

// pdd_refute: negative_start_clamped_to_zero
//@ skip
//@ ensures \result.from === 0
export function refuteNegativeStartClampedToZero(): ByteWindow {
  return byteWindow(10n, 0n - 3n, 10n);
}

// pdd_refute: window_inside_file_includes_end
//@ skip
//@ ensures \result.to === 8
export function refuteWindowInsideFileIncludesEnd(): ByteWindow {
  return byteWindow(10n, 2n, 7n);
}

// pdd_refute: window_past_file_keeps_start
//@ skip
//@ ensures \result.from === 12
export function refuteWindowPastFileKeepsStart(): ByteWindow {
  return byteWindow(10n, 12n, 20n);
}

// pdd_refute: whole_file_drops_last_byte
//@ skip
//@ ensures \result.to === 9
export function refuteWholeFileDropsLastByte(): ByteWindow {
  return byteWindow(10n, 0n, 10n);
}

// pdd_refute: empty_window_takes_first_byte
//@ skip
//@ ensures \result.to === 1
export function refuteEmptyWindowTakesFirstByte(): ByteWindow {
  return byteWindow(10n, 0n, 0n);
}

// pdd_refute: window_starting_at_file_end_runs_on
//@ skip
//@ ensures \result.to === 12
export function refuteWindowStartingAtFileEndRunsOn(): ByteWindow {
  return byteWindow(10n, 10n, 12n);
}

// pdd_refute: window_ending_where_it_starts_takes_one
//@ skip
//@ ensures \result.to === 5
export function refuteWindowEndingWhereItStartsTakesOne(): ByteWindow {
  return byteWindow(10n, 4n, 4n);
}

// pdd_refute: zero_end_read_as_file_end
//@ skip
//@ ensures \result.to === 10
export function refuteZeroEndReadAsFileEnd(): ByteWindow {
  return byteWindow(10n, 5n, 0n);
}

// pdd_refute: start_one_file_back_is_file_end
//@ skip
//@ ensures \result.from === 10
export function refuteStartOneFileBackIsFileEnd(): ByteWindow {
  return byteWindow(10n, 0n - 10n, 5n);
}

// pdd_refute: start_before_file_wraps
//@ skip
//@ ensures \result.from === 8
export function refuteStartBeforeFileWraps(): ByteWindow {
  return byteWindow(10n, 0n - 12n, 5n);
}

// pdd_refute: negative_end_clamped_to_zero
//@ skip
//@ ensures \result.to === 2
export function refuteNegativeEndClampedToZero(): ByteWindow {
  return byteWindow(10n, 2n, 0n - 3n);
}

// pdd_refute: negative_end_at_start_takes_one
//@ skip
//@ ensures \result.to === 8
export function refuteNegativeEndAtStartTakesOne(): ByteWindow {
  return byteWindow(10n, 7n, 0n - 3n);
}

// pdd_refute: negative_end_before_start_swapped
//@ skip
//@ ensures \result.from === 5
export function refuteNegativeEndBeforeStartSwapped(): ByteWindow {
  return byteWindow(10n, 8n, 0n - 5n);
}

// pdd_refute: empty_file_runs_to_end
//@ skip
//@ ensures \result.to === 5
export function refuteEmptyFileRunsToEnd(): ByteWindow {
  return byteWindow(0n, 0n, 5n);
}

// pdd_refute: blanking_drops_carriage_return
//@ skip
//@ ensures \result[0] === 32
export function refuteBlankingDropsCarriageReturn(): number[] {
  return blankedBytes([13, 10, 120], [{ start: 0, end: 3 }]);
}

// pdd_refute: no_ranges_blank_everything
//@ skip
//@ ensures \result[0] === 32
export function refuteNoRangesBlankEverything(): number[] {
  return blankedBytes([97, 98], []);
}

// pdd_refute: earlier_offset_last
//@ skip
//@ ensures \result === 1
export function refuteEarlierOffsetLast(): number {
  return compareBytes(4n, 9n);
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
