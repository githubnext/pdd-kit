import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
import { test } from "node:test";
import { fileURLToPath } from "node:url";
import { ts } from "ts-morph";
import { spotEmptyLayout, spotEmptyMap, spotFifthStationSlot, spotFourthStationWraps, spotHeight, spotLabelTones, spotLeftwardRowStartsRight, spotMarkTones, spotMarksAscii, spotMarksUnicode, spotNarrowColumn, spotOneStation, spotPlainLabel, spotRowCut, spotSecondMark, spotSecondMarkAscii, spotSecondMarkColumn, spotSelectedLabel } from "./metro-map.ts";

// The proof tests are in metro-map.ts, beside the helpers their contracts name; these run them and refute their wrong twins.
test("spotFourthStationWraps", () => assert.equal(spotFourthStationWraps(), 1));
test("spotFifthStationSlot", () => assert.equal(spotFifthStationSlot(), 1));
test("spotLeftwardRowStartsRight", () => assert.equal(spotLeftwardRowStartsRight(), 26));
test("spotNarrowColumn", () => assert.equal(spotNarrowColumn(), 0));
test("spotSecondMarkColumn", () => assert.equal(spotSecondMarkColumn(), 14));
test("spotSecondMark", () => assert.equal(spotSecondMark(), "●"));
test("spotSecondMarkAscii", () => assert.equal(spotSecondMarkAscii(), "*"));
test("spotSelectedLabel", () => assert.equal(spotSelectedLabel(), 1));
test("spotPlainLabel", () => assert.equal(spotPlainLabel(), "      "));
test("spotRowCut", () => assert.equal(spotRowCut(), 3));
test("spotHeight", () => assert.equal(spotHeight(), 3));

test("spotMarksUnicode", () => assert.equal(spotMarksUnicode(), "✓●○✗"));
test("spotMarksAscii", () => assert.equal(spotMarksAscii(), "x*o!"));
test("spotMarkTones", () => assert.equal(spotMarkTones(), "dnts"));
test("spotLabelTones", () => assert.equal(spotLabelTones(), " gm "));
test("spotEmptyMap", () => assert.equal(spotEmptyMap(), 0));
test("spotOneStation", () => assert.equal(spotOneStation(), 1));
test("spotEmptyLayout", () => assert.equal(spotEmptyLayout(), 1));
// pdd_refute: fourth_station_stays_on_the_first_row
//@ skip
//@ ensures \result === 0
export function refuteFourthStationWraps(): number {
  return spotFourthStationWraps();
}

// pdd_refute: fifth_station_starts_its_row
//@ skip
//@ ensures \result === 0
export function refuteFifthStationSlot(): number {
  return spotFifthStationSlot();
}

// pdd_refute: leftward_row_starts_at_the_left
//@ skip
//@ ensures \result === 2
export function refuteLeftwardRowStartsRight(): number {
  return spotLeftwardRowStartsRight();
}

// pdd_refute: narrow_map_keeps_the_columns
//@ skip
//@ ensures \result === 14
export function refuteNarrowColumn(): number {
  return spotNarrowColumn();
}

// pdd_refute: mark_at_the_first_station_column
//@ skip
//@ ensures \result === 2
export function refuteSecondMarkColumn(): number {
  return spotSecondMarkColumn();
}

// pdd_refute: now_marked_done
//@ skip
//@ ensures \result === "✓"
export function refuteSecondMark(): string {
  return spotSecondMark();
}

// pdd_refute: ascii_keeps_the_unicode_mark
//@ skip
//@ ensures \result === "●"
export function refuteSecondMarkAscii(): string {
  return spotSecondMarkAscii();
}

// pdd_refute: selected_label_not_drawn_selected
//@ skip
//@ ensures \result === 0
export function refuteSelectedLabel(): number {
  return spotSelectedLabel();
}

// pdd_refute: done_label_muted
//@ skip
//@ ensures \result === "mmmmmm"
export function refutePlainLabel(): string {
  return spotPlainLabel();
}

// pdd_refute: row_wider_than_the_width
//@ skip
//@ ensures \result === 6
export function refuteRowCut(): number {
  return spotRowCut();
}

// pdd_refute: blank_lines_dropped
//@ skip
//@ ensures \result === 0
export function refuteHeight(): number {
  return spotHeight();
}

// pdd_refute: to_do_marked_stopped
//@ skip
//@ ensures \result === "✓●✗○"
export function refuteMarksUnicode(): string {
  return spotMarksUnicode();
}

// pdd_refute: ascii_keeps_the_unicode_marks
//@ skip
//@ ensures \result === "✓●○✗"
export function refuteMarksAscii(): string {
  return spotMarksAscii();
}

// pdd_refute: marks_in_one_tone
//@ skip
//@ ensures \result === "dddd"
export function refuteMarkTones(): string {
  return spotMarkTones();
}

// pdd_refute: labels_all_plain
//@ skip
//@ ensures \result === "    "
export function refuteLabelTones(): string {
  return spotLabelTones();
}

// pdd_refute: empty_plan_draws_a_line
//@ skip
//@ ensures \result === 1
export function refuteEmptyMap(): number {
  return spotEmptyMap();
}

// pdd_refute: one_station_misplaced
//@ skip
//@ ensures \result === 0
export function refuteOneStation(): number {
  return spotOneStation();
}

// pdd_refute: no_station_a_row
//@ skip
//@ ensures \result === 0
export function refuteEmptyLayout(): number {
  return spotEmptyLayout();
}

// The recursive lookups are spec functions that contracts name: no code that runs calls them, only their own
// definitions do, so no list or text is too long for the stack.
test("only clauses and the spec functions themselves call the recursive lookups", () => {
  const recursive = new Set(["numberFrom", "numberAt", "textFrom", "textAt", "flagFrom", "flagAt", "repeated", "stationLine", "tagFrom", "nextTagFrom", "rowFrom", "rowAt", "ownersFrom", "ownersAt", "blankAt", "cellAt", "ownerAt", "selectedFrom", "selectedMoveFrom", "commandFrom", "commandAt"]);
  const file = fileURLToPath(new URL("./metro-map.ts", import.meta.url));
  const source = ts.createSourceFile(file, readFileSync(file, "utf8"), ts.ScriptTarget.Latest, true);
  const callers: string[] = [];
  const visit = (node: ts.Node, inside: string | undefined) => {
    const name = ts.isFunctionDeclaration(node) && node.name !== undefined ? node.name.text : inside;
    if (ts.isCallExpression(node) && ts.isIdentifier(node.expression) && recursive.has(node.expression.text) && !recursive.has(name ?? "")) {
      callers.push(`${name ?? "the module"} calls ${node.expression.text}`);
    }
    ts.forEachChild(node, child => visit(child, name));
  };
  visit(source, undefined);
  assert.deepEqual(callers, []);
});
