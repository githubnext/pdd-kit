import { test } from "node:test";
import assert from "node:assert/strict";

import {
  spotHiddenCharacter,
  spotLineCommentBlanked,
  spotLocalInstance,
  spotLocalInstancesIsNone,
  spotLongerNamesNotReported,
  spotNestedBlockBlanked,
  spotNoHiddenCharacter,
  spotNonlocalIsNone,
  spotOpenThenSlashStaysOpen,
  spotScopedInstance,
  spotSetOptionMaxRecDepth,
  spotSetOptionNoSpaceIsNone,
  spotSetOptionTraceIsNone,
  spotStringBlanked,
  spotStringGapKeepsLine,
  spotUnusedWordNotReported,
  spotWatchedWordUsed,
} from "./marker-rules.ts";

// The spot functions sit in marker-rules.ts, beside the helpers the contracts name: lsc 0.6.6 writes an imported
// function's contract into this module without those helpers, so it can't build here. This module imports nothing else
// from it, so the only contracts lsc carries here are the spots', which take no parameters. Each refuted spot below
// claims a wrong answer from a spot function's proved contract, and must not prove. The Node test of the value domain is
// in test/marker-rules-domain.test.ts.

// pdd_refute: string_gap_drops_line
//@ skip
//@ ensures \result === "\"   \"\nsorry"
export function refuteStringGapDropsLine(): string {
  return spotStringGapKeepsLine();
}

// pdd_refute: line_comment_kept
//@ skip
//@ ensures \result === "x -- sorry\ny"
export function refuteLineCommentKept(): string {
  return spotLineCommentBlanked();
}

// pdd_refute: inner_block_closes_comment
//@ skip
//@ ensures \result === "                  -/x"
export function refuteInnerBlockClosesComment(): string {
  return spotNestedBlockBlanked();
}

// pdd_refute: used_word_missed
//@ skip
//@ ensures \result === false
export function refuteUsedWordMissed(): boolean {
  return spotWatchedWordUsed();
}

// pdd_refute: dotted_name_reported
//@ skip
//@ ensures \result === true
export function refuteDottedNameReported(): boolean {
  return spotLongerNamesNotReported();
}

// pdd_refute: nonlocal_reported
//@ skip
//@ ensures \result === true
export function refuteNonlocalReported(): boolean {
  return spotNonlocalIsNone();
}

// pdd_refute: trace_option_reported
//@ skip
//@ ensures \result === true
export function refuteTraceOptionReported(): boolean {
  return spotSetOptionTraceIsNone();
}

// pdd_refute: hidden_character_missed
//@ skip
//@ ensures \result === false
export function refuteHiddenCharacterMissed(): boolean {
  return spotHiddenCharacter();
}

test("spotLineCommentBlanked", () => assert.equal(spotLineCommentBlanked(), "x         \ny"));
test("spotNestedBlockBlanked", () => assert.equal(spotNestedBlockBlanked(), " ".repeat(21) + "x"));
test("spotStringBlanked", () => assert.equal(spotStringBlanked(), "s := \"     \""));
test("spotStringGapKeepsLine", () => assert.equal(spotStringGapKeepsLine(), "\"  \n \"\nsorry"));
test("spotOpenThenSlashStaysOpen", () => assert.equal(spotOpenThenSlashStaysOpen(), " ".repeat(9)));
test("spotWatchedWordUsed", () => assert.equal(spotWatchedWordUsed(), true));
test("spotUnusedWordNotReported", () => assert.equal(spotUnusedWordNotReported(), false));
test("spotLongerNamesNotReported", () => assert.equal(spotLongerNamesNotReported(), false));
test("spotLocalInstance", () => assert.equal(spotLocalInstance(), true));
test("spotScopedInstance", () => assert.equal(spotScopedInstance(), true));
test("spotLocalInstancesIsNone", () => assert.equal(spotLocalInstancesIsNone(), false));
test("spotNonlocalIsNone", () => assert.equal(spotNonlocalIsNone(), false));
test("spotSetOptionMaxRecDepth", () => assert.equal(spotSetOptionMaxRecDepth(), true));
test("spotSetOptionTraceIsNone", () => assert.equal(spotSetOptionTraceIsNone(), false));
test("spotSetOptionNoSpaceIsNone", () => assert.equal(spotSetOptionNoSpaceIsNone(), false));
test("spotHiddenCharacter", () => assert.equal(spotHiddenCharacter(), true));
test("spotNoHiddenCharacter", () => assert.equal(spotNoHiddenCharacter(), false));
