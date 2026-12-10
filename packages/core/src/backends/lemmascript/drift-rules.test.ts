import { test } from "node:test";
import assert from "node:assert/strict";

import {
  spotDrifted,
  spotEmptyWarning,
  spotErrorsJoined,
  spotKeptCharacters,
  spotNotDrifted,
  spotNotWarnings,
  spotReasonFallback,
  spotTrimmedBlank,
  spotTrimmedCharacters,
  spotTrimmedLine,
  spotWarningsReported,
} from "./drift-rules.ts";

// Each spot function is proved in drift-rules.proof.lean; these run the same calls in Node, so both readings agree.

test("spotTrimmedCharacters", () => assert.equal(spotTrimmedCharacters(), true));
test("spotKeptCharacters", () => assert.equal(spotKeptCharacters(), false));
test("spotTrimmedLine", () => assert.equal(spotTrimmedLine(), "WARNING: x y"));
test("spotTrimmedBlank", () => assert.equal(spotTrimmedBlank(), ""));
test("spotWarningsReported", () => assert.deepEqual(spotWarningsReported(), ["=== on objects", "x"]));
test("spotNotWarnings", () => assert.deepEqual(spotNotWarnings(), []));
test("spotEmptyWarning", () => assert.deepEqual(spotEmptyWarning(), [""]));
test("spotErrorsJoined", () => assert.equal(spotErrorsJoined(), "a; b"));
test("spotReasonFallback", () => assert.equal(spotReasonFallback(), "exited 1"));
test("spotDrifted", () => assert.deepEqual(spotDrifted(), ["a.def.lean", "a.types.lean"]));
test("spotNotDrifted", () => assert.deepEqual(spotNotDrifted(), []));

// The refuted spots: each claims the wrong answer to a spot above and must not prove once its //@ skip is removed.

// pdd_refute: a_trim_character_kept
//@ skip
//@ ensures \result === false
export function refuteTrimmedCharacters(): boolean {
  return spotTrimmedCharacters();
}

// pdd_refute: a_kept_character_trimmed
//@ skip
//@ ensures \result === true
export function refuteKeptCharacters(): boolean {
  return spotKeptCharacters();
}

// pdd_refute: leading_space_kept
//@ skip
//@ ensures \result === " WARNING: x y"
export function refuteTrimmedLine(): string {
  return spotTrimmedLine();
}

// pdd_refute: blank_line_kept
//@ skip
//@ ensures \result.length > 0
export function refuteTrimmedBlank(): string {
  return spotTrimmedBlank();
}

// pdd_refute: indented_warning_missed
//@ skip
//@ ensures forall(k: nat, k < \result.length ==> \result[k] !== "=== on objects")
export function refuteWarningsReported(): string[] {
  return spotWarningsReported();
}

// pdd_refute: marker_inside_line_read
//@ skip
//@ ensures \result.length > 0
export function refuteNotWarnings(): string[] {
  return spotNotWarnings();
}

// pdd_refute: empty_warning_dropped
//@ skip
//@ ensures forall(k: nat, k < \result.length ==> \result[k] !== "")
export function refuteEmptyWarning(): string[] {
  return spotEmptyWarning();
}

// pdd_refute: errors_joined_without_space
//@ skip
//@ ensures \result === "a;b"
export function refuteErrorsJoined(): string {
  return spotErrorsJoined();
}

// pdd_refute: fallback_ignored
//@ skip
//@ ensures \result === ""
export function refuteReasonFallback(): string {
  return spotReasonFallback();
}

// pdd_refute: missing_file_not_drift
//@ skip
//@ ensures forall(k: nat, k < \result.length ==> \result[k] !== "a.def.lean")
export function refuteDrifted(): string[] {
  return spotDrifted();
}

// pdd_refute: same_text_drifts
//@ skip
//@ ensures \result.length > 0
export function refuteNotDrifted(): string[] {
  return spotNotDrifted();
}
