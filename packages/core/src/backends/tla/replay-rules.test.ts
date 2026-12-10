import { test } from "node:test";
import assert from "node:assert/strict";

import {
  spotAllAgreePasses,
  spotCount,
  spotNoTraceEndIsError,
  spotNoTracesFails,
  spotOneDisagreementFails,
  spotOneErrorFails,
  spotOtherInvariantIsError,
  spotPassDisagrees,
  spotTlcErrorIsError,
  spotTraceEndAgrees,
  spotUncheckedIsError,
} from "./replay-rules.ts";

// The spot functions sit in replay-rules.ts, beside the reader disagreementCount's contract names. Each refuted spot
// below claims a wrong answer from a spot function's proved contract, and must not prove.

// pdd_refute: unfinished_run_agrees
//@ skip
//@ ensures \result === "agrees"
export function refuteUncheckedAgrees(): string {
  return spotUncheckedIsError();
}

// pdd_refute: clean_pass_agrees
//@ skip
//@ ensures \result === "agrees"
export function refutePassAgrees(): string {
  return spotPassDisagrees();
}

// pdd_refute: other_invariant_agrees
//@ skip
//@ ensures \result === "agrees"
export function refuteOtherInvariantAgrees(): string {
  return spotOtherInvariantIsError();
}

// pdd_refute: trace_end_disagrees
//@ skip
//@ ensures \result === "disagrees"
export function refuteTraceEndDisagrees(): string {
  return spotTraceEndAgrees();
}

// pdd_refute: replay_with_an_error_passes
//@ skip
//@ ensures \result === true
export function refuteOneErrorPasses(): boolean {
  return spotOneErrorFails();
}

// pdd_refute: empty_replay_passes
//@ skip
//@ ensures \result === true
export function refuteNoTracesPasses(): boolean {
  return spotNoTracesFails();
}

// pdd_refute: errors_not_counted
//@ skip
//@ ensures \result === 1
export function refuteCount(): number {
  return spotCount();
}

test("spotTraceEndAgrees", () => assert.equal(spotTraceEndAgrees(), "agrees"));
test("spotPassDisagrees", () => assert.equal(spotPassDisagrees(), "disagrees"));
test("spotUncheckedIsError", () => assert.equal(spotUncheckedIsError(), "error"));
test("spotTlcErrorIsError", () => assert.equal(spotTlcErrorIsError(), "error"));
test("spotOtherInvariantIsError", () => assert.equal(spotOtherInvariantIsError(), "error"));
test("spotNoTraceEndIsError", () => assert.equal(spotNoTraceEndIsError(), "error"));
test("spotAllAgreePasses", () => assert.equal(spotAllAgreePasses(), true));
test("spotOneErrorFails", () => assert.equal(spotOneErrorFails(), false));
test("spotOneDisagreementFails", () => assert.equal(spotOneDisagreementFails(), false));
test("spotNoTracesFails", () => assert.equal(spotNoTracesFails(), false));
test("spotCount", () => assert.equal(spotCount(), 2));
