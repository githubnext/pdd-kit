import { test } from "node:test";
import assert from "node:assert/strict";

import {
  spotCarriageReturnControl,
  spotCoveredReach,
  spotKeptAfterMask,
  spotLookAlikeRefused,
  spotLoopbackProxyRefused,
  spotNoOriginRefused,
  spotOverlappingFound,
  spotPartialNotFound,
  spotPlainHttpNotBound,
  spotRebindRefused,
  spotRunOneMask,
  spotSentToOwnOrigin,
} from "./secret-rules.ts";

// The spot functions sit in secret-rules.ts, beside the rules whose contracts prove them. Each refuted spot below
// claims a wrong answer from a spot function's proved contract, and must not prove.

// pdd_refute: overlapping_occurrence_missed
//@ skip
//@ ensures \result === 2
export function refuteOverlappingFound(): number {
  return spotOverlappingFound();
}

// pdd_refute: covered_run_unit_kept
//@ skip
//@ ensures \result === 4
export function refuteRunOneMask(): number {
  return spotRunOneMask();
}

// pdd_refute: credential_sent_to_look_alike_origin
//@ skip
//@ ensures \result === ""
export function refuteLookAlikeRefused(): string {
  return spotLookAlikeRefused();
}

// pdd_refute: credential_sent_without_origin
//@ skip
//@ ensures \result === ""
export function refuteNoOriginRefused(): string {
  return spotNoOriginRefused();
}

// pdd_refute: credential_bound_twice
//@ skip
//@ ensures \result === ""
export function refuteRebindRefused(): string {
  return spotRebindRefused();
}

test("the spots answer as their contracts say", () => {
  assert.equal(spotOverlappingFound(), 4);
  assert.equal(spotPartialNotFound(), 0);
  assert.equal(spotCoveredReach(), "0110");
  assert.equal(spotRunOneMask(), 3);
  assert.equal(spotKeptAfterMask(), 121);
  assert.equal(spotCarriageReturnControl(), true);
  assert.equal(spotSentToOwnOrigin(), "");
  assert.equal(spotNoOriginRefused(), "no origin");
  assert.equal(spotLookAlikeRefused(), "another origin");
  assert.equal(spotLoopbackProxyRefused(), "proxy");
  assert.equal(spotRebindRefused(), "bound already");
  assert.equal(spotPlainHttpNotBound(), "unencrypted");
});
