import { test } from "node:test";
import assert from "node:assert/strict";

import {
  bindRefusal,
  headerRefusal,
  spotCarriageReturnControl,
  spotCoveredReach,
  spotKeptAfterMask,
  spotOverlappingFound,
  spotPartialNotFound,
  spotRunOneMask,
  spotSingleUnitMasked,
} from "./secret-rules.ts";

// The spot functions of the rules with loops sit in secret-rules.ts; those of headerRefusal and bindRefusal sit here,
// where lsc reads the two from their contracts alone, so each is proved from its contract, never from the code. Each
// refuted spot below claims a wrong answer from a spot function's proved contract, and must not prove.

// pdd_spot: a credential goes to the origin it is bound to over https.
//@ ensures \result === ""
export function spotSentToOwnOrigin(): string {
  return headerRefusal(true, "https://api.github.com", true, "https://api.github.com", "https:", false, false, false);
}

// pdd_spot: a credential with no origin of its own is never sent.
//@ ensures \result === "no origin"
export function spotNoOriginRefused(): string {
  return headerRefusal(false, "", true, "https://api.github.com", "https:", false, false, false);
}

// pdd_spot: an origin that only starts like the bound one is another origin.
//@ ensures \result === "another origin"
export function spotLookAlikeRefused(): string {
  return headerRefusal(true, "https://api.github.com", true, "https://api.github.com.evil.example", "https:", false, false, false);
}

// pdd_spot: plain http to this machine's loopback goes, but not through an HTTP proxy.
//@ ensures \result === "proxy"
export function spotLoopbackProxyRefused(): string {
  return headerRefusal(true, "http://127.0.0.1:4100", true, "http://127.0.0.1:4100", "http:", true, true, false);
}

// pdd_spot: plain http to a host that isn't this machine's loopback is never sent a credential.
//@ ensures \result === "unencrypted"
export function spotPlainHttpOffLoopbackRefused(): string {
  return headerRefusal(true, "http://planner.example", true, "http://planner.example", "http:", false, false, false);
}

// pdd_spot: a credential bound once is never bound again.
//@ ensures \result === "bound already"
export function spotRebindRefused(): string {
  return bindRefusal(true, true, true, true, "https:", false);
}

// pdd_spot: plain http to another host is never bound.
//@ ensures \result === "unencrypted"
export function spotPlainHttpNotBound(): string {
  return bindRefusal(false, true, true, true, "http:", false);
}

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
  assert.equal(spotSingleUnitMasked(), -1);
  assert.equal(spotPlainHttpOffLoopbackRefused(), "unencrypted");
});
