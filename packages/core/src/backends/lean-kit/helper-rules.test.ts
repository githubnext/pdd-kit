import assert from "node:assert/strict";
import { test } from "node:test";
import { helperAttempts } from "./helper-rules.ts";

// pdd_spot: The installed build with the pinned SHA-256, made from the source the interpreter would run, runs natively, once.
//@ ensures \result.length === 1 && \result[0] === "native"
export function spotVerifiedBuild(): string[] {
  return helperAttempts("4a0e10263ffcdb08a9576009a0c8a35662d42b5651fc87d0f73d4351f4d1bea9", "4a0e10263ffcdb08a9576009a0c8a35662d42b5651fc87d0f73d4351f4d1bea9", "873e605f041e1219fd47d92454c2a7f527d1d8c9884183652bc9e613ca8850c8", "873e605f041e1219fd47d92454c2a7f527d1d8c9884183652bc9e613ca8850c8");
}
test("spotVerifiedBuild", () => assert.deepEqual(spotVerifiedBuild(), ["native"]));

// pdd_spot: A platform pdd-kit pins no build for runs the program through Lean's interpreter, even with no build installed to compare.
//@ ensures \result.length === 1 && \result[0] === "interpreted"
export function spotNoPin(): string[] {
  return helperAttempts("", "", "873e605f041e1219fd47d92454c2a7f527d1d8c9884183652bc9e613ca8850c8", "873e605f041e1219fd47d92454c2a7f527d1d8c9884183652bc9e613ca8850c8");
}
test("spotNoPin", () => assert.deepEqual(spotNoPin(), ["interpreted"]));

// pdd_spot: With no build installed, the program runs through Lean's interpreter.
//@ ensures \result.length === 1 && \result[0] === "interpreted"
export function spotMissingBuild(): string[] {
  return helperAttempts("4a0e10263ffcdb08a9576009a0c8a35662d42b5651fc87d0f73d4351f4d1bea9", "", "873e605f041e1219fd47d92454c2a7f527d1d8c9884183652bc9e613ca8850c8", "873e605f041e1219fd47d92454c2a7f527d1d8c9884183652bc9e613ca8850c8");
}
test("spotMissingBuild", () => assert.deepEqual(spotMissingBuild(), ["interpreted"]));

// pdd_spot: An installed build with one byte changed has another SHA-256, and the program runs through Lean's interpreter.
//@ ensures \result.length === 1 && \result[0] === "interpreted"
export function spotTamperedBuild(): string[] {
  return helperAttempts("4a0e10263ffcdb08a9576009a0c8a35662d42b5651fc87d0f73d4351f4d1bea9", "79fd4ef61c152cda33bbfba3148a7bd70e9735a9301185ed8ca517feb70980a0", "873e605f041e1219fd47d92454c2a7f527d1d8c9884183652bc9e613ca8850c8", "873e605f041e1219fd47d92454c2a7f527d1d8c9884183652bc9e613ca8850c8");
}
test("spotTamperedBuild", () => assert.deepEqual(spotTamperedBuild(), ["interpreted"]));

// pdd_spot: A source that isn't the one the pinned build is made from, such as a stale audit program beside a gate, runs through Lean's interpreter, as written.
//@ ensures \result.length === 1 && \result[0] === "interpreted"
export function spotOtherSource(): string[] {
  return helperAttempts("4a0e10263ffcdb08a9576009a0c8a35662d42b5651fc87d0f73d4351f4d1bea9", "4a0e10263ffcdb08a9576009a0c8a35662d42b5651fc87d0f73d4351f4d1bea9", "e8c4405ce391a2e7e1510e011142eeec7643eb14a364b0a0738bb1bd64a59fe4", "873e605f041e1219fd47d92454c2a7f527d1d8c9884183652bc9e613ca8850c8");
}
test("spotOtherSource", () => assert.deepEqual(spotOtherSource(), ["interpreted"]));

// pdd_refute: native_without_pin
//@ skip
//@ ensures \result[0] === "native"
export function refuteNativeWithoutPin(): string[] {
  return helperAttempts("", "", "873e605f041e1219fd47d92454c2a7f527d1d8c9884183652bc9e613ca8850c8", "873e605f041e1219fd47d92454c2a7f527d1d8c9884183652bc9e613ca8850c8");
}

// pdd_refute: tampered_build_runs
//@ skip
//@ ensures \result[0] === "native"
export function refuteTamperedBuildRuns(): string[] {
  return helperAttempts("4a0e10263ffcdb08a9576009a0c8a35662d42b5651fc87d0f73d4351f4d1bea9", "79fd4ef61c152cda33bbfba3148a7bd70e9735a9301185ed8ca517feb70980a0", "873e605f041e1219fd47d92454c2a7f527d1d8c9884183652bc9e613ca8850c8", "873e605f041e1219fd47d92454c2a7f527d1d8c9884183652bc9e613ca8850c8");
}

// pdd_refute: interpreted_after_native
//@ skip
//@ ensures \result.length === 2
export function refuteInterpretedAfterNative(): string[] {
  return helperAttempts("4a0e10263ffcdb08a9576009a0c8a35662d42b5651fc87d0f73d4351f4d1bea9", "4a0e10263ffcdb08a9576009a0c8a35662d42b5651fc87d0f73d4351f4d1bea9", "873e605f041e1219fd47d92454c2a7f527d1d8c9884183652bc9e613ca8850c8", "873e605f041e1219fd47d92454c2a7f527d1d8c9884183652bc9e613ca8850c8");
}

// pdd_refute: verified_build_skipped
//@ skip
//@ ensures \result[0] === "interpreted"
export function refuteVerifiedBuildSkipped(): string[] {
  return helperAttempts("4a0e10263ffcdb08a9576009a0c8a35662d42b5651fc87d0f73d4351f4d1bea9", "4a0e10263ffcdb08a9576009a0c8a35662d42b5651fc87d0f73d4351f4d1bea9", "873e605f041e1219fd47d92454c2a7f527d1d8c9884183652bc9e613ca8850c8", "873e605f041e1219fd47d92454c2a7f527d1d8c9884183652bc9e613ca8850c8");
}
