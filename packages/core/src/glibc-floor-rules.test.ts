import assert from "node:assert/strict";
import { test } from "node:test";

import {
  spotFirstOfEqual,
  spotLastGroupDropped,
  spotNamesRefused,
  spotNewestByNumber,
  spotNoVersions,
  spotPlatforms,
  spotThirdField,
  spotTrailingDot,
  spotVersionsInOrder,
} from "./glibc-floor-rules.ts";

// The spot functions sit in glibc-floor-rules.ts, beside the helpers their contracts name: lsc writes an imported
// function's contract into another module with those helpers unqualified and without their module, so it can't build
// here. Each refuted spot below claims a wrong answer from a spot function's proved contract, and must not prove.

// pdd_refute: versions_reversed
//@ skip
//@ ensures \result[0] === "2.34"
export function refuteVersionsReversed(): string[] {
  return spotVersionsInOrder();
}

// pdd_refute: letter_after_number_read
//@ skip
//@ ensures \result.length === 1
export function refuteLetterAfterNumberRead(): string[] {
  return spotNamesRefused();
}

// pdd_refute: last_group_kept
//@ skip
//@ ensures \result[0] === "2.17.3"
export function refuteLastGroupKept(): string[] {
  return spotLastGroupDropped();
}

// pdd_refute: trailing_dot_kept
//@ skip
//@ ensures \result[0] === "2.38."
export function refuteTrailingDotKept(): string[] {
  return spotTrailingDot();
}

// pdd_refute: later_is_newer
//@ skip
//@ ensures \result === 2
export function refuteLaterIsNewer(): number {
  return spotNewestByNumber();
}

// pdd_refute: later_equal_kept
//@ skip
//@ ensures \result === 1
export function refuteLaterEqualKept(): number {
  return spotFirstOfEqual();
}

// pdd_refute: third_field_ignored
//@ skip
//@ ensures \result === 0
export function refuteThirdFieldIgnored(): number {
  return spotThirdField();
}

// pdd_refute: floor_without_versions
//@ skip
//@ ensures \result === 0
export function refuteFloorWithoutVersions(): number {
  return spotNoVersions();
}

// pdd_refute: byte_order_ignored
//@ skip
//@ ensures \result[3] === "linux-x64"
export function refuteByteOrderIgnored(): string[] {
  return spotPlatforms();
}

test("spotVersionsInOrder", () => assert.deepEqual(spotVersionsInOrder(), ["2.17", "2.34"]));
test("spotNamesRefused", () => assert.deepEqual(spotNamesRefused(), []));
test("spotLastGroupDropped", () => assert.deepEqual(spotLastGroupDropped(), ["2.17"]));
test("spotTrailingDot", () => assert.deepEqual(spotTrailingDot(), ["2.38"]));
test("spotNewestByNumber", () => assert.equal(spotNewestByNumber(), 1));
test("spotFirstOfEqual", () => assert.equal(spotFirstOfEqual(), 0));
test("spotThirdField", () => assert.equal(spotThirdField(), 1));
test("spotNoVersions", () => assert.equal(spotNoVersions(), -1));
test("spotPlatforms", () => assert.deepEqual(spotPlatforms(), ["linux-x64", "linux-arm64", "linux-arm64", ""]));
