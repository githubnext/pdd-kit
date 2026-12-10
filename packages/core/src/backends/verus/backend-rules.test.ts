import { test } from "node:test";
import assert from "node:assert/strict";

import {
  spotChannelWithoutDash,
  spotLinks,
  spotNoPackageUnjudged,
  spotNoRefutedTestPasses,
  spotNoRustFiles,
  spotOtherEntries,
  spotOutcomes,
  spotPinnedChannel,
  spotRustFilesInOrder,
  spotSkipped,
  spotTrustLines,
  spotUnreadableFails,
  spotWalkedAndRead,
} from "./backend-rules.ts";
import type { StepVerdict } from "./backend-rules.ts";

// The spot functions sit in backend-rules.ts, beside the pure functions their contracts name. Each runs here, and each
// refuted spot below claims a wrong answer from a spot function's proved contract, and must not prove.

test("spotChannelWithoutDash", () => assert.deepEqual(spotChannelWithoutDash(), "nightly"));
test("spotLinks", () => assert.deepEqual(spotLinks(), true));
test("spotNoPackageUnjudged", () => assert.deepEqual(spotNoPackageUnjudged(), "unjudged"));
test("spotNoRefutedTestPasses", () => assert.deepEqual(spotNoRefutedTestPasses(), "pass"));
test("spotNoRustFiles", () => assert.deepEqual(spotNoRustFiles(), []));
test("spotOtherEntries", () => assert.deepEqual(spotOtherEntries(), true));
test("spotOutcomes", () => assert.deepEqual(spotOutcomes(), true));
test("spotPinnedChannel", () => assert.deepEqual(spotPinnedChannel(), "1.100.0"));
test("spotRustFilesInOrder", () => assert.deepEqual(spotRustFilesInOrder(), ["src/lib.rs", ".rs", "src/b.rs"]));
test("spotSkipped", () => assert.deepEqual(spotSkipped(), true));
test("spotTrustLines", () => assert.deepEqual(spotTrustLines(), true));
test("spotUnreadableFails", () => assert.deepEqual(spotUnreadableFails(), "fail"));
test("spotWalkedAndRead", () => assert.deepEqual(spotWalkedAndRead(), true));

// pdd_refute: channel_keeps_the_target
//@ skip
//@ ensures \result === "1.100.0-x86_64"
export function refuteChannelKeepsTheTarget(): string {
  return spotPinnedChannel();
}

// pdd_refute: non_rust_file_reaches_the_gate
//@ skip
//@ ensures \result.length === 3 && \result[1] === "src/a.rsx"
export function refuteNonRustFileReachesTheGate(): string[] {
  return spotRustFilesInOrder();
}

// pdd_refute: target_walked
//@ skip
//@ ensures \result === false
export function refuteTargetWalked(): boolean {
  return spotSkipped();
}

// pdd_refute: link_to_a_folder_walked
//@ skip
//@ ensures \result === false
export function refuteLinkToAFolderWalked(): boolean {
  return spotLinks();
}

// pdd_refute: unreadable_test_passes
//@ skip
//@ ensures \result === "pass"
export function refuteUnreadableTestPasses(): StepVerdict {
  return spotUnreadableFails();
}

// pdd_refute: no_package_passes
//@ skip
//@ ensures \result === "pass"
export function refuteNoPackagePasses(): StepVerdict {
  return spotNoPackageUnjudged();
}

// pdd_refute: verified_refute_passes
//@ skip
//@ ensures \result === false
export function refuteVerifiedRefutePasses(): boolean {
  return spotOutcomes();
}

// pdd_refute: files_named_without_files
//@ skip
//@ ensures \result === false
export function refuteFilesNamedWithoutFiles(): boolean {
  return spotTrustLines();
}
