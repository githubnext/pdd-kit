import assert from "node:assert/strict";
import { test } from "node:test";
// TRUSTED: batchLineKind's requires (as many keys as shapes): each of its two calls passes two literal arrays of the same length, 2 and 1.
import { batchCredited, batchLineKind, endStep, frameStep, knownRequest, sharesProcess } from "./audit-batch-rules.ts";

// pdd_spot: A source file and its SPOT file, whose proofs one Lake package builds, are audited in one process.
//@ ensures \result === true
export function spotSamePackageShares(): boolean {
  return sharesProcess("/work/app", "/work/app", 3, 3);
}
test("spotSamePackageShares", () => assert.equal(spotSamePackageShares(), true));

// pdd_spot: Files in two Lake packages, with their own search paths and build folders, are audited in a process each.
//@ ensures \result === false
export function spotOtherPackageAlone(): boolean {
  return sharesProcess("/work/app", "/work/lib", 3, 3);
}
test("spotOtherPackageAlone", () => assert.equal(spotOtherPackageAlone(), false));

// pdd_spot: The line opening a frame is read as one, in the order Lean prints its keys.
//@ ensures \result === "open"
export function spotOpenLine(): string {
  return batchLineKind(["modules", "request"], ["strings", "integer"]);
}
test("spotOpenLine", () => assert.equal(spotOpenLine(), "open"));

// pdd_spot: A line of the audit in the frame, such as its closing count, is a body line, not the frame's closing.
//@ ensures \result === "body"
export function spotCountIsBody(): string {
  return batchLineKind(["constants"], ["integer"]);
}
test("spotCountIsBody", () => assert.equal(spotCountIsBody(), "body"));

// pdd_spot: A frame opens on the line naming its request with exactly its modules.
//@ ensures \result === "open"
export function spotFrameOpens(): string {
  return frameStep("waiting", "open", 1, 1, true);
}
test("spotFrameOpens", () => assert.equal(spotFrameOpens(), "open"));

// pdd_spot: A frame opened for a request with another file's modules, as when the files are swapped, is broken.
//@ ensures \result === "broken"
export function spotSwappedModulesBreak(): string {
  return frameStep("waiting", "open", 0, 0, false);
}
test("spotSwappedModulesBreak", () => assert.equal(spotSwappedModulesBreak(), "broken"));

// pdd_spot: Another request's frame opening inside this one breaks it.
//@ ensures \result === "broken"
export function spotOtherFrameInsideBreaks(): string {
  return frameStep("open", "open", 1, 0, true);
}
test("spotOtherFrameInsideBreaks", () => assert.equal(spotOtherFrameInsideBreaks(), "broken"));

// pdd_spot: The kernel's replay line for the request closes its frame.
//@ ensures \result === "closed"
export function spotReplayCloses(): string {
  return frameStep("open", "close", 0, 0, true);
}
test("spotReplayCloses", () => assert.equal(spotReplayCloses(), "closed"));

// pdd_spot: The run's end inside an open frame breaks it.
//@ ensures \result === "broken"
export function spotEndInsideBreaks(): string {
  return frameStep("open", "end", 2, 0, true);
}
test("spotEndInsideBreaks", () => assert.equal(spotEndInsideBreaks(), "broken"));

// pdd_spot: Another request's lines leave a frame closed before them closed.
//@ ensures \result === "closed"
export function spotLaterFrameKeepsClosed(): string {
  return frameStep("closed", "open", 1, 0, true);
}
test("spotLaterFrameKeepsClosed", () => assert.equal(spotLaterFrameKeepsClosed(), "closed"));

// pdd_spot: The run's end line names how many requests it finished.
//@ ensures \result === 2
export function spotEndCounts(): number {
  const notEnded = -1;
  return endStep(notEnded, "end", 2);
}
test("spotEndCounts", () => assert.equal(spotEndCounts(), 2));

// pdd_spot: A line after the run's end leaves no end to count.
//@ ensures \result === -2
export function spotLineAfterEnd(): number {
  return endStep(2, "body", 0);
}
test("spotLineAfterEnd", () => assert.equal(spotLineAfterEnd(), -2));

// pdd_spot: A run that exited 0, quietly, after ending both requests, both frames closed and read whole, is credited.
//@ ensures \result === true
export function spotCredited(): boolean {
  return batchCredited(0, true, 2, 2, 2, 2, 0);
}
test("spotCredited", () => assert.equal(spotCredited(), true));

// pdd_spot: When the kernel rejects the second request, the run exits 3, and the first request's closed frame isn't credited either.
//@ ensures \result === false
export function spotLateRejection(): boolean {
  const notEnded = -1;
  return batchCredited(3, false, 2, 1, 1, notEnded, 0);
}
test("spotLateRejection", () => assert.equal(spotLateRejection(), false));

// pdd_spot: Output cut before the run's end isn't credited, even with exit 0 and both frames closed.
//@ ensures \result === false
export function spotTruncated(): boolean {
  const notEnded = -1;
  return batchCredited(0, true, 2, 2, 2, notEnded, 0);
}
test("spotTruncated", () => assert.equal(spotTruncated(), false));

// pdd_spot: When one frame's audit lines don't read whole, such as a count that disagrees, no frame is credited.
//@ ensures \result === false
export function spotUncleanBody(): boolean {
  return batchCredited(0, true, 2, 2, 1, 2, 0);
}

// pdd_spot: When one frame never closes, as when it was nested in another, no frame is credited, the closed one included.
//@ ensures \result === false
export function spotOneFrameOpen(): boolean {
  return batchCredited(0, true, 2, 1, 1, 2, 0);
}
test("spotUncleanBody", () => assert.equal(spotUncleanBody(), false));
test("spotOneFrameOpen", () => assert.equal(spotOneFrameOpen(), false));

// pdd_spot: A frame line naming a request past those the run was given is a foreign one.
//@ ensures \result === false
export function spotRequestPastTheEnd(): boolean {
  return knownRequest(2, 2);
}
test("spotRequestPastTheEnd", () => assert.equal(spotRequestPastTheEnd(), false));

// pdd_spot: Two closed frames and the run's end don't earn credit when another line framed a request the run wasn't given.
//@ ensures \result === false
export function spotForeignFrame(): boolean {
  return batchCredited(0, true, 2, 2, 2, 2, 1);
}
test("spotForeignFrame", () => assert.equal(spotForeignFrame(), false));

// pdd_refute: count_alone_credits
//@ skip
//@ ensures \result === true
export function refuteCountAloneCredits(): boolean {
  return batchCredited(0, true, 2, 0, 2, 2, 0);
}

// pdd_refute: failed_run_credits
//@ skip
//@ ensures \result === true
export function refuteFailedRunCredits(): boolean {
  return batchCredited(3, true, 2, 2, 2, 2, 0);
}

// pdd_refute: swapped_modules_open
//@ skip
//@ ensures \result === "open"
export function refuteSwappedModulesOpen(): string {
  return frameStep("waiting", "open", 0, 0, false);
}

// pdd_refute: other_package_shares
//@ skip
//@ ensures \result === true
export function refuteOtherPackageShares(): boolean {
  return sharesProcess("/work/app", "/work/lib", 3, 3);
}

// pdd_refute: reopened_frame_stays_closed
//@ skip
//@ ensures \result === "closed"
export function refuteReopenedFrameStaysClosed(): string {
  return frameStep("closed", "open", 0, 0, true);
}

// pdd_refute: foreign_frame_credits
//@ skip
//@ ensures \result === true
export function refuteForeignFrameCredits(): boolean {
  return batchCredited(0, true, 2, 2, 2, 2, 1);
}

// pdd_refute: single_request_credits
//@ skip
//@ ensures \result === true
export function refuteSingleRequestCredits(): boolean {
  return batchCredited(0, true, 1, 1, 1, 1, 0);
}
