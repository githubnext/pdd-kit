import assert from "node:assert/strict";
import { test } from "node:test";
import { gobraBodyEvidence } from "./evidence-rules.ts";

// pdd_spot: A successful check of a local body counts as proof.
//@ ensures \result
export function spotLocalProof(): boolean {
  return gobraBodyEvidence(false, false, false, true, true, true, true, false);
}
test("spotLocalProof", () => assert.equal(spotLocalProof(), true));

// pdd_spot: A verified failure can support a refutation.
//@ ensures \result
export function spotLocalRefutation(): boolean {
  return gobraBodyEvidence(false, false, false, true, true, true, false, true);
}
test("spotLocalRefutation", () => assert.equal(spotLocalRefutation(), true));

// pdd_spot: A trusted body is not a proof.
//@ ensures !\result
export function spotTrustedBody(): boolean {
  return gobraBodyEvidence(true, false, false, true, true, true, true, false);
}
test("spotTrustedBody", () => assert.equal(spotTrustedBody(), false));

// pdd_spot: An abstract declaration is not a proof.
//@ ensures !\result
export function spotAbstractBody(): boolean {
  return gobraBodyEvidence(false, true, false, true, true, true, true, false);
}
test("spotAbstractBody", () => assert.equal(spotAbstractBody(), false));

// pdd_spot: An imported body is not locally proven.
//@ ensures !\result
export function spotImportedBody(): boolean {
  return gobraBodyEvidence(false, false, true, true, true, true, true, false);
}
test("spotImportedBody", () => assert.equal(spotImportedBody(), false));

// pdd_spot: A different task cannot establish this claim.
//@ ensures !\result
export function spotDifferentTask(): boolean {
  return gobraBodyEvidence(false, false, false, false, true, true, true, false);
}
test("spotDifferentTask", () => assert.equal(spotDifferentTask(), false));

// pdd_spot: A declaration alone is not a proof.
//@ ensures !\result
export function spotMissingBody(): boolean {
  return gobraBodyEvidence(false, false, false, true, false, true, true, false);
}
test("spotMissingBody", () => assert.equal(spotMissingBody(), false));

// pdd_spot: An unchecked failure cannot refute a claim.
//@ ensures !\result
export function spotUncheckedFailure(): boolean {
  return gobraBodyEvidence(false, false, false, true, true, false, false, true);
}
test("spotUncheckedFailure", () => assert.equal(spotUncheckedFailure(), false));

// pdd_spot: A failed check cannot establish a claim.
//@ ensures !\result
export function spotFailedProof(): boolean {
  return gobraBodyEvidence(false, false, false, true, true, true, false, false);
}
test("spotFailedProof", () => assert.equal(spotFailedProof(), false));

// pdd_spot: A successful check cannot refute a claim.
//@ ensures !\result
export function spotSuccessfulRefutation(): boolean {
  return gobraBodyEvidence(false, false, false, true, true, true, true, true);
}
test("spotSuccessfulRefutation", () => assert.equal(spotSuccessfulRefutation(), false));

// pdd_refute: foreign_failure
//@ skip
//@ ensures \result
export function refuteForeignFailure(): boolean {
  return gobraBodyEvidence(false, false, true, true, true, true, false, true);
}
