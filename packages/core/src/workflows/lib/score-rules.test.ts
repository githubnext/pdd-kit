import { test } from "node:test";
import assert from "node:assert/strict";
import { claimsTooMany, countProblem, fullRunProblem, gateStatus, mutantsWanted, requiredRuns, scoredMutants, settledStatus, standing, type CountProblem, type GateStatus, type Phase, type Relation, type Standing, type Stop } from "./score-rules.ts";

// pdd_spot: a full run of 20 mutants where 2 timed out, exactly a tenth, is one the gate reads.
//@ ensures \result === ""
export function spotTenthTimedOutIsFull(): string {
  const stopped: Stop = "sample";
  return fullRunProblem(false, false, stopped, 20, 20, 0, 0, 2, 20);
}
test("spotTenthTimedOutIsFull", () => assert.equal(spotTenthTimedOutIsFull(), ""));

// pdd_spot: 3 of 20 mutants timed out, more than a tenth, so the run is refused with the timeout advice.
//@ ensures \result === "too many timeouts: 3 of its 20 mutants timed out, more than a tenth; raise the per-mutant timeout (--timeout) and run mutate again"
export function spotTooManyTimeoutsRefused(): string {
  const stopped: Stop = "sample";
  return fullRunProblem(false, false, stopped, 20, 20, 0, 0, 3, 20);
}
test("spotTooManyTimeoutsRefused", () => assert.equal(spotTooManyTimeoutsRefused(), "too many timeouts: 3 of its 20 mutants timed out, more than a tenth; raise the per-mutant timeout (--timeout) and run mutate again"));

// pdd_spot: a run that stopped at its first survivor, 5 mutants into 20, is partial and says why.
//@ ensures \result === "it is partial: it stopped at its first survivor, after 5 of 20 mutants; run mutate again without --sample or --budget"
export function spotStoppedAtSurvivorIsPartial(): string {
  const stopped: Stop = "survivor";
  return fullRunProblem(true, true, stopped, 5, 20, 0, 0, 0, 5);
}
test("spotStoppedAtSurvivorIsPartial", () => assert.equal(spotStoppedAtSurvivorIsPartial(), "it is partial: it stopped at its first survivor, after 5 of 20 mutants; run mutate again without --sample or --budget"));

// pdd_spot: a run that reused 4 outcomes from a cache is refused, even with every mutant run.
//@ ensures \result === "it reused 4 outcomes from a cache, which only an iteration run reads; run mutate again without --sample or --budget"
export function spotCachedRunRefused(): string {
  const stopped: Stop = "sample";
  return fullRunProblem(false, false, stopped, 20, 20, 4, 0, 0, 20);
}
test("spotCachedRunRefused", () => assert.equal(spotCachedRunRefused(), "it reused 4 outcomes from a cache, which only an iteration run reads; run mutate again without --sample or --budget"));

// pdd_spot: a run with one mutant that ended abnormally is refused.
//@ ensures \result === "1 of its mutants ended abnormally even run alone (a signal, or an exit status of 128 or more); make the check exit 1 to 127 when it fails, then run mutate again"
export function spotAbnormalEndRefused(): string {
  const stopped: Stop = "sample";
  return fullRunProblem(false, false, stopped, 20, 20, 0, 1, 0, 20);
}
test("spotAbnormalEndRefused", () => assert.equal(spotAbnormalEndRefused(), "1 of its mutants ended abnormally even run alone (a signal, or an exit status of 128 or more); make the check exit 1 to 127 when it fails, then run mutate again"));

// pdd_spot: planning an in-place unit needs spec mutants only, and no differential run.
//@ ensures \result === true
export function spotPlanInPlaceNeedsSpecOnly(): boolean {
  const phase: Phase = "plan";
  const relation: Relation = "in-place";
  const runs = requiredRuns(phase, relation);
  return runs.spec && !runs.model && !runs.code && !runs.differential;
}
test("spotPlanInPlaceNeedsSpecOnly", () => assert.equal(spotPlanInPlaceNeedsSpecOnly(), true));

// pdd_spot: planning a modelled unit needs spec and model mutants and a differential run.
//@ ensures \result === true
export function spotPlanModelNeedsSpecModelAndDifferential(): boolean {
  const phase: Phase = "plan";
  const relation: Relation = "model";
  const runs = requiredRuns(phase, relation);
  return runs.spec && runs.model && !runs.code && runs.differential;
}
test("spotPlanModelNeedsSpecModelAndDifferential", () => assert.equal(spotPlanModelNeedsSpecModelAndDifferential(), true));

// pdd_spot: after proving an extraction, the code is mutated and the differential run is still needed.
//@ ensures \result === true
export function spotProveExtractionNeedsCodeAndDifferential(): boolean {
  const phase: Phase = "prove";
  const relation: Relation = "extraction";
  const runs = requiredRuns(phase, relation);
  return !runs.spec && !runs.model && runs.code && runs.differential;
}
test("spotProveExtractionNeedsCodeAndDifferential", () => assert.equal(spotProveExtractionNeedsCodeAndDifferential(), true));

// pdd_spot: a trusted boundary needs no run at all.
//@ ensures \result === true
export function spotTrustedBoundaryNeedsNothing(): boolean {
  const phase: Phase = "prove";
  const relation: Relation = "none";
  const runs = requiredRuns(phase, relation);
  return !runs.spec && !runs.model && !runs.code && !runs.differential;
}
test("spotTrustedBoundaryNeedsNothing", () => assert.equal(spotTrustedBoundaryNeedsNothing(), true));

// pdd_spot: of 22 mutants with 2 unviable and 2 confirmed equivalent, 18 count toward the score.
//@ ensures \result === 18
export function spotScoreCountsJudgedNonEquivalents(): number {
  return scoredMutants(22, 2, 2);
}
test("spotScoreCountsJudgedNonEquivalents", () => assert.equal(spotScoreCountsJudgedNonEquivalents(), 18));

// pdd_spot: 4 of 20 claimed equivalent is a fifth, which the bar allows; 5 of 20 is more and is refused.
//@ ensures \result === true
export function spotFifthOfClaimsAllowed(): boolean {
  return !claimsTooMany(4, 20) && claimsTooMany(5, 20);
}
test("spotFifthOfClaimsAllowed", () => assert.equal(spotFifthOfClaimsAllowed(), true));

// pdd_spot: a code run over 12 sites with 2 unviable wants every one of the 10 judgeable sites, under the minimum of 20.
//@ ensures \result === 10
export function spotWantsEveryJudgeableSite(): number {
  return mutantsWanted(20, 12, 2);
}
test("spotWantsEveryJudgeableSite", () => assert.equal(spotWantsEveryJudgeableSite(), 10));

// pdd_spot: 6 of 10 mutants unviable is more than half, so the kind is refused before its count is checked.
//@ ensures \result === "too-many-unviable"
export function spotMostlyUnviableRefused(): CountProblem {
  return countProblem(20, 10, 4, 6, 10);
}
test("spotMostlyUnviableRefused", () => assert.equal(spotMostlyUnviableRefused(), "too-many-unviable"));

// pdd_spot: 9 judged of the 10 wanted is too few.
//@ ensures \result === "too-few"
export function spotOneShortIsTooFew(): CountProblem {
  return countProblem(20, 10, 9, 1, 10);
}
test("spotOneShortIsTooFew", () => assert.equal(spotOneShortIsTooFew(), "too-few"));

// pdd_spot: a claimed survivor with no review decision waits as pending.
//@ ensures \result === "pending"
export function spotUndecidedClaimPends(): Standing {
  return standing(settledStatus(true, 0, true));
}
test("spotUndecidedClaimPends", () => assert.equal(spotUndecidedClaimPends(), "pending"));

// pdd_spot: a claimed survivor whose two decisions don't all confirm it is a gap.
//@ ensures \result === "gap"
export function spotRejectedClaimIsGap(): Standing {
  return standing(settledStatus(true, 2, false));
}
test("spotRejectedClaimIsGap", () => assert.equal(spotRejectedClaimIsGap(), "gap"));

// pdd_spot: a claimed survivor every decision confirms no longer counts.
//@ ensures \result === "cleared"
export function spotConfirmedClaimClears(): Standing {
  return standing(settledStatus(true, 1, true));
}
test("spotConfirmedClaimClears", () => assert.equal(spotConfirmedClaimClears(), "cleared"));

// pdd_spot: a survivor nobody claimed is a gap, whatever the reviews say.
//@ ensures \result === "gap"
export function spotUnclaimedSurvivorIsGap(): Standing {
  return standing(settledStatus(false, 3, true));
}
test("spotUnclaimedSurvivorIsGap", () => assert.equal(spotUnclaimedSurvivorIsGap(), "gap"));

// pdd_spot: with nothing open the gate passes, one pending claim holds it for review, and one problem fails it.
//@ ensures \result === true
export function spotGateStatuses(): boolean {
  return gateStatus(0, 0, 0) === "pass" && gateStatus(0, 0, 1) === "pending-review" && gateStatus(0, 1, 1) === "fail";
}
test("spotGateStatuses", () => assert.equal(spotGateStatuses(), true));

// pdd_refute: three_of_twenty_timeouts_pass
//@ skip
//@ ensures \result === ""
export function refuteThreeOfTwentyTimeoutsPass(): string {
  const stopped: Stop = "sample";
  return fullRunProblem(false, false, stopped, 20, 20, 0, 0, 3, 20);
}

// pdd_refute: cached_run_passes
//@ skip
//@ ensures \result === ""
export function refuteCachedRunPasses(): string {
  const stopped: Stop = "sample";
  return fullRunProblem(false, false, stopped, 20, 20, 1, 0, 0, 20);
}

// pdd_refute: unfinished_run_passes
//@ skip
//@ ensures \result === ""
export function refuteUnfinishedRunPasses(): string {
  const stopped: Stop = "sample";
  return fullRunProblem(false, false, stopped, 19, 20, 0, 0, 0, 19);
}

// pdd_refute: proving_extraction_mutates_the_model
//@ skip
//@ ensures \result === true
export function refuteProvingExtractionMutatesTheModel(): boolean {
  const phase: Phase = "prove";
  const relation: Relation = "extraction";
  const runs = requiredRuns(phase, relation);
  return runs.model;
}

// pdd_refute: planning_in_place_needs_a_differential
//@ skip
//@ ensures \result === true
export function refutePlanningInPlaceNeedsADifferential(): boolean {
  const phase: Phase = "plan";
  const relation: Relation = "in-place";
  return requiredRuns(phase, relation).differential;
}

// pdd_refute: unconfirmed_survivor_leaves_the_score
//@ skip
//@ ensures \result === 18
export function refuteUnconfirmedSurvivorLeavesTheScore(): number {
  return scoredMutants(20, 0, 0);
}

// pdd_refute: a_fifth_of_claims_is_too_many
//@ skip
//@ ensures \result === true
export function refuteAFifthOfClaimsIsTooMany(): boolean {
  return claimsTooMany(4, 20);
}

// pdd_refute: undecided_claim_clears
//@ skip
//@ ensures \result === "cleared"
export function refuteUndecidedClaimClears(): Standing {
  return standing(settledStatus(true, 0, true));
}

// pdd_refute: gate_passes_with_a_pending_claim
//@ skip
//@ ensures \result === "pass"
export function refuteGatePassesWithAPendingClaim(): GateStatus {
  return gateStatus(0, 0, 1);
}

// pdd_refute: mostly_unviable_kind_passes
//@ skip
//@ ensures \result === "none"
export function refuteMostlyUnviableKindPasses(): CountProblem {
  return countProblem(20, 10, 4, 6, 4);
}
