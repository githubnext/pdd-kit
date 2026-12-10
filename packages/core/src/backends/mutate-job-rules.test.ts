import { test } from "node:test";
import assert from "node:assert/strict";

import {
  spotExit125Unviable,
  spotExit137IsError,
  spotExitOneKills,
  spotExitZeroSurvives,
  spotNoRerunKilled,
  spotNoRerunWhenAlone,
  spotNoTakeAfterBudget,
  spotNoTakeAfterCancel,
  spotNoTakePastSurvivor,
  spotNotStopped,
  spotReportFullRun,
  spotReportStopsAfterSurvivor,
  spotReportStopsAtGap,
  spotRerunTimeout,
  spotSignalIsError,
  spotStopBudget,
  spotStopSample,
  spotStopSurvivor,
  spotTakesBeforeSurvivor,
  spotTimeoutFirst,
  spotWorkersAtLeastOne,
  spotWorkersJobs,
  spotWorkersLeft,
  type Outcome,
  type StopReason,
} from "./mutate-job-rules.ts";

// The spot functions sit in mutate-job-rules.ts. Each refuted spot below claims a wrong answer from a spot function's
// proved contract, and must not prove.

//@ declare-type Outcome = "killed" | "survived" | "unviable" | "timeout" | "error"
//@ declare-type StopReason = "" | "survivor" | "budget" | "sample"

// pdd_refute: exit_zero_kills
//@ skip
//@ ensures \result === "killed"
export function refuteExitZeroSurvives(): Outcome {
  return spotExitZeroSurvives();
}

// pdd_refute: exit_125_kills
//@ skip
//@ ensures \result === "killed"
export function refuteExit125Unviable(): Outcome {
  return spotExit125Unviable();
}

// pdd_refute: exit_137_kills
//@ skip
//@ ensures \result === "killed"
export function refuteExit137IsError(): Outcome {
  return spotExit137IsError();
}

// pdd_refute: abnormal_end_hides_timeout
//@ skip
//@ ensures \result === "error"
export function refuteTimeoutFirst(): Outcome {
  return spotTimeoutFirst();
}

// pdd_refute: alone_timeout_runs_again
//@ skip
//@ ensures \result === true
export function refuteNoRerunWhenAlone(): boolean {
  return spotNoRerunWhenAlone();
}

// pdd_refute: killed_runs_again
//@ skip
//@ ensures \result === true
export function refuteNoRerunKilled(): boolean {
  return spotNoRerunKilled();
}

// pdd_refute: cached_mutants_get_workers
//@ skip
//@ ensures \result === 5
export function refuteWorkersLeft(): number {
  return spotWorkersLeft();
}

// pdd_refute: cancelled_run_takes_another
//@ skip
//@ ensures \result === true
export function refuteNoTakeAfterCancel(): boolean {
  return spotNoTakeAfterCancel();
}

// pdd_refute: run_continues_past_survivor
//@ skip
//@ ensures \result === true
export function refuteNoTakePastSurvivor(): boolean {
  return spotNoTakePastSurvivor();
}

// pdd_refute: report_skips_a_gap
//@ skip
//@ ensures \result === 2
export function refuteReportStopsAtGap(): number {
  return spotReportStopsAtGap();
}

// pdd_refute: report_drops_the_survivor
//@ skip
//@ ensures \result === 1
export function refuteReportStopsAfterSurvivor(): number {
  return spotReportStopsAfterSurvivor();
}

// pdd_refute: budget_named_before_survivor
//@ skip
//@ ensures \result === "budget"
export function refuteStopSurvivor(): StopReason {
  return spotStopSurvivor();
}

test("spotExitZeroSurvives", () => assert.equal(spotExitZeroSurvives(), "survived"));
test("spotExit125Unviable", () => assert.equal(spotExit125Unviable(), "unviable"));
test("spotExitOneKills", () => assert.equal(spotExitOneKills(), "killed"));
test("spotSignalIsError", () => assert.equal(spotSignalIsError(), "error"));
test("spotExit137IsError", () => assert.equal(spotExit137IsError(), "error"));
test("spotTimeoutFirst", () => assert.equal(spotTimeoutFirst(), "timeout"));
test("spotRerunTimeout", () => assert.equal(spotRerunTimeout(), true));
test("spotNoRerunWhenAlone", () => assert.equal(spotNoRerunWhenAlone(), false));
test("spotNoRerunKilled", () => assert.equal(spotNoRerunKilled(), false));
test("spotWorkersLeft", () => assert.equal(spotWorkersLeft(), 3));
test("spotWorkersAtLeastOne", () => assert.equal(spotWorkersAtLeastOne(), 1));
test("spotWorkersJobs", () => assert.equal(spotWorkersJobs(), 2));
test("spotNoTakeAfterCancel", () => assert.equal(spotNoTakeAfterCancel(), false));
test("spotNoTakePastSurvivor", () => assert.equal(spotNoTakePastSurvivor(), false));
test("spotTakesBeforeSurvivor", () => assert.equal(spotTakesBeforeSurvivor(), true));
test("spotNoTakeAfterBudget", () => assert.equal(spotNoTakeAfterBudget(), false));
test("spotReportStopsAtGap", () => assert.equal(spotReportStopsAtGap(), 1));
test("spotReportStopsAfterSurvivor", () => assert.equal(spotReportStopsAfterSurvivor(), 2));
test("spotReportFullRun", () => assert.equal(spotReportFullRun(), 3));
test("spotStopSurvivor", () => assert.equal(spotStopSurvivor(), "survivor"));
test("spotStopBudget", () => assert.equal(spotStopBudget(), "budget"));
test("spotStopSample", () => assert.equal(spotStopSample(), "sample"));
test("spotNotStopped", () => assert.equal(spotNotStopped(), ""));
