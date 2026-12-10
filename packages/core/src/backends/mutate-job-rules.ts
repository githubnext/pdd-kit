/**
 * The decisions mutate's parallel run makes, as functions of plain values: what a mutant's check gave, how many workers
 * run, whether a worker takes the next mutant, which mutants run again alone, how many the report lists, and why a run
 * stopped short. `spec-quality-tools.ts` runs the checks, one per worker's tree, and asks these rules; the order of its
 * steps across workers is models/tla/SpecQualityJobs.
 */

/** How a mutant's check ended, as the report names it. */
export type Outcome = "killed" | "survived" | "unviable" | "timeout" | "error";

/**
 * The outcome of a check that `timedOut`, or ended `abnormally` (it couldn't start, or a signal ended it, so it has no
 * exit code), or else exited with `exit`.
 */
export function checkOutcome(timedOut: boolean, abnormally: boolean, exit: number): Outcome {
  // A mutant's outcome reads its check's end: its timeout, an abnormal end or an exit of 128 or more, then 0 as survived, 125 as unviable, and any other exit as killed
  //@ ensures timedOut ==> \result === "timeout"
  //@ ensures (!timedOut && (abnormally || exit >= 128)) ==> \result === "error"
  //@ ensures (!timedOut && !abnormally && exit < 128 && exit === 0) ==> \result === "survived"
  //@ ensures (!timedOut && !abnormally && exit < 128 && exit === 125) ==> \result === "unviable"
  //@ ensures (!timedOut && !abnormally && exit < 128 && exit !== 0 && exit !== 125) ==> \result === "killed"
  if (timedOut) return "timeout";
  if (abnormally || exit >= 128) return "error";
  if (exit === 0) return "survived";
  if (exit === 125) return "unviable";
  return "killed";
}

/** Whether `outcome` is one a check gives the same way however many run beside it: killed, survived or unviable. */
export function settledOutcome(outcome: Outcome): boolean {
  // Note: a settled outcome is the cache's and the rerun's dividing line.
  //@ ensures \result <==> (outcome === "killed" || outcome === "survived" || outcome === "unviable")
  return outcome === "killed" || outcome === "survived" || outcome === "unviable";
}

/** Whether a mutant whose check gave `outcome` beside others runs again alone, when `workers` ran at once. */
export function rerunsAlone(workers: number, outcome: Outcome): boolean {
  // A mutant runs again alone only when other checks ran beside it and its outcome isn't settled: it timed out or ended abnormally
  //@ ensures \result <==> (workers > 1 && (outcome === "timeout" || outcome === "error"))
  return workers > 1 && !settledOutcome(outcome);
}

/** How many workers run `tried` mutants when `jobs` may run at once and `reused` outcomes come from the cache. */
export function workerCount(jobs: number, tried: number, reused: number): number {
  // Mutate runs at least one worker, never more than the jobs asked for, and never more than the mutants left to run
  //@ ensures \result >= 1
  //@ ensures \result === 1 || (\result <= jobs && \result <= tried - reused)
  //@ ensures \result === jobs || \result === tried - reused || \result === 1
  const left = tried - reused;
  const most = jobs < left ? jobs : left;
  return most > 1 ? most : 1;
}

/**
 * Whether a worker takes the mutant at `position` of the `tried` ones: none past an iteration run's first survivor
 * (`stopAt`, when `stopping`), none once the budget ran out (`timeUp`) or the caller cancelled the run (`cancelled`).
 */
export function takesNext(position: number, tried: number, stopping: boolean, stopAt: number, timeUp: boolean, cancelled: boolean): boolean {
  // A worker takes a mutant only while one is left, before an iteration run's first survivor, within the budget and before the run is cancelled
  //@ ensures \result <==> (position < tried && (!stopping || position < stopAt) && !timeUp && !cancelled)
  return position < tried && (!stopping || position < stopAt) && !timeUp && !cancelled;
}

/**
 * How many mutants the report lists: the run's first ones that have an outcome, in the order tried, up to the first that
 * has none, and in an iteration run up to its first survivor, which it lists.
 */
export function reportedLength(outcomes: Outcome[], has: boolean[], iterating: boolean): number {
  //@ type k nat
  //@ requires has.length === outcomes.length
  // The report lists the mutants in the order tried, each with an outcome, up to the first without one, and in an iteration run no mutant past its first survivor
  //@ ensures \result >= 0 && \result <= has.length
  //@ ensures forall(j: nat, j < \result ==> has[j])
  //@ ensures \result === has.length || !has[\result] || (iterating && \result > 0 && outcomes[\result - 1] === "survived")
  //@ ensures iterating ==> forall(j: nat, j + 1 < \result ==> outcomes[j] !== "survived")
  let k = 0;
  let stop = false;
  while (!stop && k < has.length && has[k]!) {
    //@ invariant k <= has.length
    //@ invariant forall(j: nat, j < k ==> has[j])
    //@ invariant !stop ==> (iterating ==> forall(j: nat, j < k ==> outcomes[j] !== "survived"))
    //@ invariant stop ==> (iterating && k > 0 && outcomes[k - 1] === "survived" && forall(j: nat, j + 1 < k ==> outcomes[j] !== "survived"))
    //@ decreases has.length - k
    if (iterating && outcomes[k]! === "survived") stop = true;
    k = k + 1;
  }
  return k;
}

/** Why a run stopped short of its plan, or "" when it didn't. */
export type StopReason = "" | "survivor" | "budget" | "sample";

/**
 * Why a run reported fewer mutants than it planned: its first survivor, its budget, or its sample's size; "" when it
 * reported them all.
 */
export function stoppedReason(reported: number, planned: number, survivors: number, budgetOut: boolean): StopReason {
  // A run is partial exactly when it reports fewer mutants than it planned, and then it names why: a survivor first, then its budget, else its sample
  //@ ensures reported >= planned ==> \result === ""
  //@ ensures (reported < planned && survivors > 0) ==> \result === "survivor"
  //@ ensures (reported < planned && survivors <= 0 && budgetOut) ==> \result === "budget"
  //@ ensures (reported < planned && survivors <= 0 && !budgetOut) ==> \result === "sample"
  if (reported >= planned) return "";
  if (survivors > 0) return "survivor";
  if (budgetOut) return "budget";
  return "sample";
}

// The spot functions: exact answers, each proved from the contracts above alone, and each run by mutate-job-rules.test.ts.

// pdd_spot: a check that exits 0 lets its mutant survive.
//@ ensures \result === "survived"
export function spotExitZeroSurvives(): Outcome {
  return checkOutcome(false, false, 0);
}

// pdd_spot: a check that exits 125 couldn't judge its mutant.
//@ ensures \result === "unviable"
export function spotExit125Unviable(): Outcome {
  return checkOutcome(false, false, 125);
}

// pdd_spot: a check that exits 1 kills its mutant.
//@ ensures \result === "killed"
export function spotExitOneKills(): Outcome {
  return checkOutcome(false, false, 1);
}

// pdd_spot: a check a signal ended, with no exit code, ended abnormally.
//@ ensures \result === "error"
export function spotSignalIsError(): Outcome {
  return checkOutcome(false, true, 0);
}

// pdd_spot: a check that exits 137, as a killed shell's child does, ended abnormally.
//@ ensures \result === "error"
export function spotExit137IsError(): Outcome {
  return checkOutcome(false, false, 137);
}

// pdd_spot: a check that timed out timed out, whatever else ended it.
//@ ensures \result === "timeout"
export function spotTimeoutFirst(): Outcome {
  return checkOutcome(true, true, 1);
}

// pdd_spot: beside other checks, a timed-out mutant runs again alone.
//@ ensures \result === true
export function spotRerunTimeout(): boolean {
  return rerunsAlone(4, "timeout");
}

// pdd_spot: a mutant that timed out running alone isn't run again.
//@ ensures \result === false
export function spotNoRerunWhenAlone(): boolean {
  return rerunsAlone(1, "timeout");
}

// pdd_spot: a killed mutant isn't run again.
//@ ensures \result === false
export function spotNoRerunKilled(): boolean {
  return rerunsAlone(4, "killed");
}

// pdd_spot: eight jobs for five mutants, two of them cached, run three workers.
//@ ensures \result === 3
export function spotWorkersLeft(): number {
  return workerCount(8, 5, 2);
}

// pdd_spot: with every mutant cached, one worker still runs.
//@ ensures \result === 1
export function spotWorkersAtLeastOne(): number {
  return workerCount(4, 3, 3);
}

// pdd_spot: two jobs for ten mutants run two workers.
//@ ensures \result === 2
export function spotWorkersJobs(): number {
  return workerCount(2, 10, 0);
}

// pdd_spot: after the caller cancels, a worker takes no mutant.
//@ ensures \result === false
export function spotNoTakeAfterCancel(): boolean {
  return takesNext(0, 5, false, 0, false, true);
}

// pdd_spot: no worker takes a mutant past an iteration run's first survivor.
//@ ensures \result === false
export function spotNoTakePastSurvivor(): boolean {
  return takesNext(3, 5, true, 2, false, false);
}

// pdd_spot: a worker takes a mutant before the first survivor.
//@ ensures \result === true
export function spotTakesBeforeSurvivor(): boolean {
  return takesNext(1, 5, true, 2, false, false);
}

// pdd_spot: no worker takes a mutant once the budget ran out.
//@ ensures \result === false
export function spotNoTakeAfterBudget(): boolean {
  return takesNext(1, 5, false, 0, true, false);
}

// pdd_spot: the report stops at the first mutant with no outcome.
//@ ensures \result === 1
export function spotReportStopsAtGap(): number {
  return reportedLength(["killed", "killed", "killed"], [true, false, true], false);
}

// pdd_spot: an iteration run's report ends with its first survivor.
//@ ensures \result === 2
export function spotReportStopsAfterSurvivor(): number {
  return reportedLength(["killed", "survived", "killed"], [true, true, true], true);
}

// pdd_spot: a full run reports past a survivor.
//@ ensures \result === 3
export function spotReportFullRun(): number {
  return reportedLength(["killed", "survived", "killed"], [true, true, true], false);
}

// pdd_spot: a partial run with a survivor stopped at it, even with its budget spent.
//@ ensures \result === "survivor"
export function spotStopSurvivor(): StopReason {
  return stoppedReason(2, 5, 1, true);
}

// pdd_spot: a partial run with no survivor and its budget spent stopped for the budget.
//@ ensures \result === "budget"
export function spotStopBudget(): StopReason {
  return stoppedReason(2, 5, 0, true);
}

// pdd_spot: a partial run with no survivor and budget left stopped at its sample's size.
//@ ensures \result === "sample"
export function spotStopSample(): StopReason {
  return stoppedReason(2, 5, 0, false);
}

// pdd_spot: a run that reports every mutant it planned didn't stop.
//@ ensures \result === ""
export function spotNotStopped(): StopReason {
  return stoppedReason(5, 5, 1, true);
}
