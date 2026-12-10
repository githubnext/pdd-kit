--------------------------- MODULE SpecQualityJobsSpec ---------------------------
(***************************************************************************)
(* What mutate's parallel run must guarantee, stated over the variables of *)
(* SpecQualityJobs. Its words:                                             *)
(* - a tree "works" while its worker refreshes it, writes a mutant in it,  *)
(*   or runs a check in it (treeWork);                                     *)
(* - a mutant "starts" when a worker takes it to prepare (wst becomes      *)
(*   "prep"); a cached one never starts;                                   *)
(* - the run "fails" when its promise rejects (phase "failed"), and        *)
(*   "reports" when it writes its report (phase "done").                   *)
(***************************************************************************)
EXTENDS Naturals, Sequences

CONSTANTS W, N, Cached, CachedOutcome, Iterating, Budgeted

VARIABLES next, wst, wpos, stop, results, stopAt, timeUp, cancelled, phase, rerunList, rerunI, started, treeWork, report

vars == <<next, wst, wpos, stop, results, stopAt, timeUp, cancelled, phase, rerunList, rerunI, started, treeWork, report>>

Workers == 1..W
Positions == 0..(N - 1)
Settled == {"killed", "survived", "unviable"}

Starts(w) == wst[w] # "prep" /\ wst'[w] = "prep"

\* A worker refreshes its tree for a mutant only once the check it ran there before has ended, and no worker works in another's tree, so no two checks ever share a tree
TreeFreeBeforeRefresh ==
    /\ \A w \in Workers : wst[w] \in {"idle", "done"} => ~treeWork[w]
    /\ phase \in {"rerun", "report", "done"} => \A w \in Workers : wst[w] = "done" /\ ~treeWork[w]

\* Each mutant starts at most once in the parallel run, and none starts past an iteration run's first survivor, after the budget ran out or after the caller cancelled
StartsOnceWithinLimits ==
    [][\A w \in Workers : Starts(w) => /\ wpos'[w] \notin started
                                      /\ wpos'[w] < stopAt /\ ~timeUp /\ ~cancelled]_vars

\* A recorded outcome changes only when the mutant runs again alone after the parallel run, and only from a timeout or an abnormal end
OutcomesKeptButUnsettled ==
    [][\A p \in Positions : (results[p] # "none" /\ results'[p] # results[p]) =>
          /\ phase = "rerun" /\ W > 1 /\ results[p] \notin Settled]_vars

\* The report lists the mutants in the order tried, each with its outcome, and in an iteration run none past its first survivor
ReportIsOrderedPrefix ==
    phase = "done" =>
        /\ Len(report) <= N
        /\ \A i \in 1..Len(report) : report[i] # "none" /\ report[i] = results[i - 1]
        /\ Iterating => \A i \in 1..(Len(report) - 1) : report[i] # "survived"

\* A run the caller cancelled before its report never writes one
CancelledRunWritesNoReport == phase = "failed" => report = <<>>

\* Every run ends, by writing its report or failing, and a failed run leaves no worker working in a tree
RunEnds ==
    /\ <>(phase \in {"done", "failed"})
    /\ phase = "failed" ~> \A w \in Workers : wst[w] = "done" /\ ~treeWork[w]
=============================================================================
