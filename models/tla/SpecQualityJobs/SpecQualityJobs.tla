--------------------------- MODULE SpecQualityJobs ---------------------------
(***************************************************************************)
(* How `pdd-kit tool <backend> mutate` runs a run's mutants: the parallel   *)
(* phase in spec-quality-tools.ts, its alone-reruns, and its report, step   *)
(* by step. Workers 1..W share one cursor (`next++`); worker w checks each  *)
(* mutant it takes in its own tree, tree-w: it refreshes the tree and      *)
(* writes the mutant (Prepare), runs the check (Spawn), and the check ends *)
(* with an outcome (End) or, once its stop signal fired, is killed and ends *)
(* with none (Killed). An iteration run's first survivor stops every later  *)
(* mutant, the budget's timer stops every running one, and the caller's    *)
(* cancel fails the run. The decisions are the proved rules of             *)
(* mutate-job-rules.ts, restated here: CheckTakes is takesNext, Reruns is  *)
(* rerunsAlone and ReportedLength is reportedLength.                       *)
(***************************************************************************)
EXTENDS Naturals, Sequences, FiniteSets

CONSTANTS
    W,          \* how many workers run (workerCount's answer)
    N,          \* how many mutants the run tries
    Cached,     \* the positions whose outcome an iteration run reuses from the cache
    CachedOutcome, \* their settled outcomes
    Iterating,  \* --sample or --budget: the run stops at its first survivor
    Budgeted    \* --budget: a timer stops the run

Workers == 1..W
Positions == 0..(N - 1)
Outcomes == {"killed", "survived", "unviable", "timeout", "error"}
Settled == {"killed", "survived", "unviable"}
None == "none"
Infinity == N + W + 1   \* stopAt before any survivor: past every position the cursor reaches

VARIABLES
    next,       \* the shared cursor: the position the next worker to ask takes
    wst,        \* each worker: "idle" (asking), "prep" (refreshing its tree, writing the mutant), "running" (its check runs), "done"
    wpos,       \* the position each worker works on
    stop,       \* each worker's own stop signal: an iteration run's survivor before its mutant
    results,    \* each position's outcome, or None
    stopAt,     \* an iteration run's first survivor, or Infinity
    timeUp,     \* the budget ran out
    cancelled,  \* the caller cancelled
    phase,      \* "parallel", "rerun", "report", "done" (report written) or "failed" (the run rejected)
    rerunList,  \* the reported positions, as the alone-rerun loop took them
    rerunI,     \* where that loop is
    started,    \* every position a worker began to prepare, in the parallel phase
    treeWork,   \* each tree: whether a check or a refresh is working in it
    report      \* the report's outcomes, in order, once written

vars == <<next, wst, wpos, stop, results, stopAt, timeUp, cancelled, phase, rerunList, rerunI, started, treeWork, report>>

\* takesNext: a worker takes a mutant only while one is left, before an iteration run's first survivor, within the
\* budget and before the run is cancelled.
CheckTakes(p) == p < N /\ p < stopAt /\ ~timeUp /\ ~cancelled

\* rerunsAlone
Reruns(o) == W > 1 /\ o \notin Settled

\* reportedLength: the longest prefix of positions with outcomes, ending at an iteration run's first survivor.
RECURSIVE Prefix(_, _)
Prefix(r, k) ==
    IF k >= N \/ r[k] = None THEN k
    ELSE IF Iterating /\ r[k] = "survived" THEN k + 1
    ELSE Prefix(r, k + 1)
ReportedLength(r) == Prefix(r, 0)

\* Recording an outcome; an iteration run's survivor before stopAt moves it there and stops the workers past it.
Record(p, o) ==
    /\ results' = [results EXCEPT ![p] = o]
    /\ IF Iterating /\ o = "survived" /\ p < stopAt
          THEN /\ stopAt' = p
               /\ stop' = [w \in Workers |-> stop[w] \/ (wst[w] \in {"prep", "running"} /\ wpos[w] > p)]
          ELSE UNCHANGED <<stopAt, stop>>

Init ==
    /\ next = 0
    /\ wst = [w \in Workers |-> "idle"]
    /\ wpos = [w \in Workers |-> 0]
    /\ stop = [w \in Workers |-> FALSE]
    /\ results = [p \in Positions |-> None]
    /\ stopAt = Infinity
    /\ timeUp = FALSE
    /\ cancelled = FALSE
    /\ phase = "parallel"
    /\ rerunList = <<>>
    /\ rerunI = 1
    /\ started = {}
    /\ treeWork = [w \in Workers |-> FALSE]
    /\ report = <<>>

\* A worker asks for a mutant: it takes the cursor's position and moves the cursor on; a cached one is recorded at once,
\* one it can't take ends its loop.
Take(w) ==
    /\ wst[w] = "idle" /\ phase \in {"parallel", "failed"}
    /\ next' = next + 1
    /\ IF ~CheckTakes(next)
          THEN /\ wst' = [wst EXCEPT ![w] = "done"]
               /\ UNCHANGED <<wpos, stop, results, stopAt, started, treeWork>>
          ELSE IF next \in Cached
               THEN /\ Record(next, CachedOutcome[next])
                    /\ UNCHANGED <<wst, wpos, started, treeWork>>
               ELSE /\ wst' = [wst EXCEPT ![w] = "prep"]
                    /\ wpos' = [wpos EXCEPT ![w] = next]
                    /\ stop' = [stop EXCEPT ![w] = FALSE]
                    /\ started' = started \cup {next}
                    /\ treeWork' = [treeWork EXCEPT ![w] = TRUE]
                    /\ UNCHANGED <<results, stopAt>>
    /\ UNCHANGED <<timeUp, cancelled, phase, rerunList, rerunI, report>>

\* The tree is fresh and the mutant written; the check starts unless a signal already fired: the caller's cancel makes
\* runProcess throw and the run reject, a stop or the budget ends the mutant with no outcome.
Spawn(w) ==
    /\ wst[w] = "prep"
    /\ IF cancelled
          THEN /\ wst' = [wst EXCEPT ![w] = "done"]
               /\ treeWork' = [treeWork EXCEPT ![w] = FALSE]
               /\ phase' = IF phase = "done" THEN "done" ELSE "failed"
          ELSE IF stop[w] \/ timeUp
               THEN /\ wst' = [wst EXCEPT ![w] = "idle"]
                    /\ treeWork' = [treeWork EXCEPT ![w] = FALSE]
                    /\ UNCHANGED phase
               ELSE /\ wst' = [wst EXCEPT ![w] = "running"]
                    /\ UNCHANGED <<treeWork, phase>>
    /\ UNCHANGED <<next, wpos, stop, results, stopAt, timeUp, cancelled, rerunList, rerunI, started, report>>

\* The check ends on its own, before any signal for it fired: its outcome is recorded.
End(w, o) ==
    /\ wst[w] = "running" /\ ~stop[w] /\ ~timeUp /\ ~cancelled
    /\ Record(wpos[w], o)
    /\ wst' = [wst EXCEPT ![w] = "idle"]
    /\ treeWork' = [treeWork EXCEPT ![w] = FALSE]
    /\ UNCHANGED <<next, wpos, timeUp, cancelled, phase, rerunList, rerunI, started, report>>

\* A signal fired: runProcess kills the check's process group and settles only once its leader has exited. A stop or
\* the budget ends the mutant with no outcome; the caller's cancel rejects, and the run with it.
Killed(w) ==
    /\ wst[w] = "running" /\ (stop[w] \/ timeUp \/ cancelled)
    /\ treeWork' = [treeWork EXCEPT ![w] = FALSE]
    /\ IF cancelled
          THEN /\ wst' = [wst EXCEPT ![w] = "done"]
               /\ phase' = IF phase = "done" THEN "done" ELSE "failed"
          ELSE /\ wst' = [wst EXCEPT ![w] = "idle"]
               /\ UNCHANGED phase
    /\ UNCHANGED <<next, wpos, stop, results, stopAt, timeUp, cancelled, rerunList, rerunI, started, report>>

Budget == Budgeted /\ ~timeUp /\ phase \notin {"done", "failed"} /\ timeUp' = TRUE /\ UNCHANGED <<next, wst, wpos, stop, results, stopAt, cancelled, phase, rerunList, rerunI, started, treeWork, report>>

Cancel == ~cancelled /\ phase \notin {"done", "failed"} /\ cancelled' = TRUE /\ UNCHANGED <<next, wst, wpos, stop, results, stopAt, timeUp, phase, rerunList, rerunI, started, treeWork, report>>

\* Every worker's loop ended: Promise.all resolves, and the alone-reruns take the reported positions.
AllDone ==
    /\ phase = "parallel" /\ \A w \in Workers : wst[w] = "done"
    /\ phase' = IF W > 1 THEN "rerun" ELSE "report"
    /\ rerunList' = [i \in 1..ReportedLength(results) |-> i - 1]
    /\ rerunI' = 1
    /\ UNCHANGED <<next, wst, wpos, stop, results, stopAt, timeUp, cancelled, started, treeWork, report>>

\* One step of the alone-rerun loop, in worker 1's tree: past stopAt it ends; a settled outcome is skipped; with the
\* budget spent the mutant loses its outcome and the loop ends; else the mutant runs alone and its new outcome is recorded.
RerunStep ==
    /\ phase = "rerun" /\ ~cancelled
    /\ IF rerunI > Len(rerunList) \/ rerunList[rerunI] > stopAt
          THEN /\ phase' = "report" /\ UNCHANGED <<results, stopAt, stop, rerunI>>
          ELSE LET p == rerunList[rerunI] IN
               IF ~Reruns(results[p])
                  THEN /\ rerunI' = rerunI + 1 /\ UNCHANGED <<results, stopAt, stop, phase>>
               ELSE IF timeUp
                  THEN /\ results' = [results EXCEPT ![p] = None] /\ phase' = "report" /\ UNCHANGED <<stopAt, stop, rerunI>>
               ELSE \E o \in Outcomes : Record(p, o) /\ rerunI' = rerunI + 1 /\ UNCHANGED phase
    /\ UNCHANGED <<next, wst, wpos, timeUp, cancelled, rerunList, started, treeWork, report>>

\* A rerun the budget stops while it runs ends with no outcome, and the loop with it.
RerunCut ==
    /\ phase = "rerun" /\ ~cancelled /\ timeUp /\ rerunI <= Len(rerunList)
    /\ LET p == rerunList[rerunI] IN Reruns(results[p]) /\ p <= stopAt /\ results' = [results EXCEPT ![p] = None]
    /\ phase' = "report"
    /\ UNCHANGED <<next, wst, wpos, stop, stopAt, timeUp, cancelled, rerunList, rerunI, started, treeWork, report>>

\* The caller cancels during the reruns: the rerun's runProcess rejects, and the run with it.
RerunCancelled ==
    /\ phase = "rerun" /\ cancelled
    /\ phase' = "failed"
    /\ UNCHANGED <<next, wst, wpos, stop, results, stopAt, timeUp, cancelled, rerunList, rerunI, started, treeWork, report>>

\* The report: the reported prefix's outcomes, in order.
Report ==
    /\ phase = "report"
    /\ report' = [i \in 1..ReportedLength(results) |-> results[i - 1]]
    /\ phase' = "done"
    /\ UNCHANGED <<next, wst, wpos, stop, results, stopAt, timeUp, cancelled, rerunList, rerunI, started, treeWork>>

Next ==
    \/ \E w \in Workers : Take(w) \/ Spawn(w) \/ Killed(w) \/ \E o \in Outcomes : End(w, o)
    \/ Budget \/ Cancel \/ AllDone \/ RerunStep \/ RerunCut \/ RerunCancelled \/ Report

Fairness ==
    /\ \A w \in Workers : WF_vars(Take(w)) /\ WF_vars(Spawn(w)) /\ WF_vars(Killed(w)) /\ WF_vars(\E o \in Outcomes : End(w, o))
    /\ WF_vars(AllDone) /\ WF_vars(RerunStep) /\ WF_vars(RerunCancelled) /\ WF_vars(Report)

Spec == Init /\ [][Next]_vars /\ Fairness
=============================================================================
