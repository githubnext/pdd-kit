--------------------------- MODULE MCSpecQualityJobs ---------------------------
EXTENDS SpecQualityJobs

MCCachedOutcome == [p \in Cached |-> "killed"]

TypeOK ==
    /\ next \in 0..(N + W + 1)
    /\ wst \in [Workers -> {"idle", "prep", "running", "done"}]
    /\ wpos \in [Workers -> Positions \cup {0}]
    /\ stop \in [Workers -> BOOLEAN]
    /\ results \in [Positions -> Outcomes \cup {None}]
    /\ stopAt \in Positions \cup {Infinity}
    /\ timeUp \in BOOLEAN /\ cancelled \in BOOLEAN
    /\ phase \in {"parallel", "rerun", "report", "done", "failed"}
    /\ started \subseteq Positions
    /\ treeWork \in [Workers -> BOOLEAN]

Intended == INSTANCE SpecQualityJobsSpec

TreeFreeBeforeRefresh == Intended!TreeFreeBeforeRefresh
StartsOnceWithinLimits == Intended!StartsOnceWithinLimits
OutcomesKeptButUnsettled == Intended!OutcomesKeptButUnsettled
ReportIsOrderedPrefix == Intended!ReportIsOrderedPrefix
CancelledRunWritesNoReport == Intended!CancelledRunWritesNoReport
RunEnds == Intended!RunEnds
=============================================================================
