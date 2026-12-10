--------------------------- MODULE InstallLockSpots ---------------------------
(***************************************************************************)
(* SPOTs: what an install that returns has, and stories the model must     *)
(* allow. Each Spot* invariant must hold. Each Refuted* invariant is a      *)
(* claim the intent rejects, and TLC must give a counterexample for it:     *)
(* Refuted* over Spec shows a story can happen (the tool gets finished,    *)
(* after an install was killed too); RefutedNoDrain* over NoDrainSpec      *)
(* shows the drains are what keep the guarantees: without them, a later    *)
(* install runs while what a killed one started still writes.              *)
(***************************************************************************)
EXTENDS InstallLock

Intended == INSTANCE InstallLockSpec

\* Every install that returns, returns the finished tool.
SpotReturnedIsFinished == \A p \in Procs : pc[p] = "done" /\ alive[p] => folder = "finished"

\* An install holds the lock while it runs its command and until it gives the lock back.
SpotRunningHoldsLock == \A p \in Procs : alive[p] /\ pc[p] \in {"acquired", "run", "child", "drain", "publish", "release"} => holdsM[p]

\* The tool never gets finished: refuted, since an install finishes it.
RefutedNeverFinished == folder # "finished"

\* A killed install keeps the tool from being finished: refuted, since a later install finishes it.
RefutedKilledBlocks == (\E p \in Procs : ~alive[p]) => folder # "finished"

\* An install only ever uses a tool it ran itself: refuted, since one that waited uses the one another finished.
RefutedEveryReturnRan == \A p \in Procs : pc[p] = "done" /\ alive[p] => ~\E q \in Procs : q # p /\ pc[q] = "done"

\* The lock without its drains: an install runs once it holds the lock, and publishes once its command's own process exits.
AcquiredNoDrain(p) ==
  /\ pc[p] = "acquired"
  /\ ownW' = [ownW EXCEPT ![p] = ~Windows]
  /\ pc' = [pc EXCEPT ![p] = IF folder = "finished" THEN "release" ELSE "run"]
  /\ UNCHANGED <<alive, holdsM, cmd, stopping, lost, handle, folder>>
AfterCommandNoDrain(p) ==
  /\ pc[p] = "drain"
  /\ pc' = [pc EXCEPT ![p] = "publish"]
  /\ UNCHANGED <<alive, holdsM, ownW, cmd, stopping, lost, handle, folder>>
NoDrainStep(p) == alive[p] /\ (Open(p) \/ Try(p) \/ EndJob(p) \/ AcquiredNoDrain(p) \/ Run(p) \/ ChildExit(p) \/ AfterCommandNoDrain(p) \/ Publish(p) \/ Release(p))
NoDrainSpec == Init /\ [][\E p \in Procs : NoDrainStep(p) \/ Crash(p) \/ Write(p) \/ Die(p)]_vars

RefutedNoDrainOneInstallWrites == Intended!OneInstallWrites
RefutedNoDrainFinishedIsQuiet == Intended!FinishedIsQuiet
=============================================================================
