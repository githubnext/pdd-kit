---------------------------- MODULE MCInstallLock ----------------------------
EXTENDS InstallLock

TypeOK ==
  /\ pc \in [Procs -> {"open", "try", "end", "acquired", "run", "child", "drain", "publish", "release", "done"}]
  /\ alive \in [Procs -> BOOLEAN] /\ holdsM \in [Procs -> BOOLEAN] /\ ownW \in [Procs -> BOOLEAN]
  /\ cmd \in [Procs -> BOOLEAN] /\ stopping \in [Procs -> BOOLEAN] /\ lost \in [Procs -> BOOLEAN]
  /\ handle \in [Procs -> BOOLEAN]
  /\ folder \in {"none", "written", "finished"}
  /\ \A p \in Procs : holdsM[p] => alive[p]

Intended == INSTANCE InstallLockSpec

OneInstallWrites == Intended!OneInstallWrites
OneHolder == Intended!OneHolder
FinishedIsQuiet == Intended!FinishedIsQuiet
=============================================================================
