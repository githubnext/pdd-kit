----------------------------- MODULE InstallLock -----------------------------
(***************************************************************************)
(* Installs of one tool at one version, each in a process of its own,      *)
(* taking turns through the install lock of pinnedToolHome                 *)
(* (packages/core/src/backends/install.ts, takeInstallLock).               *)
(*                                                                         *)
(* An install opens the lock file `<version>.lock` and tries its lock, an  *)
(* exclusive lock the system holds for the install's process alone, every *)
(* 250 ms; while another holds it, it uses the tool as soon as the holder  *)
(* has finished it. Once it holds the lock, it waits until nothing an      *)
(* earlier install started runs (the drain), runs a command, waits again   *)
(* until nothing the command started runs, finishes the tool, and gives    *)
(* the lock back. A command's own process exits (ChildExit) while          *)
(* processes it started may run on and write the folder (Write) until      *)
(* they end (Die). An install's process can be killed at any step (Crash), *)
(* and then what its command started runs on.                              *)
(*                                                                         *)
(* POSIX: every process a command starts holds `<version>.running` (W)     *)
(* through the descriptor it inherits, and the install holds W on its own  *)
(* descriptor between commands. A drain is taking W on a new descriptor,   *)
(* which succeeds only once no process holds W.                            *)
(*                                                                         *)
(* Windows: the processes a command starts are in a job named for the     *)
(* lock file. Every install opens that job before it tries the lock, and   *)
(* the system ends every process in it once no live install holds it      *)
(* open; its name is gone then. An install that takes the lock ends every  *)
(* process still in the named job and waits until none is (the drain).     *)
(*                                                                         *)
(* Idealizations: one Windows session (a job of another lock file, or of   *)
(* another live session, stops the install before it runs anything); a    *)
(* process being ended may still write until it has exited (Die), and     *)
(* only an exited one writes nothing.                                      *)
(* LateOpen lets an install open the job and try the lock after another    *)
(* install was killed; on Windows the job's name is gone then, which this  *)
(* model checks only with LateOpen FALSE: see MCInstallLockWindows.cfg.    *)
(***************************************************************************)
EXTENDS Naturals, FiniteSets

CONSTANTS Procs, Windows, LateOpen

VARIABLES pc, alive, holdsM, ownW, cmd, stopping, lost, handle, folder

vars == <<pc, alive, holdsM, ownW, cmd, stopping, lost, handle, folder>>

Init ==
  /\ pc = [p \in Procs |-> "open"]
  /\ alive = [p \in Procs |-> TRUE]
  /\ holdsM = [p \in Procs |-> FALSE]     \* p's process holds the lock of `<version>.lock`
  /\ ownW = [p \in Procs |-> FALSE]       \* POSIX: p's own descriptor of W, locked
  /\ cmd = [p \in Procs |-> FALSE]        \* processes p's command started still run, and may write
  /\ stopping = [p \in Procs |-> FALSE]   \* Windows: their end has been asked for
  /\ lost = [p \in Procs |-> FALSE]       \* Windows: their job lost its name; no install can see them
  /\ handle = [p \in Procs |-> FALSE]     \* Windows: p holds the named job open
  /\ folder = "none"                       \* the tool's folder: untouched, written, or finished

\* POSIX: W is held while an install's own descriptor, or a process a command started, holds it.
WHeld == \E q \in Procs : ownW[q] \/ cmd[q]

\* Windows: the processes in the job that has the name, which an install can see and count.
InNamedJob == {q \in Procs : cmd[q] /\ ~lost[q]}

\* Windows: p's handle of the job closes. When no other live install holds the job, the system ends every process in
\* it, and its name is gone.
CloseHandle(p) ==
  /\ handle' = [handle EXCEPT ![p] = FALSE]
  /\ IF Windows /\ ~\E q \in Procs \ {p} : alive[q] /\ handle[q]
       THEN /\ stopping' = [q \in Procs |-> stopping[q] \/ (cmd[q] /\ ~lost[q])]
            /\ lost' = [q \in Procs |-> lost[q] \/ cmd[q]]
       ELSE UNCHANGED <<stopping, lost>>

\* takeInstallLock opens the lock file, and on Windows finds the job it names and holds it.
Open(p) ==
  /\ pc[p] = "open"
  /\ LateOpen \/ \A q \in Procs : alive[q]
  /\ handle' = [handle EXCEPT ![p] = Windows]
  /\ pc' = [pc EXCEPT ![p] = "try"]
  /\ UNCHANGED <<alive, holdsM, ownW, cmd, stopping, lost, folder>>

\* installLockTry takes the lock, or, while another holds it, `installed` finds the tool finished and it is used.
Try(p) ==
  /\ pc[p] = "try"
  /\ \/ /\ ~\E q \in Procs : holdsM[q]
        /\ holdsM' = [holdsM EXCEPT ![p] = TRUE]
        /\ pc' = [pc EXCEPT ![p] = "end"]
        /\ UNCHANGED <<handle, stopping, lost>>
     \/ /\ folder = "finished"
        /\ pc' = [pc EXCEPT ![p] = "done"]
        /\ CloseHandle(p)
        /\ UNCHANGED holdsM
  /\ UNCHANGED <<alive, ownW, cmd, folder>>

\* Windows: endHeld ends every process in the named job, what a killed holder left running.
EndJob(p) ==
  /\ pc[p] = "end"
  /\ stopping' = IF Windows THEN [q \in Procs |-> stopping[q] \/ q \in InNamedJob] ELSE stopping
  /\ pc' = [pc EXCEPT ![p] = "acquired"]
  /\ UNCHANGED <<alive, holdsM, ownW, cmd, lost, handle, folder>>

\* The drain after taking the lock: POSIX, take W; Windows, wait until no process is in the named job.
Acquired(p) ==
  /\ pc[p] = "acquired"
  /\ IF Windows THEN InNamedJob = {} ELSE ~WHeld
  /\ ownW' = [ownW EXCEPT ![p] = ~Windows]
  /\ pc' = [pc EXCEPT ![p] = IF folder = "finished" THEN "release" ELSE "run"]
  /\ UNCHANGED <<alive, holdsM, cmd, stopping, lost, handle, folder>>

\* lock.run starts the command.
Run(p) ==
  /\ pc[p] = "run"
  /\ cmd' = [cmd EXCEPT ![p] = TRUE]
  /\ pc' = [pc EXCEPT ![p] = "child"]
  /\ UNCHANGED <<alive, holdsM, ownW, stopping, lost, handle, folder>>

\* runProcess returns: the command's own process exited; what it started may run on.
ChildExit(p) ==
  /\ pc[p] = "child"
  /\ pc' = [pc EXCEPT ![p] = "drain"]
  /\ UNCHANGED <<alive, holdsM, ownW, cmd, stopping, lost, handle, folder>>

\* settle after the command: POSIX, close the own descriptor of W and take W on a new one; Windows, no process in the job.
AfterCommand(p) ==
  /\ pc[p] = "drain"
  /\ IF Windows THEN InNamedJob = {} ELSE ~(cmd[p] \/ \E q \in Procs \ {p} : ownW[q] \/ cmd[q])
  /\ pc' = [pc EXCEPT ![p] = "publish"]
  /\ UNCHANGED <<alive, holdsM, ownW, cmd, stopping, lost, handle, folder>>

\* The install record says finished, or the staging folder is moved into place.
Publish(p) ==
  /\ pc[p] = "publish"
  /\ folder' = "finished"
  /\ pc' = [pc EXCEPT ![p] = "release"]
  /\ UNCHANGED <<alive, holdsM, ownW, cmd, stopping, lost, handle>>

\* release gives the lock back, closes its descriptor of W and, on Windows, its job.
Release(p) ==
  /\ pc[p] = "release"
  /\ holdsM' = [holdsM EXCEPT ![p] = FALSE]
  /\ ownW' = [ownW EXCEPT ![p] = FALSE]
  /\ pc' = [pc EXCEPT ![p] = "done"]
  /\ CloseHandle(p)
  /\ UNCHANGED <<alive, cmd, folder>>

\* The install's process is killed at any step: the system gives its lock and its own descriptor of W back, and on
\* Windows closes its handle of the job.
Crash(p) ==
  /\ alive[p] /\ pc[p] # "done"
  /\ alive' = [alive EXCEPT ![p] = FALSE]
  /\ holdsM' = [holdsM EXCEPT ![p] = FALSE]
  /\ ownW' = [ownW EXCEPT ![p] = FALSE]
  /\ CloseHandle(p)
  /\ UNCHANGED <<pc, cmd, folder>>

\* A process a command started writes the folder: the tool's, or the staging folder.
Write(q) ==
  /\ cmd[q]
  /\ folder' = "written"
  /\ UNCHANGED <<pc, alive, holdsM, ownW, cmd, stopping, lost, handle>>

\* What a command started ends: by itself, or once its end was asked for.
Die(q) ==
  /\ cmd[q]
  /\ cmd' = [cmd EXCEPT ![q] = FALSE]
  /\ stopping' = [stopping EXCEPT ![q] = FALSE]
  /\ lost' = [lost EXCEPT ![q] = FALSE]
  /\ UNCHANGED <<pc, alive, holdsM, ownW, handle, folder>>

Step(p) == alive[p] /\ (Open(p) \/ Try(p) \/ EndJob(p) \/ Acquired(p) \/ Run(p) \/ ChildExit(p) \/ AfterCommand(p) \/ Publish(p) \/ Release(p))

Next == \E p \in Procs : Step(p) \/ Crash(p) \/ Write(p) \/ Die(p)

Spec == Init /\ [][Next]_vars
=============================================================================
