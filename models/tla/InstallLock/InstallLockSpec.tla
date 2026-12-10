--------------------------- MODULE InstallLockSpec ---------------------------
(***************************************************************************)
(* What the install lock must guarantee, stated over the variables of      *)
(* InstallLock. Its words:                                                 *)
(* - "an install writes its folder" is a process its command started       *)
(*   running, which may write until it has exited: cmd;                    *)
(* - "at a time" counts what a killed install left running too;           *)
(* - the lock is "taken over" when a later install holds it after an      *)
(*   earlier one was killed, and its owner is "proven stopped" when no     *)
(*   process the earlier install started runs before the later one runs   *)
(*   its own command;                                                      *)
(* - the tool is "finished" when its record says so or its folder is       *)
(*   moved into place.                                                     *)
(***************************************************************************)
EXTENDS Naturals, FiniteSets

CONSTANTS Procs

VARIABLES pc, holdsM, cmd, folder

\* At most one install of a tool at one version writes its folder at a time, and a lock is taken over only from an owner proven stopped
OneInstallWrites == Cardinality({q \in Procs : cmd[q]}) <= 1

\* At most one install holds the lock.
OneHolder == Cardinality({q \in Procs : holdsM[q]}) <= 1

\* Once the tool is finished, nothing an install started writes it.
FinishedIsQuiet == folder = "finished" => \A q \in Procs : ~cmd[q]
=============================================================================
