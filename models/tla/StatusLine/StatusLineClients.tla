----------------------- MODULE StatusLineClients -----------------------
EXTENDS StatusLine

\* Counterfactual observations at the same input and step. Check that the
\* intended rules reject them, independently of what the model actually did.
Instead(d, reply) == INSTANCE StatusLineSpec WITH disk <- d, result <- reply

RejectsProfileWrite ==
    phase = "offered" /\ req.file = "B" /\ entry.saved = "missing" /\ req.mode = "yes" /\ ~req.dry /\ entry.B.line # req.cmd
    => ~Instead([entry EXCEPT !.B = File(req.cmd)], "added")!KeepsOwner

RejectsEarlyInstall ==
    phase = "ask" /\ entry.A = File("missing") /\ req.mode = "askNo"
    => ~Instead([entry EXCEPT !.A = File("kit1")], "pending")!Consent

RejectsLostCommand ==
    phase = "write" /\ entry.A = File("mine")
    => ~Instead([disk EXCEPT !.saved = "missing"], "pending")!Consent

RejectsSkippedInstall ==
    phase = "offered" /\ result = "added"
    => ~Instead(entry, "declined")!Consent

RejectsFalseRenewal ==
    phase = "offered" /\ (req.dry \/ req.mode = "no" \/ req.file # initial.rec.file \/ initial.rec.kind # "live" \/
                          initial[req.file].line # initial.rec.wrote \/ initial.rec.wrote = req.cmd \/
                          initial.saved \in {"changed", "link"} \/ (initial.rec.original /\ initial.saved = "missing"))
    => ~Instead(disk, "renewed")!Renew

RejectsLostOriginal ==
    phase = "offered" /\ result = "renewed" /\ entry.rec.original
    => ~Instead([disk EXCEPT !.rec.original = FALSE], result)!Renew

RejectsStaleFingerprint ==
    phase = "renewWrite"
    => ~Instead([disk EXCEPT !.rec.written = entry.rec.written], result)!Renew

RejectsUnlistedRemoval ==
    phase = "restored" /\ ~req.bound /\ entry.saved = "mine" /\ ~req.dry
    => ~Instead([entry EXCEPT !.saved = "missing"], result)!Bound

RejectsLostEdit ==
    phase = "restored" /\ req.bound /\ ~req.dry /\ entry.rec.created /\ entry.A.extra /\ entry.A.line = entry.rec.wrote
    => ~Instead([disk EXCEPT !.A = File("missing")], result)!Undo
=============================================================================
