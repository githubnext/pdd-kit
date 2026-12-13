----------------------------- MODULE TraceEligibility -----------------------------
EXTENDS StatusLineEligibility, Calls
VARIABLES trace, steps
Event == Runs[trace]
TraceInit == trace \in DOMAIN Runs /\ steps = 0 /\ Start(Event.req, Event.entry)
TraceNext == Next /\ UNCHANGED trace /\ steps' = IF phase = "done" THEN steps ELSE steps + 1
TraceSpec == TraceInit /\ [][TraceNext]_<<vars, trace, steps>>

\* Fail, rather than filter out a call, if its input is outside the model,
\* its result differs, or it takes more than eight steps without returning.
Matches ==
    /\ steps = 0 => Init
    /\ steps <= 8
    /\ phase = "done" =>
        /\ result = Event.result /\ disk = Event.disk
        /\ asked = Event.asked /\ rec = Event.rec
        /\ Event.failedAt # 0 => fault = Event.failedAt
===================================================================================
