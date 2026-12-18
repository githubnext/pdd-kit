Status: draft

# Intent review: the question for you

**Does this plan match what you meant?** Not answered yet.

It covers the compact line and the switch rule, proven with LemmaScript for every input. **Both files are still in review: their contracts may change.**

- **Behavior:** the eight stations once each, in milestone order, at column 2 + pitch × i, the pitch the widest from 12 down to 3 at which every name fits, else 2; a hook ↩×N above station m exactly when it was redone, N up to 99; exactly one label, on the run's station; stage names that fit and touch nothing, the run's own kept; the selection moves nothing; brackets only without colour.
- **The switch rule:** the person's drawing when its whole box fits and cuts nothing, else the compact line from 24 columns, else the checklist; `--drawing compact` forces the line.
- **Conditions:** a count over 99 sends the panel to the checklist, which shows the count; from 22 columns no text is cut.
- **Scope:** compact-rules.ts and compact.ts. compact-drawing.ts, the adapter, and view.ts's sizes for the switch rule are tested.
- **Trust limits:** no clause says the line draws the checklist's items; the switch rule's inputs are measured outside the proof.

Answer with one of:

- **Matches my intent**
- **Change the intent**: name the promise to change.
- **Explain or simplify**: another example or a diagram, with the same promises.
- **Review the formal spec**

You chose to give one intent review, on these restructured plans. Start with the `pdd-graph` plan, entrypoint 1.

# Your decisions

- **The shape:** a bare metro line: marks only, the current station labelled with its state, moves back as hooks ↩×N above their station, stage names below.
- **Chosen by room:** the panel picks it by its rows and columns; `--drawing compact` forces it; `show` never switches on its own.
- **The compact box drops the record note;** nothing more is drawn for a move's origin; the label stays on the run's station.

# Assumed decisions

These calls were made while nobody could answer. Each one is an assumption you can override.

- **Counts up to 99:** the core requires each count to be at most 99, so a hook fits at every width from 20 and shows exactly when its count is positive. A record with a count over 99 shows the checklist. Shifting a hook left to fit any count was rejected as about a day of Lean for counts far outside real use.
- **The switch rule measures in the drawn style:** whether a drawing cuts a text is checked in the style it is drawn in, so an ASCII metro map that cuts a time gives way to the line.
- **A narrow box keeps what matters:** at 24 columns the title keeps the percentage and the bottom edge keeps g, then Esc.
- **A selected label wraps:** the selected item's name wraps under itself instead of being cut, in every drawing.
- **Plain text only:** the adapter leaves out control characters and writes any other character outside printable ASCII and × as "?", so a column, a character and a code unit are one thing.

# Review so far

- **Gate:** justified on compact-rules.ts, compact.ts, their tests and marks.ts with 136 proven and 41 refuted before the first round's fixes, and justified again after them.
- **First review:** the switch rule checked cuts in Unicode only; a selected decision and a long word were clipped at 24 columns; a fractional height lost the drawing; several adapter mutants passed the tests. Fixes: the rule above, the core's count bound, the label and tone clauses pinned on every slot, and new tests.
- **Second review:** one reviewer approved; the other found an unbroken long word clipped at 24 columns, a fractional width losing the drawing, `labelFor`'s precondition only partly checked at its call, and adapter mutants (ASCII hook brackets, the intent bracket at 24 by 24, a `tailFor` mutant) passing the tests. Their fixes are running, so this plan may change.
