Status: draft

# Intent review: the question for you

**Does this plan match what you meant?** Not answered yet.

It covers the compact line and the switch rule, proven with LemmaScript for every input. Both review rounds are closed.

- **Behavior:** the eight stations once each, in milestone order, at column 2 + pitch × i, the pitch the widest from 12 down to 3 at which every name fits, else 2; a hook ↩×N above station m exactly when it was redone, N up to 99; exactly one label, on the run's station; stage names that fit and touch nothing, the run's own kept; the selection moves nothing; brackets only without colour.
- **The switch rule:** the person's drawing when its whole box fits and cuts nothing, else the compact line from 24 columns, else the checklist; `--drawing compact` forces the line.
- **Conditions:** a count over 99 sends the panel to the checklist, which shows the count; from 22 columns no text is cut; each station's words start with its own status, so a station under way can't be labelled stopped.
- **Scope:** compact-rules.ts and compact.ts. compact-drawing.ts, the adapter, and view.ts's sizes for the switch rule are tested.
- **What is tested, not proven:** the adapter, compact-drawing.ts, which reads the items, finds the selected item once and writes the pieces into rows (row assembly has no contract of its own; it throws on an overlap and the panel shows the checklist); and view.ts's sizes for the switch rule.
- **Trust limits:** no clause says the line draws the checklist's items.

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

# Review so far (closed)

- **Gate:** `trust account: justified` on compact-rules.ts, compact.ts, their tests and marks.ts, with 155 proven and 52 refuted after the second round's fixes (136 and 41 before the first round's). `lemmascript report` prints no UNFAITHFUL line.
- **First review:** the switch rule checked cuts in Unicode only; a selected decision and a long word were clipped at 24 columns; a fractional height lost the drawing; several adapter mutants passed the tests. Fixes: the rule measures in the drawn style, the core's count bound, the label and tone clauses pinned on every slot, and new tests.
- **Second review:** one reviewer approved. The other's five findings are fixed at their cause, with no clause weakened:
  - a selected item is named in full however long its words: a word wider than the line breaks across lines;
  - a width or height that isn't a whole number draws the requested drawing;
  - each station's words start with `statusWord` of its status, a new requirement of `compactDrawing`, with proof tests and a refuted test for words of another status;
  - `labelFor`'s whole precondition is proven at its call; a mutant allowing five words fails the proof;
  - three checks through the real panel (an ASCII hook selection keeps its brackets, intent keeps its own, an exact fit stays) kill the two adapter mutants and the `tailFor` mutant.
- **Replay:** the status-panel model's header now names `view.ts:478-609`; TLC explored 1,871 states with no violation, and the replay agrees on 124 traces.

# Open

- **Row assembly:** the adapter writes the pieces into rows with no contract of its own. It throws on an overlap, the panel then shows the checklist, and tests check the drawn rows.
- **The fold's targets and `wordsOf`** stay adapter code, covered by tests rather than the proof.
- **The switch rule's inputs:** view.ts measures the tallest box and whether a drawing cuts a text; tests check them.
