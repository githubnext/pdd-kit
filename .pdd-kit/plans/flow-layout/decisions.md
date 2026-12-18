Status: draft

# Intent review: the question for you

**Does this plan match what you meant?** Not answered yet.

It covers the flow chart's rules, proven with LemmaScript for every input:

- **Behavior:** the spine, the boxes, the return lines, the labels, the security loop and its stops, the wide or narrow chart, and each box's row.
- **Conditions:** each choice reads both styles' lengths, so ASCII changes only the symbols.
- **Scope:** flow-rules.ts. You decided the flow chart ships tested: flow-chart.ts, which puts the parts in rows, is tested, not proven, and its proof continues on feat/pdd-graph-flow-proof-wip.
- **Trust limits:** no proof shows that the drawn rows keep these rules' promises; tests at every width from 1 to 120 in both styles do.

Answer with one of:

- **Matches my intent**
- **Change the intent**: name the promise to change.
- **Explain or simplify**: another example or a diagram, with the same promises.
- **Review the formal spec**

You chose to give one intent review, on these restructured plans. Start with the `pdd-graph` plan: it lists the seven entrypoints, says for each what is proven, modelled, tested only and trusted, and names the unit plans below it. Your answer goes in this file; the plan stays a draft until then.

## Review status

Two independent reviewers never approved this unit in the same round. The fifth round was the unit's last allowed round, and both reviewers found one gap in it. The fix below is tested but not reviewed again. The panel's sixth round checks it as a fix.

# Assumed decisions

These calls were made while nobody could answer. Each one is an assumption you can override.

## How the rules were made

- **Code and contracts together:** the rules' code was written with its contracts, before anyone approved a plan, because the run had to go on unattended. Two independent reviewers then read the contracts and tried to break them. The contracts changed after their findings, as listed below.
- **The per-unit gate proves the unit:** `pdd-kit tool lemmascript ready` fails in this repository, because `scripts/tools/lean/smoke` has a lakefile and no `lean-toolchain`. The trust gate for flow-rules.ts with flow-rules.test.ts proves the unit. The ready check's failure is a fault in the repository, not in these rules.
- **No merge to main:** the work is on the branch `feat/pdd-graph`, in a draft pull request, because of the code freeze.
- **Tests go through the contracts:** 28 tests are in flow-rules.test.ts, where they prove from the imported contracts. Five tests stay in flow-rules.ts, beside the helpers their rules' contracts use: two of `boxRow`, two of `freeColumn` and one of `halfOf`.
- **Rules that take numbers:** `spineColumn` and `boxLeft` take plain numbers in place of calls to other rules. A test in another file can then prove through their contracts. `boxLeft` takes the box's `half`, which flow.ts works out with `halfOf`.
- **No result type on `shapeIndex`:** its `//@ type \result nat` line went, because the trust gate refused it on an import. The contract states the bounds instead.
- **A room of at least one column:** `keptChars` requires a room of 1 or more, because every row the chart cuts has one.
- **Redundant clauses removed:** `freeColumn`'s clearance of the stage tags went, since `railColumn` states it. `keptChars`'s results of at least 0 and at least 1 went, since its exact results imply them. "A cut row keeps its mark" is a test now.

## What the chart draws

- **One return line per box jumped back to,** ordered by box, lowest first. Every jump into that box joins it.
- **The spine moves right when the labels need room,** and when the widest box does.
- **Crossings take one cell,** drawn `┼` where a jump's line crosses another return line.
- **The stops stack when side by side would not fit:** blocked and failed stand side by side from 70 columns. They also need the blocked stop to start right of the labels' column in both styles.
- **The narrow chart applies when any row would be too wide** in either style, as well as below 57 columns.
- **The fold reads " +N earlier"** beside the return lines, and "├─ +N earlier" in the narrow chart.
- **A jump's answer is "no"** out of the reviewers and the approval, and "edit" out of any other box.
- **The repair arm leaves room for " 9 repairs ",** so it doesn't move as repairs happen within security's ten tries.
- **A stopped security draws its exit solid,** in the stopped tone. Where a narrow row has no room for the line, the exit leads with the stopped mark. That is ✗ in Unicode, and `[!]`, or `!` at one column, in ASCII. So blocked and failed differ without colour.
- **"Same layout" means the same choices:** the same choice of return lines or branches, the same arrangement of the stops and the same shape for each row. Columns in ASCII still sit about two further right, because its marks are three columns wide.
- **The wider ASCII rows decide the layout.** State B now lists branches at 57 and 58 columns in Unicode too. State A's ASCII chart keeps its return lines at 57 and 58 columns, where the design's prototype listed branches.
- **Narrow rows drop what they can spare before the cut:** each row has shapes, fullest first, and takes the first that fits in both styles. A branch goes from `├─ no ─▶ ↩ 12:07 to contracts` down to `contracts 12:07`, then `con 12:07` and `con`. A box drops its brackets and keeps its mark first.
- **One-column marks below 3 columns:** ASCII marks become `x`, `*`, `o` and `!`, as on the metro line. Stage tags do the same.
- **A narrow branch names its box before its time:** its narrowest shapes are the box's name and the time, then the box's shortest distinct name and the time, then that name alone. The shortest distinct name is the shortest start of the name that starts no other box's name, such as `con` and `cod`. A row whose barest shape fits is never cut. So branches to different boxes differ from 3 columns on, even in the same minute. This replaced the second round's order, time first, which let two branches read alike at 9 columns.
- **The security exits have a shortest shape,** `repair: retry`, so the destination survives at 16 columns.
- **A cut keeps the selection:** when a cut leaves nothing of the selected label, what is left of the row carries the selected tone.

## Panel decisions the chart follows

- **Tones:** now is orange: 256-colour 208, else yellow, in pdd-kit's own output, and the theme's warning colour in Atomic and Pi. The selection is reverse video and bold. Under `NO_COLOR` only the ▸ row names it.
- **A faulty layout shows the checklist:** the chart throws when two parts of a row would overlap. The panel then catches the error in `drawnOrNothing` and shows the checklist in place of the graph, so a fault is never a corrupted chart.
- **Printed width:** `show --format graph` draws for 80 columns when the output isn't a terminal. `--drawing flow` picks this chart, and `watch --view graph --drawing flow` shows it in the panel.

# Review findings and fixes

## First review

The first review covered the shared rules and the keys only. It raised nothing about the flow chart.

## Second review

Two independent reviewers read the contracts and tried to break the chart. The trust gate passed for both, and both broke the chart. Each finding below is followed by its fix.

- **ASCII took another layout than Unicode at the same width.** At 57 columns one legal history drew a return line in Unicode and branches in ASCII. The contract wrote 57 for one style and 59 for the other. Fix: there is one threshold, 57. `wideFits`, `stopsBeside` and `shapeIndex` take both styles' lengths and no style, so the choice can't differ between styles. A test shows that one ASCII row 58 long at 57 columns makes both styles list branches.
- **Narrow rows lost their marks, the selection and the branches' targets.** At 1 column a step's mark and the selected label disappeared. At 16 columns three branches lost the box they went back to, and two read alike. Fix: the narrow rows' shapes, the box without brackets, the one-column ASCII marks and the kept selection, as above.
- **Five rules had no contract.** `tagWidth`, `spineBand`, `halfOf`, `railColumn` and `freeColumn` promised nothing. Bodies of `railColumn` and `freeColumn` that broke the layout still passed the trust gate and all 12 Node tests. With them, `flowRows` threw "two parts overlap" at 80 columns. Fix: `tagWidth`, `spineBand` and `railColumn` state their exact values, and `halfOf` its rounding. `railColumn` states that each return line clears the stage tags. `freeColumn` states that each return line stands at least 2 columns left of the labels and of the next line. `rowsBefore` states its first value, each step, and that it is at least `n` when every part takes at least 1 row. The reviewers' broken bodies now fail the proof.
- **Nine of twelve tests proved by computing the rules' bodies,** not their contracts. Fix: 16 tests are in flow-rules.test.ts now, and prove from the imported contracts.
- **`boxRow` allowed parts with no rows or fewer.** With heights 3, -10 and 4, box 2 went on row -7, above box 0. Fix: `boxRow` requires every part to take at least 1 row. flow.ts meets it.
- **flow.ts read a box's milestone from its place in the list.** That held for every input `progressGroups` gives. Fix: it reads `box.milestone`.
- **The printed frame overflowed narrow widths.** This is in render.ts, outside this unit, and the shared rules' later work changed it. I drew the printed graph with one plan at every width from 1 to 40, in both styles, and no line overflowed. I didn't check the panel's plans row with three plans.

New tests at the drawing's boundary followed the fixes:

- Exact drawings of the reviewers' run with five jumps at 57, 16 and 1 columns, in both styles.
- At every width from 1 to 120, in both styles: the ASCII chart has the Unicode chart's rows and the same choice of return lines or branches. Each box keeps its mark, and exactly one piece shows as selected.
- From 8 columns, each branch keeps its time. From 16, it also names the box it went back to.
- Against the flow.ts and flow-rules.ts from before the fixes, 6 of these tests fail. Against the fixed code, all pass.

## Checks after the second review's fixes

- **Trust gate:** `node bin/pdd-kit.mjs tool lemmascript trust packages/core/src/progress/flow-rules.ts packages/core/src/progress/flow-rules.test.ts` exits 0, with 44 functions proven and all 11 refuted tests refused.
- **Node tests:** the chart's drawing tests, the rules' tests and `lemmascript-faithful.test.ts` ran 100 tests with 0 failures. The faithful test that needs the real LemmaScript passed 61 of 61 when run with it. On the merged branch I ran the drawing and rules tests with the metro map's: 81 of 81 passed.
- **Type check:** `tsc` is clean.
- **Spec mutation, full run:** 30 of 350 sites were sampled, and 29 mutants were killed. The survivor weakens one clause of `rowsBefore`. `rowsBefore` is `//@ pure`, so every proof uses its definition and no proof reads its contract. No test can kill this mutant.
- **Code mutation, full run:** 60 of 153 sites were sampled, and 57 mutants were killed. The 3 survivors are equivalent:
  - `>=` to `>` in `armColumn`: both branches are equal where the two differ.
  - Two mutants change the last height in `spotSecondBoxRow`'s array. The second box's row doesn't depend on that height, so the answer stays 3.
- An earlier full spec run had 5 survivors. Two were clauses the exact formulas imply, and they were deleted. The other three needed boundary tests: a box of even length, the arm pushed past a long box and a label exactly as long as its room. The final run killed every mutant it sampled from that set.

## Third review

Two independent reviewers read the contracts and tried to break the chart again. The trust gate passed for both. The first reviewer broke the drawing, and the second found mutants that the tests let through. Each finding below is followed by its fix.

- **Two branches in the same minute read alike.** Security testing sent one run back to the contracts and to the code and its proof, both at 15:16. At 9 columns both branches printed `15:16 co…`. The rules checked only that rows fit, and every narrow shape put the time before the box. Fix: a narrow branch names its box first, down to its shortest distinct name, `con` or `cod`. `shapeIndex` gained the invariant "Branches to different boxes read differently whenever the width allows it". Its clause says a row whose barest shape fits takes a shape that fits. Tests:
  - The proof test `spotBranchNamesItsBoxAt3` and its refuted test.
  - The same-minute run drawn at 9, 16 and 3 columns in both styles.
  - A sweep of every width from 3 to 120 in both styles, which checks that no two branches to different boxes read alike.
- **Two yes-or-no rules never had to say yes.** Mutants that made `stopsBeside` need 999 columns and `wideFits` need 999 columns passed the proofs and all 18 Node tests together. Fix: `spotStopsBesideAt70` and `spotReturnLinesAt57` prove that each rule says yes, and each has a refuted test that claims no.
- **Several rules or branches had no proof test.** `freeColumn`, `jumpFill`, `halfOf` and `tagWidth` had none. Nothing tested `railColumn` in Unicode, or `spineColumn` staying at its column or pushed by a box. Nor did anything test `boxLeft` held at the labels' column, or `shapeIndex` falling back to its last shape. Fix: each now has a proof test. The spine pushed by a box and the box held at the labels' column have refuted tests too.
- **Proof tests now aim at the invariant clauses.** `spotStopsClearTheRails`, `spotWideRowTooLong` and `spotLabelsClearLastRail` each test the clause of its rule's own invariant, and each has a refuted test. `stopsBeside` stacks the stops when the blocked stop would reach the return lines, and `wideFits` lists branches when one row is too long. The labels stand at least 2 columns right of the last return line.
- **The second reviewer's sweep held for the chart:** every width from 1 to 200, both styles and every odd run it tried gave no throw, overflow or overlap. Both styles drew the same rows, and the selection showed down to 1 column.

## Checks after the third review's fixes

- **Trust gate:** `node bin/pdd-kit.mjs tool lemmascript trust packages/core/src/progress/flow-rules.ts packages/core/src/progress/flow-rules.test.ts` exits 0, with 61 functions proven and all 19 refuted tests refused.
- **Type check:** `tsc` is clean.
- **Node tests:** the chart's drawing tests, the rules' tests and `lemmascript-faithful.test.ts` pass. The faithful test passed 61 of 61 when run with the real LemmaScript. On the pushed branch I ran the drawing and rules tests with the panel's render tests: 80 of 80 passed.
- **Spec mutation, full run:** all 30 mutants were killed.
- **Code mutation, full run:** this run was still going when the fourth review started. Its result is in the fourth review's checks.

## Fourth review

Two independent reviewers read the contracts and tried to break the chart again. The second reviewer approved the unit. Its sweep of widths 1 to 200 and 8,000 random drawings found no throw, overflow, style mismatch or lost selection. The first reviewer found the gap below, and its fix follows. Branches to different boxes in the same minute stayed distinct in both reviews.

- **Blocked and failed drew the same chart without colour.** At 16 columns a run blocked in security and one that failed there drew the same rows in both styles. Only the tone told them apart, because the narrow exits drop the solid line that marks the exit taken. Fix: where its row has no room for the line, the exit a stopped run took leads with the stopped mark. It reads `✗ blocked: stop` against `├ failed: stop`. In ASCII it reads `[!]`, or `!` at one column. The fullest shape keeps its solid line. A test draws both runs with no colour at every width from 1 to 120, in both styles, and checks that they differ. It also pins the rows at 16 and 44 columns. It fails against the flow.ts from before the fix.
- **A proof test promised less than its answer.** Two code mutants of `spotLabelsClearLastRail`'s body survived, because the test claimed only at least 2. Fix: it also pins exactly 2. Both mutants, applied by hand, now fail the proof.

## Checks after the fourth review's fixes

- **Trust gate:** `node bin/pdd-kit.mjs tool lemmascript trust packages/core/src/progress/flow-rules.ts packages/core/src/progress/flow-rules.test.ts` exits 0, with 61 functions proven and all 19 refuted tests refused.
- **Type check:** `tsc` is clean.
- **Node tests:** `progress-flow.test.ts`, `flow-rules.test.ts` and `lemmascript-faithful.test.ts`, with the real LemmaScript, passed 118 of 118. On the pushed branch I ran the map's and the flow chart's drawing and rules tests with the panel's render tests: 147 of 147 passed.
- **Spec mutation, full run:** 30 of 376 sites were sampled, and all 30 mutants were killed.
- **Code mutation, full run:** 60 of 169 sites were sampled, and 55 mutants were killed. Of the 5 survivors:
  - Two mutated the body of `spotLabelsClearLastRail`, which claimed only at least 2. The test now pins exactly 2, and both mutants fail the proof.
  - `>=` to `>` in `armColumn` is equivalent: when the two values are equal, both branches return the same value.
  - `halfOf(15)` to `halfOf(14)` in `spotHalfOfOdd` gives 7 either way.
  - `+ 0` to `- 0` in the same test changes nothing. That line makes LemmaScript prove the test through `halfOf`'s contract.

## Fifth review

Both independent reviewers found the same gap in the drawing. The rules themselves held: both trust gates ended justified, and the second reviewer's comparison of `shapeIndex` and `wideFits` over 2,000 random cases found no difference. Each finding below is followed by its fix.

- **A record with no history drew blocked and failed alike.** flow.ts took the stopped outcome from the last history entry of the security step. A record with an empty history, or one whose security entries end at `prove.attack`, gave no outcome. Its blocked and failed charts then drew both exits dotted and unmarked, in both styles. Only the Now line told them apart. Fix: `progressGroups` puts the plan's step, `blocked` or `failed`, on the stopped item as `ProgressItem.stop`, and flow.ts reads it there. The no-colour test now also draws a blocked and a failed record with no history, at every width from 1 to 120 in both styles, and checks that the two differ.
- **`rowsBefore` has no clause past the heights' length.** The second reviewer noted that its contract says nothing when `n` is past the length of `heights`. `boxRow` requires `i` within the heights, so no caller reaches that case. It stays as it is.

## After the fifth review

- **Not reviewed again:** the fifth round was this unit's last allowed round, so no review round checks the fix. The panel's sixth round checks it as a fix.
- **Tested:** on the pushed branch I ran the map's and the flow chart's drawing and rules tests with the panel's render tests: 152 of 152 passed.
- **Not run for the fix:** the trust gate and mutation runs. The fix changes render.ts and flow.ts, outside flow-rules.ts, and its proofs are unchanged.

## After round 5

The rules files are unchanged since round 5. Their callers changed, and these changes aren't a new review round of this unit:

- **flow.ts hands its proved rules only safe integers:** a width that isn't a safe integer, or is below 1, draws nothing. A very large safe width draws as 120 columns does. Every other number flow.ts hands a rule is checked first, and the chart draws nothing when one fails. The class guard LF-3, which finds a number handed to a proved rule unchecked, now passes.
- **render.ts measures in terminal columns:** it measures and cuts text with columns.ts's `columnsOf` and `fitColumns`, so a wide character or an emoji takes two columns. A title in wide characters keeps its chat cue in both views.
- **Move-back and fold keys name what they stand for:** a move back's key is `jump:plan:<slug>:<milestone>:<from step>><to step>@<at>#<n>`, where `n` counts identical moves before it. A fold's key is `fold:plan:<slug>:<milestone>`. The panel tells them apart by the key's first word, which no recorded time can forge.

Two reviewers checked the first two changes as fixes in rounds 6 and 7:

- **LF-3 passed:** the class guard's three tests passed, and its allow list has no entry for metro.ts, flow.ts or render.ts.
- **The drawings didn't change at safe widths:** both drawings matched their output from before the checks in 6,400 comparisons at widths 1 to 200. Unsafe widths drew nothing.
- **Terminal columns passed:** every display width in render.ts goes through `columnsOf` or `fitColumns`, and wide-character titles keep their chat cue and fit their width.

The key format in its final form came after those reviews. It fixes the round-7 finding that a replaced move at the same time could reuse a key, and a test covers it. No review round checked it. On the final branch I ran the map's and the flow chart's drawing and rules tests with the panel's render tests: 157 of 157 passed.

# Where the spec and the code differ

- The spec's layout rules stand the stops side by side from 70 columns and one under the other from 57 to 69. Below 57 the jumps are named branches. The code also stacks the stops when the blocked stop would reach the labels' column in either style. It lists branches whenever any row is too wide in either style.
- The design's prototype drew state A's ASCII chart with branches at 57 and 58 columns. The code keeps its return lines there. At those widths state B now lists branches in Unicode too.
- The spec shows one narrow form for each row. The code adds shorter shapes, down to the box's shortest distinct name, such as `con`, for a branch and `repair: retry` for the repair loop. A narrow branch names its box before its time.
- The titles of this plan state the spec's promises for the whole chart. Each contract states the one number its rule decides. The Glossary's flagged ambiguities say so.

# The flow chart ships tested (your decision)

- **Your decision, Dec 18:** ship the flow chart as tested only in this pull request; its proof continues in a follow-up. flow-rules.ts stays proven. flow-chart.ts left the Lean targets, and its contracts stay as `// @` lines that LemmaScript doesn't read, so CI's unit-sources check doesn't ask for a `.def.lean`.
- **What the proof had reached:** the top contract, the wide and narrow charts, the return lines, the geometry and the length helpers were proven; about 28 functions were left, an estimated 2 to 3 days. The work is on `feat/pdd-graph-flow-proof-wip`.
- **What tests check instead:** the first review's fixes stayed, each with its regression test (13), and the chart is drawn at every width from 1 to 120 in both styles, for every selection. The output is byte-identical to the chart before at width 1 and from 18 to 120.
- **Known limit:** a wide character counts as one column, as before.
- **LF-3 after the flow chart left the proofs:** once flow-chart.ts was out of the Lean targets, the class guard LF-3 read it as a caller of flow-rules.ts and marks.ts and found 40 unchecked numbers. Fix: each call checks its numbers are safe integers first. The chart's columns and counts always are, so the drawing is unchanged.
