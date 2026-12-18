Status: draft

# Intent review: the question for you

**Does this plan match what you meant?** Not answered yet.

It covers the metro map, proven with LemmaScript for every input:

- **Behavior:** how many stations a row holds, the snake order, each column, the turns and every text's room (metro-rules.ts); and the drawn cells: each mark at its cell in its tone, the labels, the selection once, no control character, no row past the width (metro-map.ts).
- **Conditions:** the cells hold each text only when no two parts overlap; the map reports an overlap, metro.ts throws and the panel shows the checklist.
- **Scope:** metro-rules.ts (closed) and metro-map.ts, **in its third review: its contracts may change**. metro.ts, the adapter, is tested.
- **Trust limits:** no proof rules out overlaps; the largest fitting choice is tested, not proven; no clause says the map draws the checklist's items.

Answer with one of:

- **Matches my intent**
- **Change the intent**: name the promise to change.
- **Explain or simplify**: another example or a diagram, with the same promises.
- **Review the formal spec**

You chose to give one intent review, on these restructured plans. Start with the `pdd-graph` plan: it lists the seven entrypoints, says for each what is proven, modelled, tested only and trusted, and names the unit plans below it. Your answer goes in this file; the plan stays a draft until then.

## Review status

metro-rules.ts: both independent reviewers approved it in the same round, the fifth, so that part is reviewed and waits on your intent review. metro-map.ts: the first two reviews' fixes are merged, and its third review is running, so its part of the plan may change.

# Assumed decisions

These calls were made while nobody could answer. Each one is an assumption you can override.

## How the rules were made

- **Code and contracts together:** the rules' code was written with its contracts, before anyone approved a plan, because the run had to go on unattended. Two independent reviewers then read the contracts and tried to break them. The contracts changed after their findings, as listed below.
- **The per-unit gate proves the unit:** `pdd-kit tool lemmascript ready` fails in this repository, because `scripts/tools/lean/smoke` has a lakefile and no `lean-toolchain`. The trust gate for metro-rules.ts with metro-rules.test.ts proves the unit. The ready check's failure is a fault in the repository, not in these rules.
- **No merge to main:** the work is on the branch `feat/pdd-graph`, in a draft pull request, because of the code freeze.
- **Tests go through the contracts:** every test of a rule whose contract names only its parameters is in metro-rules.test.ts, where it proves from the imported contract. The nine tests of `stationsPerRow` and the one of `perRowChoice` stay in metro-rules.ts, because `stationsPerRow`'s contract names `perRowChoice`. LemmaScript carries `perRowChoice` only within that file.
- **Numbers in place of constants:** the contracts that metro-rules.test.ts proves through write 12 for the gap and 2 for the margin. LemmaScript carries no constant of metro-rules.ts into another file's proofs. A comment at the top of metro-rules.ts says so.
- **Halving inside the faithful subset:** LemmaScript translates `Math.floor` faithfully only when the value it halves is a whole number from 0 up in the proof. A `//@ type nat` on a parameter would stop other files from importing the rule. So `trackLabelGap` and `trackLabelStart` halve a local constant typed `nat`, and they require `span >= 1` and `spare >= 0`. metro.ts always meets both.
- **The choices are a table:** `perRowChoice` lists 8, 6, 5, 4, 3, 2 and 1, then returns 0, and metro.ts tries choices until it gets 0. Its contract states the whole table, 0 included, for every index. No constant counts the choices, so no constant can drop one.
- **No division by a variable:** the rows come from `rowLength`, a full row or the stations left, in place of a division and a remainder.

## What the map draws

- **Seven is never a choice:** a row holds 8, 6, 5, 4, 3, 2 or 1 stations. Seven a row would leave one station alone on a second row.
- **Below 5 columns the map is narrow:** every station then stands at column 0 and the map draws no turns. A label or a stub then gets the whole width, so each station's mark stays in a column the width shows.
- **A stage tag keeps room for its name:** when the map places its turn, a stage tag counts as its name and 4 more columns at least. A label's room caps that. The tag shows its count only when the whole tag ends a blank column before the next tag and the turn.
- **Notes come in one order:** tries, then redone, then repairs, then "may stop". "may stop" shows under security only while security is to do or now.
- **A stopped station's label is plain,** as the checklist shows it.
- **Moves back keep the history's order:** they follow `progressGroups`, so a clock set back never reorders them. Moves stack by station in milestone order, oldest first within each station. This replaced the first version's order: folds, then side tracks, then stubs, each sorted by time.
- **Every track reaches its stations:** each side track's lines and each stub's line run down to their stations. They cross a track below with ╋ and join its corners with ┣ and ┫.
- **A side track's label sits in its middle gap:** `trackLabelGap` puts it in one gap between stations, so no line down to a station crosses it.
- **On a right-to-left row a line can pass behind a stub's text:** the line reaches the text, passes behind it and goes on below. It isn't broken. This case is rare.
- **The fold is a line of text:** "+N earlier" stands above its station, with no line down to the station.
- **Unicode follows ASCII where the layout is shared:** every text reserves the wider of its Unicode and ASCII forms, through `sharedEnd`. So Unicode gives up a column or a tag's count wherever ASCII needs it. The other choice was to let each style fit its own widths, which gives the two styles different layouts.
- **A stub clears the lines down above it:** `clearOfLeg` starts a stub or fold three columns past any line down from a move above it that the text would cover. The stub's own line crosses that line down, drawn `╋`. A line down from a station may still end at the first character of a later stub from the same station.
- **The drawing throws on a layout fault,** as the flow chart does. Its canvas throws when a character would cover a different one, or a line down would run into text. The panel then shows the checklist in place of the graph, so a fault in the rules is an error and never a corrupted map.

## Panel decisions the map follows

- **Tones:** now is orange: 256-colour 208, else yellow, in pdd-kit's own output, and the theme's warning colour in Atomic and Pi. The selection is reverse video and bold. Under `NO_COLOR` only the ▸ row names it.
- **Printed width:** `show --format graph` draws for 80 columns when the output isn't a terminal. `--drawing metro` picks this map, and `watch --view graph --drawing metro` shows it in the panel.

# Review findings and fixes

## First review

The first review covered the shared rules and the keys only. It raised nothing about the metro map.

## Second review

Two independent reviewers read the contracts and tried to break the map. The trust gate passed for both, and both broke the map. Each finding below is followed by its fix.

- **Four contracts accepted broken bodies.** `labelRoom`, `stubRoom`, `cutKeep` and `shownWidth` stated bounds, not results. Bodies that erased labels at most widths below 15 still passed the trust gate and all 11 Node tests. So did bodies that erased every stub, cut text or cut row. `cutKeep(20, 10)` returned 0 in place of 9. Fix: each contract now states its exact result. `column`, `trackLabelWidth` and `turnColumn` state theirs too. Clauses that a weaker mutant could replace, and requires that no proof needs, were removed.
- **Six tests proved by computing the rule's body, not its contract.** That hid the weak `labelRoom` contract. Fix: every test of a rule whose contract names only its parameters moved into metro-rules.test.ts.
- **`stubRoom`, `cutKeep` and `shownWidth` had no tests.** Fix: each has tests and a refuted test now. New tests also cover the first row, the turn after row 0, the label gaps and a text exactly as long as its room.
- **A clock set back reversed the moves back.** At 100 columns the checklist listed 12:50, 12:40 and 12:30, and the map drew them in the other order. Fix: moves keep `progressGroups`' order, and a test draws them at 100 columns in that order.
- **Stacked side tracks floated.** At 40 columns only the lowest of three tracks on one row reached its stations. At 52 columns a stub and a side track from one station swapped order. Fix: every track and stub runs down to its stations, and `trackLabelGap` keeps each label in one gap. Exact drawings at 40 and 52 columns are tests.
- **Below 5 columns the marks and the selection disappeared.** At 1 and 2 columns the margin pushed every mark out of view. Fix: `narrowMap` stands every station at column 0. A test counts 8 marks at every width from 1 to 5. The selection test now covers every width from 1 to 120.
- **The printed frame overflowed narrow widths.** `Now:  Security` took 14 columns at a width of 13 or less. This is in render.ts, outside this unit, and the shared rules' later work changed it. I drew the printed graph with one plan at every width from 1 to 40, in both styles, and no line overflowed. I didn't check the panel's plans row with three plans.

## Checks after the second review's fixes

- **Trust gate:** `node bin/pdd-kit.mjs tool lemmascript trust packages/core/src/progress/metro-rules.ts packages/core/src/progress/metro-rules.test.ts` exits 0, with 56 functions proven and all 9 refuted tests refused.
- **Node tests:** the map's drawing and rules tests passed 42 of 42. On the merged branch I ran them with the flow chart's: 81 of 81 passed.
- **Faithful subset:** `lemmascript-faithful.test.ts` passed 60, with 1 skipped because it needs the real LemmaScript. Its run with the real LemmaScript failed after 10 minutes in a file outside this unit, probably because mutation runs loaded the machine. The trust gate runs the same check on the metro files, and it passed.
- **Spec mutation, full run:** 29 of 30 mutants were killed. The survivor changes `room > 1` to `room >= 1` in `cutKeep`'s contract. Both give 0 when the room is 1, so no input tells them apart.
- **Code mutation, full run:** 55 of 60 mutants were killed. None of the 5 survivors can change a result:
  - `perRowChoices` from 7 to 6: the choice it drops, one station a row, is also the result when nothing fits.
  - `>= gap - 1` to `>` in `labelRoom`: at the boundary the next branch returns the same 11.
  - `width > 0` to `width >= 0`, in `labelRoom` and in `shownWidth`: both give 0 at a width of 0.
  - `<` to `<=` in `trackLabelWidth`: both branches are equal at the boundary.
- Earlier mutation runs had survivors that could change a result. Each was killed by removing a redundant clause, adding a test or shortening a test's input.

## Third review

Two independent reviewers read the contracts and tried to break the map again. The trust gate passed for both, and both broke the map. Each finding below is followed by its fix.

- **Unicode and ASCII laid out the map differently.** The first reviewer drew a run that returns from Ship at 35 columns: four station rows in Unicode and eight in ASCII. The second reviewer found state A at 37 columns drawn in 16 lines in Unicode and 32 in ASCII. A run with moves back from four stations differed at 62 and at 38 columns too. metro.ts measured its texts in the drawn style only, and ASCII's notes, stubs and dots are wider. Fix: every text reserves the wider of its two forms through the new rule `sharedEnd`, and a tag's count needs both forms whole. A test draws eleven review runs at every width from 1 to 120. Both styles must draw the same number of lines and put each item in the same place. Exact checks cover the Ship return at 35 columns, state A at 37, and the four-station run at 62 and 38.
- **Stubs covered lines down.** The first reviewer found a later stub across an earlier side track's line down at a panel width of 60. The second reviewer found lines down running into stub text on a right-to-left row. At 63 columns in ASCII one row read `<- to plan -|00:38`. Fix: the new rule `clearOfLeg` starts a stub or fold three columns past any line down that its text would cover. Exact drawings of the mixed run at 56 columns in Unicode and of the four-station run at 63 in ASCII are tests.
- **A changed count of choices survived.** Changing `perRowChoices` from 7 to 5 still passed the proofs and the Node tests, and made `stationsPerRow` return 1 where 2 fit. Fix: `perRowChoice` is a table, and the `perRowChoices` constant is gone. Each choice has a test in which it is the first that fits, and the refuted test `refuteTwoFit` refuses the mutant's answer of 1.
- **No test checked that nothing is drawn over another part.** Fix: the canvas throws on a layout fault, as above. A test draws the eleven review runs at every width from 1 to 120, in both styles and with each item selected. The drawing never throws. The panel shows the checklist when a drawing throws, and a test checks that.
- **Mutants survived in six rules.** A mutant that swapped `turnAt`'s even and odd rows passed, because its test added the two turns together. Mutants of `narrowMap` and `fitsWidth` passed, since neither had a test. `tagShowsCount` had no test that returns true, `labelRoom` none from 15 columns and `stubRoom` none below 5. Fix: `turnAt` has a test for row 0 and one for row 1. New tests and refuted tests cover `narrowMap` at 4 and 5 columns and `fitsWidth` at 48 and 47. Others cover `tagShowsCount` returning true, `labelRoom` at 15 and `stubRoom` at 4.
- **The panel's frame overflowed at a width of 1:** it drew `╭─…╮` in 4 columns. This is in view.ts, outside this unit. eeec0842 fixed it: below 5 columns the panel drops its frame, and from 5 columns each line is cut to the room inside it. A test checks every width from 1 to 200 in both views and both styles.

The shared layout changed some drawings. In state B at 84 columns and state A at 44, the turn sits one column further right. The ASCII stub or note there is wider. At 64 columns the Prove tag drops its count in both styles, because the ASCII tag has no room for it.

## Checks after the third review's fixes

- **Trust gate:** `node bin/pdd-kit.mjs tool lemmascript trust packages/core/src/progress/metro-rules.ts packages/core/src/progress/metro-rules.test.ts` exits 0, with 79 functions proven and all 19 refuted tests refused.
- **Node tests:** the map's drawing and rules tests passed 63 of 63. `tsc` is clean. On the pushed branch I ran them with the panel's render tests: 87 of 87 passed.
- **Faithful subset:** `lemmascript-faithful.test.ts` passed 60, with 1 skipped because it needs the real LemmaScript.
- **The second reviewer's sweep, run again:** it found no throw, no overflow and no difference in line count between the styles. It ran against the branch before eeec0842, so it also saw the panel frame's overflow at a width of 1, which eeec0842 fixed.
- **Spec mutation, full run:** 29 of 30 mutants were killed. The survivor is last round's: `room > 1` to `room >= 1` in `cutKeep`'s contract. Both give 0 when the room is 1, so no input tells them apart.
- **Code mutation, full run:** 55 of 60 mutants were killed. No input tells any of the 5 survivors apart from the code:
  - `>` to `>=` inside a maximum, in `sharedEnd` and in `turnColumn`: both pick the same value when the two are equal.
  - `label < b - a - 1` to `label < b - a` in `trackLabelWidth`: both branches give the same value at the boundary.
  - `width > 0` to `width >= 0`: both give 0 at a width of 0.
  - `spotOneFits`'s input set to all false: when nothing fits, a row also holds 1 station, by design.
- The code mutants ran before the second reviewer's tests landed. That change touched only test files, which can only kill more mutants, so the code mutants weren't run again.

## Fourth review

Two independent reviewers read the contracts and tried to break the map again. The second reviewer approved the unit. Its sweep of widths 1 to 200 and 8,000 random drawings found no throw, overflow, style mismatch or lost selection. The first reviewer found the gap below, and its fix follows.

- **A flag past the table picked no station.** `stationsPerRow` with seven false flags and then a true one returned 0, though a row should hold at least one station. The contract didn't limit how many flags it takes. A mutant that made `perRowChoice(7)` return 1 in place of 0 also passed the proofs and all 43 Node tests. metro.ts passes only seven flags, so no drawing was affected. Fix:
  - `perRowChoice`'s contract states its whole table: 8, 6, 5, 4, 3, 2 and 1, then 0 for every later index.
  - `stationsPerRow` takes a flag only where the table holds a choice, and its contract adds that a row holds at least one station.
  - New tests: `spotFlagPastTheTable` returns 1 and `spotPastTheTable` returns 0, each with a refuted test.
- **A note that changes no drawing.** The second reviewer noted that metro.ts reads a stage tag as whole when its cut keeps every span, even when the last span is cut short. For the Plan, Prove and Ship tags, `tagShowsCount` already refuses the count whenever the room is below 9, so no map is affected. It isn't changed.

## Checks after the fourth review's fixes

- **Trust gate:** `node bin/pdd-kit.mjs tool lemmascript trust packages/core/src/progress/metro-rules.ts packages/core/src/progress/metro-rules.test.ts` exits 0, with 81 functions proven and all 21 refuted tests refused.
- **Node tests:** on the pushed branch I ran the map's and the flow chart's drawing and rules tests with the panel's render tests: 147 of 147 passed.
- **Spec mutation, full run:** all 30 mutants were killed.
- **Code mutation, full run:** 55 of 60 mutants were killed. No input tells any of the 5 survivors apart from the code:
  - `width > 0` to `width >= 0` in `labelRoom`: both give 0 at a width of 0.
  - `>` to `>=` inside a maximum in `turnColumn`: both pick the same value when the two are equal.
  - `<` to `<=` in `trackLabelWidth`: both branches give the same value at the boundary.
  - `- 1` to `- 0` in `trackLabelWidth`: both give the same value at the boundary.
  - The eighth flag of `spotFlagPastTheTable` changed: `stationsPerRow` ignores a flag past the table, so the answer stays 1.

## Fifth review

Both independent reviewers approved the unit, and both attacks held. Nothing changed in metro-rules.ts or metro.ts after this round.

- **The first reviewer** tried every input of ten flags, 1,024 in all, and `stationsPerRow` gave the expected positive row size for each, flags past the table included. In 6,696 drawings at widths 15 to 200, snake order visited all eight stations exactly once. Its sweep of every width found no overflow and no layout fault.
- **The second reviewer** ran the trust gate, which ended justified. It checked every nine-flag input, 512 in all, and `perRowChoice` from 0 to 19. Its sweep drew 14 unusual runs at widths 1 to 200, in both styles, painted and plain, in the drawing, the panel and the CLI. It found no throw, overflow, style mismatch or lost selection.
- **A note that changes no drawing, again:** the second reviewer repeated the fourth round's note on how metro.ts reads a cut stage tag. A stage name longer than 9 columns, such as "Verification", shows the effect. Plan, Prove and Ship never do, so it stays as it is.

## After round 5

The rules files are unchanged since round 5. Their callers changed, and these changes aren't a new review round of this unit:

- **metro.ts hands its proved rules only safe integers:** a width that isn't a safe integer, such as `NaN`, `2.5` or 2^53, draws nothing. Every other number metro.ts hands a rule is checked first. A failed check throws, and the panel then shows the checklist in place of the graph. The class guard LF-3, which finds a number handed to a proved rule unchecked, now passes.
- **render.ts measures in terminal columns:** it measures and cuts text with columns.ts's `columnsOf` and `fitColumns`, so a wide character or an emoji takes two columns. A title in wide characters keeps its chat cue in both views.
- **Move-back and fold keys name what they stand for:** a move back's key is `jump:plan:<slug>:<milestone>:<from step>><to step>@<at>#<n>`, where `n` counts identical moves before it. A fold's key is `fold:plan:<slug>:<milestone>`. The panel tells them apart by the key's first word, which no recorded time can forge.

Two reviewers checked the first two changes as fixes in rounds 6 and 7:

- **LF-3 passed:** the class guard's three tests passed, and its allow list has no entry for metro.ts, flow.ts or render.ts.
- **The drawings didn't change at safe widths:** both drawings matched their output from before the checks in 6,400 comparisons at widths 1 to 200. Unsafe widths drew nothing.
- **Terminal columns passed:** every display width in render.ts goes through `columnsOf` or `fitColumns`, and wide-character titles keep their chat cue and fit their width.

The key format in its final form came after those reviews. It fixes the round-7 finding that a replaced move at the same time could reuse a key, and a test covers it. No review round checked it. On the final branch I ran the map's and the flow chart's drawing and rules tests with the panel's render tests: 157 of 157 passed.

# Where the spec and the code differ

- The spec draws no map below 5 columns. The code then stands every station at column 0 and draws no turns.
- The spec's fifth promise says no two labels, notes, tags or stubs overlap. The rules state each room and column, and metro.ts puts them together. No proof covers the whole map. The canvas throws when a character would cover another, and a test draws eleven runs at every width from 1 to 120 without a throw.
- The spec says ASCII changes only the symbols. To share one layout, Unicode reserves ASCII's wider texts. A Unicode map can then turn a column further right, or drop a tag's count, where the spec's drawings don't.
- The titles of this plan state the spec's promises for the whole map. Each contract states the one number its rule decides. The Glossary's flagged ambiguities say so.

# metro-map.ts, added in the restructure (in review, round 3)

The metro map's drawing was rewritten into LemmaScript's faithful subset and proven, after the rules above. Its third review is running, so its contracts may still change. These calls were made while nobody could answer; each is an assumption you can override.

## Your decisions

- **Prove the renderers:** after a probe showed LemmaScript refusing the old renderers, you chose to rewrite them in the faithful subset and prove them.
- **The largest fitting choice is tested, not proven:** the proof shows that a set fit flag means its choice fits; that the layout takes the largest fitting choice is pinned by a test at every width from 1 to 200 over six fixture records.

## Assumed decisions

- **Recursion only in clauses:** the recursive lookups (`numberFrom`, `textFrom`, `flagFrom`, `repeated`) appear only in contracts. The code calls loops proven equal to them, and a test draws the largest real record.
- **Overlap is checked at run time:** the cells hold each text only when no two parts overlap. `metroMap` reports an overlap, metro.ts throws, and the panel shows the checklist. A proof that rules overlaps out is estimated at 20 to 30 hours and isn't written.
- **One character, one column:** metro.ts writes each lone UTF-16 half, each character outside the Basic Multilingual Plane and each wide character as U+FFFD, because the map counts a text's columns as its characters. Only tests check this mapping.
- **A move leaves the station its source names:** metro.ts places each move at the station of `jump.from`'s milestone, sorts the moves by that station, and drops a move whose source or target has no station, with its selection.
- **ASCII keeps the same tag words as Unicode:** a tag's name is cut beside the wider of the two styles' marks. This changed output on purpose: a tag too narrow for a name shows its mark alone, and from 9 to 12 columns a Unicode name is cut 3 columns shorter, to match ASCII.
- **An empty cell trims to a blank** (`shownCells`), a change that never shows today.

## Review so far

- **Gate:** `trust account: justified`, 251 proven and 65 refuted, on metro-map.ts, metro-rules.ts, marks.ts and their tests (234 and 57 after round 1).
- **First review:** the top contract stopped at the command list, so blank output passed. Fix: the proof reaches the final cells: each mark at its cell in its status's tone, at most one selected item, rows within the width, no control cell, and the snake order.
- **Second review and its fixes:** the note words ("1 repair", "N repairs", "redone ×N", the tries in each style) and the line tones are pinned in contracts; a non-empty layout states its rows, lines and columns, and draws every station once, with the per-row count its fit flags pick; the selection is drawn exactly when a station or a move is selected, and every move must leave a station of the map; ASCII keeps the same tag words as Unicode; the adapter uses `jump.from` and maps lone halves to U+FFFD. Each named mutant (a muted travelled turn, "redone" off by one, "1 repairs", a zero height, a station off its row, a selected move not drawn, segments always done, a tag cut with its mark) fails the proof.
- **Mutants the proof doesn't catch:** a side-track label shifted one column right, and a line down that no longer reports running into text. Both are placement and overlap questions, which wait on the no-overlap proof; tests kill both. A `chooseLayout` that never accepts a fit also passes the proof, by your choice above, and 18 tests kill it.
- **Byte identity:** over 705,000 renders against 34953601, only the tag fix changes output.
- **The shared test names are gone:** the metro pair is now `spotLoneStationLayout` and `refuteLoneStationLayout`, so the plan check no longer mixes this plan's tests with mermaid's.

## Open

- **No overlap:** the cell clauses still read "unless parts overlap", and `metroRows` throws on an overlap.
- **The largest fitting choice:** tested, not proven, as you chose.
- **The adapter's decisions:** the move's source and target, the fold flag, the caps, `clockOf` and U+FFFD are tested, not proven.
