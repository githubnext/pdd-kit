Status: draft

Round 5, the last allowed review round for this unit, is done. No round had both reviewers approve the plan. In round 5 both reviewers found the rules themselves held, and both found faults in render.ts, the code that calls them. Those fixes are in the caller code, and tests cover them, but no reviewer has checked them again. The panel's next review round checks them as fixes.

# Intent review: the question for you

**Does this plan match what you meant?** Not answered yet.

It covers the shared facts every view shows, proven with LemmaScript for every history:

- **Behavior:** each milestone's status; its moves back, how often it was redone, repaired and tried; the groups and items the checklist and every drawing show (`progressGroupsOf`); the plan in focus (`focusIndex`); and every move back for the Mermaid chart (`allMoves`).
- **Conditions:** only plan steps count, a move counts only when `transitionRefusal` allows it, and a loop's tries count only its current round.
- **Scope:** graph-rules.ts. render.ts's `progressGroups`, which reads the record into these rules, is tested, not proven.
- **Trust limits:** no clause says a drawing shows these items; tests check that in each drawing's adapter.

Answer with one of:

- **Matches my intent**
- **Change the intent**: name the promise to change.
- **Explain or simplify**: another example or a diagram, with the same promises.
- **Review the formal spec**

You chose to give one intent review, on these restructured plans. Start with the `pdd-graph` plan: it lists the seven entrypoints, says for each what is proven, modelled, tested only and trusted, and names the unit plans below it. Your answer goes in this file; the plan stays a draft until then.

# Assumed decisions

These calls were made while nobody could answer. Each one is an assumption you can override.

## How the rules were made

- **Code and contracts together:** the rules' code was written with its contracts, before anyone approved a plan, because the run had to go on unattended. Two independent reviewers then read the contracts and tried to break them, and the contracts changed after their findings, as listed below.
- **Tests from the intent alone:** the first 14 tests of the rules were written from the intent by a writer who never saw the contracts.
- **The per-unit gate proves the unit:** `pdd-kit tool lemmascript ready` fails in this repository, because `scripts/tools/lean/smoke` has a lakefile and no `lean-toolchain`. The trust gate for graph-rules.ts proves the unit. The ready check's failure is a fault in the repository, not in these rules.
- **No merge to main:** the work is on the branch `feat/pdd-graph`, in a draft pull request, because of the code freeze.

## What the rules count

- **Inputs are plain arrays the panel already has:** each plan entry's milestone (`milestoneOf`), whether the move into it is allowed (`transitionRefusal` returns ""), and whether it is a repair. Only plan steps count. A setup or quick-check step in a hand-edited history is left out.
- **Only an allowed move is a move back:** a move counts only when `transitionRefusal` allows it. Otherwise a record edited by hand could draw an impossible move, such as from `proved` back to `prove.implement`.
- **"Redone ×N" counts moves back into the milestone.** Moves back out of it don't count.
- **Repairs count from the last entry in planning:** the "N repairs" note counts the `prove.repair` entries after the last entry on milestones 0 to 4, as the spec's data model says.
- **A finished loop's tries come from its last recorded step:** "N tries" is the try of the loop's last step, so a round that started over counts its own tries, not its longest.
- **A finished loop shows its last try when it says something:** render.ts shows the last try when it is above 1, or when the loop's step was recorded more than once, so a restart that ends at try 1 shows "1 try". A single clean review at try 1 shows no tries note. Tests in progress-render.test.ts cover each case.
- **A history that skips the loop in a later round keeps the earlier round's tries.** The rule reads the last recorded step of the loop in the whole history.
- **Three moves back show, and older ones fold:** a milestone shows its three most recent moves back. The older ones fold into one "+N earlier" row. The proven `foldStart` decides where the fold ends, and render.ts splits the moves around it.
- **The recursive helpers stay exported but unused at run time:** `jumpsInto`, `jumpsOutOf`, `roundStart`, `repairsBetween` and `lastTryIn` say what the contracts mean. They stay exported, with a comment that the code calls the loops instead. The tsconfig setting `noUnusedLocals` refuses a function that only `//@` comments use. LemmaScript 0.6.19 has no proof-only functions: a contract may call only a `//@ pure` function, and a pure function can't loop. Each stops at `n <= 0`, so a negative count can't recurse forever. A direct caller with 25,000 or more entries can still run out of stack. This is a known limit.
- **Checklist words join with commas:** extras follow the status words with commas, as the checklist already does: "done, redone ×2" and "now, try 1 of 10, 2 repairs". The spec's sketch used "·". A move-back row reads "↩ back to the contracts   14:02", in UTC hours and minutes, as chat previews show times.

# Review findings and fixes

Two independent reviewers read the contracts and tried to break them, in five rounds. Each finding below is followed by its fix.

## First review

- **`isJump` had no contract.** A changed body that made `isJump([], 0)` return true still passed. Fix: `isJump` now promises its rule exactly, with `<==>`.
- **The exported recursive helpers had no contracts, and three crashed on a negative count.** Fix: each helper stops at `n <= 0`, its count is a whole number from 0 up in the proof, and a comment says the code calls the loops instead.
- **The view could draw a move that the record's rules refuse,** such as `proved` back to `prove.implement`, which has the same milestones as an allowed move. Fix: the rules take `legal`, built from `transitionRefusal`, and a refused move is no move back. Two new tests show both cases.
- **A loop's tries ignored a restart:** tries 1, 2, 3, then 1, 2 showed "3 tries". Fix: `lastTry` returns the last recorded step's try, and its tests cover the restart.
- **A hand-edited history with a setup step drew a move back to milestone -1.** Fix: render.ts keeps only plan steps before it builds the arrays.
- **The milestone status tests ran the body, not the contract.** Deleting every `ensures` of `milestoneStatus` still passed. Fix: its four tests moved to graph-rules.test.ts, where they hold through the imported contract.
- **Six lines were outside the subset that LemmaScript translates faithfully,** so the repository's faithful-subset test failed. Fix: the reads and subtractions got explicit bounds, and the unstarted test names its -1 in a constant.
- **render.ts wrote 3 in place of `shownJumps` and computed the fold itself.** Fix: render.ts splits the moves around `foldStart`.

## Second review

- **One reviewer approved, and its attack held.** It found every entrypoint's result fixed by its contract.
- **The other reviewer's attack held on the rules.** It compared them with an independent count over 335,923 histories and all 288 status inputs, and found no difference.
- **A restart that ends at try 1 showed no tries.** render.ts showed tries only above 1. Fix: render.ts shows "1 try" whenever the loop's step was recorded more than once.
- **The exported `roundStart` crashed on 25,000 entries.** Fix: none in the code. The helpers are documented as unused at run time, and the limit for a direct caller stays a known limit.
- **An open fold of one move read "fold the 1 earlier moves back".** Fix: it now reads "fold the earlier move back", and a test checks both forms.

## Third review

- **`roundStart` had no contract of its own.** A changed body that returned 1 for an empty history, in place of 0, still passed. Fix: `roundStart` now promises that the round starts within the first `n` entries and the history, right after an entry in planning. Lean proves its two promises with `roundStart_le_size` and `roundStart_planning` in graph-rules.spec.lean. The changed body now fails its proof.
- **`roundStart`'s tests can't go through an import.** The gate refuses to import a function with a `//@ type nat` line, so its contract pins the out-of-range answer by itself.
- **The exported `roundStart` still crashes on 25,000 entries.** Fix: none in the code. Keeping the recursive helpers exported is an assumed decision, listed above, which you can override.
- **The renderer held.** The restarted "1 try", the refused move and a clock that went back all showed as they should.
- **The other reviewer approved, and its attack held.** Changing `< 5` to `< 6` in `roundStart` and `repairCount` passed the Node tests, but the trust gate refused it. Fix: the new test `spotCodeEntryIsNotPlanning` pins that an entry on writing the code and its proof isn't planning, so a repair before it still counts.
- **The plan said no test covers "1 try" after a restart.** Fix: the plan now shows the renderer's test of the tries note as a scenario.

## Fourth review

- **One reviewer approved, and its attack held.** Its reference matched every one of 400 status inputs and 2,000 random histories.
- **The other reviewer found that an always-zero `roundStart` met its contract.** The real `roundStart([4], 1)` returns 1, so the contract allowed a wrong answer. Fix: the contract now fixes the one answer. No entry from the start up to `n` is in planning, and `n` outside 1 to the history's length gives 0. Lean proves the two new promises with `roundStart_after` and `roundStart_outside` in graph-rules.spec.lean.
- **Round 5 checked this fix.** The trust gate passed on graph-rules.ts with its test file, and both reviewers found the rules held.

## Fifth review

- **Both reviewers found that the rules themselves held.** One matched an independent count over 10,000 histories. The other found no difference over all 400 status inputs and 5,000 random histories, and the trust gate passed with the test file.
- **Both found that a finished loop recorded once at a later try showed no tries.** A record with `plan.review` at try 4, then `plan.write`, showed only "done". render.ts counted the loop's entries, not the recorded try. Fix: render.ts shows the last try when it is above 1 or the step was recorded more than once. The test "a finished loop recorded once at a later try shows that try" covers it.
- **One reviewer found that a move back's key reused a history position across reloads.** Deleting the selected 12:04 move back moved the pointer to a different 12:06 move back. Fix: the key is `plan:<slug>:jump:<index>@<at>`, so a replaced entry can't pass its selection to another move. The test "a move back's key names its entry, so a record that replaces that entry never hands its selection to another move" covers it.
- **No reviewer has checked these two fixes.** They are in render.ts, not in graph-rules.ts. The panel's next review round checks them as fixes.

## After round 5

These changes are in render.ts, the code that calls the rules. graph-rules.ts and its tests are unchanged. The panel's sixth and seventh review rounds checked them as fixes, where those rounds came after them.

- **The four-tries fix from round 5 held.** The sixth-round reviewer checked that a finished loop recorded once at try 4 shows "4 tries".
- **render.ts hands the rules only safe whole numbers as indices.** It checks each index before the call, and the class guard LF-3 passes. Both seventh-round reviewers checked it: LF-3's three tests passed.
- **A move back's key names its recorded steps.** The sixth-round reviewer found that the key `plan:<slug>:jump:<index>@<at>` still moved the selection on reload. A move replaced at the same place and time kept the key, and an entry added earlier changed it. The key then became `jump:plan:<slug>:<milestone>:<from step>><to step>@<at>#<n>`, and a fold's key `fold:plan:<slug>:<milestone>`.
- **The seventh round checked that key in its earlier form.** One reviewer found it held. The other found that a move replaced at the same time still kept its key, and that a recorded time holding ":fold:" made Enter treat a move back as a fold. Fix: the key names the move's steps, and the panel tells folds from moves by the key's start. The test "a move back's key names its steps, so a different move at the same time never takes over its key, and no recorded time can make it a fold's" covers it. No reviewer has checked this last fix.
- **render.ts measures widths in terminal columns.** The sixth-round reviewer found that a selected title of wide characters lost its chat cue in the checklist, because widths counted characters. A seventh-round reviewer checked every width in render.ts and found that wide titles keep their cue in both views.

# Promises left to the caller

The spec's first promise, that both views show the same items, isn't a rule of graph-rules.ts. Both views read render.ts's `progressGroups`, and tests check that each drawing shows its items once, in that order. The plan lists render.ts in its Trusted Computing Base.

# Added in the restructure: the groups, the focus and every move back

`progressGroupsOf`, `focusIndex` and `allMoves` joined graph-rules.ts in the renderer rewrite. The plan now shows them as entrypoints 8 to 10. These calls were made while nobody could answer; each is an assumption you can override.

## Assumed decisions

- **The groups core lives in graph-rules.ts:** another file can't import graph-rules' counts as proven, because their contracts name helpers with `//@ type nat` parameters that LemmaScript 0.6.19 can't carry into an importing file. render.ts keeps a thin adapter that flattens the record.
- **Where the spec's Mermaid sample and the code disagreed, the code follows the spec:** a loop's tries count only the current round. The reviewers' round starts where the plan last went from proving, or from approval, back into planning by an allowed move. A refused move starts no round. This reversed an earlier choice that a restarted loop shows its tries.
- **One policy for unsafe input:** unsafe tries, an unsafe recorded try, or a slug or time holding a lone surrogate drop the plan and keep the setup. Displayed titles and notes get U+FFFD. Times, slugs and backends reach the rules through `leanText`, so two texts stay apart.
- **The last record wins:** two plans with one slug keep the last, and two setup entries for one backend keep the last, as the record's writer does.
- **The focus by time:** `focusPlan` ranks plans by their last plan step's time as a whole number; a time that doesn't read ranks lowest. Only plan steps move a plan.
- **A move back's key** is `jump:plan:<slug>:<milestone>:<from step>><to step>@<at>#<n>`, and a fold's `fold:plan:<slug>:<milestone>`. Both are proven in `moveItems`'s contract.
- **allMoves's contract names its promise:** its comment was a note; the restructure made it the sentence of its invariant, a comment-only change.

## Review so far (five rounds, closed)

- **Gate:** the trust gate on graph-rules.ts, marks.ts and mermaid.ts was justified with 184 proven and 76 refuted after the fifth round's fixes; 7 of 7 hand mutants failed, 648 scoped tests passed and the class guards held.
- **Rounds 1 to 4** found self-equal helper contracts (now exact: `foldKey` and `isMoveKind` state their results), the reviewers' round not restarting after approval, refused moves starting a round, chat targets unpinned through the filtered history, lone surrogates reaching Lean, a duplicate plan slug trapping Tab, and a move's clock taken from the filtered index. Each fix has a proof test or a Node test.
- **Round 5 was the last;** its fixes weren't reviewed again.
