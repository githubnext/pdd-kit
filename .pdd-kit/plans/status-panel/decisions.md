Status: draft

# Intent review: the question for you

**Does this plan match what you meant?** Not answered yet.

It covers the panel's selection, modelled in TLA+ and checked by TLC on bounded runs:

- **Behavior:** g switches view and keeps the selected item; moves back and +N earlier folds are selectable; Enter on a fold opens or folds it and keeps the selection; a reload keeps a surviving selection, else selects the last step.
- **Conditions:** at most five moves back, two folds in a smaller configuration, no liveness, and the MaxReads3 stress configuration not run.
- **Scope:** the model of `progressPanel`; a replay of the real Atomic and Pi handlers agreed on 124 traces. Your earlier answer for #648 stands for the preview cache.
- **Trust limits:** the model's fidelity to view.ts rests on the replay.

Answer with one of:

- **Matches my intent**
- **Change the intent**: name the promise to change.
- **Explain or simplify**: another example or a diagram, with the same promises.
- **Review the formal spec**

You chose to give one intent review, on these restructured plans. Start with the `pdd-graph` plan: it lists the seven entrypoints, says for each what is proven, modelled, tested only and trusted, and names the unit plans below it. Your answer goes in this file; the plan stays a draft until then.

# Intent review for #648


**Matches my intent.** The maintainer confirmed the following scope for [#648](https://github.com/githubnext/pdd-kit/pull/648).

Only the latest read for a recording can update its cached preview. A read for another recording keeps its own cache entry.

## Limits

Keep the selection when its exact row key remains. Moving an answer to another index can change its key. Model checks use bounded interactions and synthetic transcripts.

# Assumed decisions for /pdd-graph

These calls cover the graph view, moves back and folds. Nobody has reviewed them yet. Each one is an assumption you can override.

- **One linked move back:** jump5 has a place in the chat and the other moves back have none. Enter on jump5 reads its chat, and p pastes its link. The contracts step holds jump5's entry, so it links to the same place. Only lists with five moves have a linked row, which keeps the check to about two million states.
- **Tab has no event:** while a plan is shown, Tab only starts a load of another plan. The model already lets a load of any record finish at any time, so Tab adds no state of its own. While a quick check is shown, Tab does nothing: the panel shows the quick check, and Tab moves between plans only while a plan is shown.
- **Loads show the folds they read:** a load shows the open folds it read before its last await. A load that read before the latest Enter on the fold shows them as they were. Any number of loads can be in flight, so such a stale load can follow any Enter on the fold.
- **Five moves back:** the panel shows a milestone's three most recent moves back. A fold needs a fourth, and a selected move back that a newer one folds needs a fifth.
- **Default selection skips moves back:** when the selected key is gone after a reload, the panel selects the last step that is neither an answer nor a move back. A fold counts as a move back. Without a step, it selects the first row.
- **The graph names every selection:** a selected setup or quick check row shows the checklist's pointer at the top of the graph. A selected plan item or answered question gets a pointer row under the drawing, named as the checklist names it.

# Round 3 of review

A reviewer showed that the model let a load finish with the folded list after Enter on the fold, with every rule passing. The model now ties each load to the folds it read, and the new rule checks that the load that Enter starts shows the older moves. The reviewer also found that every move back was unlinked, while the real panel opens and pastes a linked one. The model and the replay now include jump5 with a place.

- **Stress check unchecked:** the larger check, `stress/MaxReads3.cfg`, with three fresh linked openings, did not finish this round. A 25-minute timeout stopped it on a loaded machine. Its result is unknown.
- **Liveness not checked:** the model states no fairness. No check shows that the load Enter on the fold starts eventually finishes, or that any read does.

# Round 4 of review

- **Model header out of date:** the replay failed because the model's header named `view.ts:383-510`, and `progressPanel` had moved to `393-520`. Every `src:` line still matched. The header now names the lines where `progressPanel` is, and the replay checks the header and every `src:` line.
- **Cues that didn't match the action:** a +N earlier fold said "chat" although Enter only opens it, and the graph's selected row hid "chat" on a move back with a place. The fold no longer says "chat". The graph's selected row says "chat" when the selected item has a place, as the checklist does.
- **Idle checklist cue:** an empty checklist hid "g graph", while the empty graph named "g checklist". A fix in round 5 makes both views name the other view's key when nothing can be chosen, and the replay checks it.

# Round 5 of review

- **A replaced move back passed its selection on:** deleting the selected 12:04 move back from the record moved the pointer to the 12:06 move back, not to the default step. A move back's key used its place in the history, so another move back took it. A move back's key is now `plan:<slug>:jump:<index>@<at>`, which names its entry. The model names each move back on its own, so it needed no change.
- **One fold in the model:** the real panel keeps two milestones' folds open at once, but the model had one fold. A mutant that closed the prior fold when Enter opened the next passed TLC and the stories. The model now has a list, Two, with a second fold, `fold2`. A new rule says Enter on one fold leaves every other fold as it was. MCStatusPanelFolds checks it, the stories open both folds, and a refuted test claims that opening `fold` closes `fold2`. The replay opens both folds in Atomic and Pi and then selects `back1`, which only a still-open `fold2` shows. The mutant now fails the fold check, the stories and the replay.
- **Tab during a quick check:** with two plans and a quick check shown, Tab returned true and changed nothing. Tab is now not taken while a quick check is shown.
- **Two folds are checked in a smaller configuration:** reading Two in MCStatusPanel grew it from 2.0 million to 9.1 million states. So `Records` is a constant. MCStatusPanel reads the ten records it read before, and MCStatusPanelFolds reads the empty list, the answer, four moves back and Two, in 134,584 states. Two folds are not checked together with the quick recordings or the linked move back.
- **Stale loads only for one fold:** the model has stale loads only for the lists with one fold. They show `fold` open or folded once Enter has opened it. A load in flight across an Enter on `fold2` is not modelled.
- **Still unchecked:** the larger check, `stress/MaxReads3.cfg`, did not run this round. The model states no fairness, so no check shows that a load or a read eventually finishes.

# Round 6 of review

- **A move back passed its selection to another one:** two revisions that replaced a move back at the same index and time gave both the same key, so the pointer moved to a different move back. Inserting an earlier entry changed the key of a move back that hadn't changed. A move back's key is now `plan:<slug>:jump:<milestone>><to>@<at>#<n>`: the milestone it left, the one it went back to, its time and how many identical moves came before it. The model names each move back once and keeps its name across reloads. The new key keeps that assumption true for the records the model and the replay use.
- **Two quick Tabs moved one plan on:** two Tabs before either load finished both returned true, but the panel moved on once, because each Tab started from the plan last shown. Each Tab now moves on from the plan the last Tab chose. The model still has no event for Tab, because the plan Tab chooses is not in its state. The plan lists the next plan as an assumption that a test of the running panel checks.
- **The first answer was not checked:** the model had one answer, so a mutant that selected the last row when no step remained passed every check. The model now has a second answer, Size, without a place, and the selection rule requires the first row when only answers and moves back remain. A test and a refuted test cover it, and the mutant fails MCStatusPanel and the stories.
- **Loads after closing:** the model never let a load finish after the panel closed, so the code's closed guard went unchecked, and the selection rule required a load to change the rows even then. A load in flight can now finish after disposal, and the selection rule keeps the rows and the selection while the panel is closed. A test and a refuted test cover it, and a mutant without the guard fails MCStatusPanel and the stories.
- **Other fixes in the code:** the panel measures text in terminal columns, so a linked row keeps its "chat" cue with wide characters. One blank line comes before the record note. Atomic and Pi read the Kitty forms of g and Tab.
- **Row count:** the plan said a list holds zero to eight rows. Two holds up to fifteen, and the plan now says so.
- **Still unchecked:** the larger check, `stress/MaxReads3.cfg`, did not run this round. The model states no fairness, so no check shows that a load or a read eventually finishes.

# Round 7 of review

This was the panel's fifth and last allowed review round. Neither reviewer approved, and no round had both reviewers approve. The fixes below are tested and checked, but no reviewer has reviewed them.

- **A replaced move back passed its selection on (first reviewer):** replacing a selected move from plan.review to plan.spec with one to plan.check at the same time reused its key. Inserting such a move before the original changed the original's count and also took its selection. A move back's key is now `jump:plan:<slug>:<milestone>:<from step>><to step>@<at>#<n>`, which names the recorded steps it went from and to.
- **Enter mistook a move back for a fold (first reviewer):** the panel looked for `:fold:` anywhere in a key, so a record whose time held that text made a move back act as a fold. A fold's key is now `fold:plan:<slug>:<milestone>`, and the panel tells the two apart by the key's first word.
- **An unlinked preview could show another row's chat (second reviewer):** a mutant that gave an unlinked preview the next job's ticket passed every check, so another row's read could mark it found. The spec now requires ticket 0 on an unlinked preview, and Escape clears the card to no chat and ticket 0. RejectWrongSteps rejects the wrong step, and the mutant now fails MCStatusPanel and MCStatusPanelFolds.
- **A read could stop at its root step (second reviewer):** a mutant that ended every read at its root step passed MCStatusPanelFolds. Cache now requires a root step to move its job to the read. RejectWrongSteps rejects the wrong step, and the mutant now fails both configurations.
- **Tab after the chosen plan left the record (second reviewer):** after Tab chose a plan that then left the record, the next Tab stayed on the plan shown. Tab now moves on from the plan shown when its last choice is gone. A test of the running panel checks it.
- **Other keys in Kitty form (second reviewer):** Atomic and Pi now read j, k, p and q through their key matcher, and p is the panel key paste.

What stays unchecked:

- The larger check, `stress/MaxReads3.cfg`, did not finish in round 3 and has not run since.
- Liveness: the model states no fairness, so no check shows that a load or a read eventually finishes.
- Two folds are checked only in MCStatusPanelFolds, not together with the quick recordings or the linked move back.
- Stale loads are modelled only for the lists with one fold.
- A run of Tabs has no event in the model. It is a Trusted Computing Base entry that tests of the running panel check.

Still open: an answered question without a link previews as "This step was recorded before pdd-kit kept links to the chat." It says step although the row is an answered question. The words come from `placeChat` in `chat-preview.ts`, which /pdd-status shares.

# In the restructure

- status-panel is the TLA+ model under the `pdd-graph` plan's entrypoints 1, 2 and 3. Its model didn't change. Its own plan still lists those three host entrypoints; the `pdd-graph` plan adds each one's chain to the proven units and the gaps.
