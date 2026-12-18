Status: draft

# Intent review: the question for you

**Does this plan match what you meant?** Answered: **Matches my intent** ([chat, 18 Dec 20:31 UTC](pdd-chat:pkf4f827ed?at=2026-12-18T20%3A31%3A07.283Z&atomic=01a2672b-569d-7dc0-a639-1815b28947ec)). The answer covers this plan's layout and its seven entrypoints, with what each one has proven, modelled and only tested.

The plan stays `Status: draft`. A plan is ready to prove only when both reviewers approved it in the same round. Both approved watch-keys, metro-layout's rules and marks. For graph-rules, graph-renderers, metro-map, compact-layout, flow-layout and status-panel, the last round's findings are fixed and tested, but no later round reviewed them.

This is the top plan for /pdd-graph. It covers the seven entrypoints the hosts register and, for each, the chain from the host down to the proven units:

- **Behavior:** /pdd-graph and /pdd-status in Atomic and Pi open one panel on the graph or the checklist; OpenCode lists the same items; `show --format graph` prints the drawing; `show --format mermaid` prints the Mermaid chart; `watch` opens the panel in a terminal, and Claude Code's /pdd-graph shows the printed graph in a pane; the agents' skills relay `show`'s output.
- **What is proven:** the items, the focus and every move back (graph-rules); the marks and the Mermaid chart (graph-renderers); the metro map and its rules (metro-layout); the flow chart's rules (flow-layout); the compact line and the switch rule (compact-layout, closed); the keys watch reads (watch-keys).
- **What is modelled:** the panel's selection, view switch, folds and reloads, in TLA+ (status-panel).
- **What is only tested:** every adapter (render.ts's `progressGroups`, metro.ts, flow.ts, compact-drawing.ts and its row assembly, graph.ts), view.ts's sizes for the switch rule, the metro layout's largest fitting choice, the flow chart itself (which checks each number it hands a proven flow rule, as the class guard LF-3 asks), key decoding in Atomic and Pi, the skill files.
- **What is trusted:** the hosts' TUIs and dialogs, the terminal, the agent's model when it relays, and how a viewer draws Mermaid.
- **Honest gaps:** no clause says a drawing shows the checklist's items (spec §5.9 promise 1); the metro map's no-overlap is a run-time check, not a proof; the metro layout's largest fitting choice and metro.ts are tested only; the flow chart isn't proven; the switch rule's inputs are tested only.

Answer with one of:

- **Matches my intent**
- **Change the intent**: name the promise to change.
- **Explain or simplify**: another example or a diagram, with the same promises.
- **Review the formal spec**

You chose to give one intent review, on these restructured plans. An answer here covers the layout and the seven entrypoints; each unit plan's decisions.md asks the same question about its own contracts.

# Your decisions

These are the calls you made; the plans follow them.

- **Seven entrypoints:** count the entrypoints the hosts register, not the 46 rule functions, with the rule functions as proven helpers under each.
- **One intent review, on the restructured plans:** the earlier five plans stayed drafts without an answer.
- **Prove the renderers:** rewrite them into LemmaScript's faithful subset and prove them; progressGroups first, then metro and flow; decide graphPanelRows after.
- **The compact line:** a bare metro line of marks, the current station labelled, moves back as hooks ↩×N above their station, stage names below; chosen by the room the panel has, and `--drawing compact` forces it. The compact box drops the record note; nothing more for a move's origin; the label stays on the run's station.
- **The flow chart ships tested:** its proof continues in a follow-up pull request.
- **Copilot rejects Gemini models:** the second reviewer became Grok 4.7 for the remaining rounds.
- **Use the impeccable skill** for every visual design of the panel.
- **Metro closes with its run-time overlap check and tests:** no proof that parts never overlap.
- **Make the remaining calls without asking:** each is listed under the assumed decisions, which you can override.

# Assumed decisions

These calls were made while you couldn't answer. Each one is an assumption you can override.

- **The layout:** one top plan (this one) with the seven entrypoints, and seven unit plans beneath it: graph-rules, graph-renderers (marks.ts and mermaid.ts, under the slug the progress record already uses), metro-layout, flow-layout, compact-layout (the name the spec's §5.9 gives), watch-keys and status-panel. The five earlier plans were reused and extended, not duplicated.
- **The top plan cites, the unit plans prove:** the top plan shows no contract of its own, since its entrypoints have none. Each proven unit appears in its Trusted Computing Base as a piece another plan proves, with its gate's counts. A formal group here would make the plan check ask for every test of every unit again.
- **Claude Code's pane under watch, as you grouped it:** the pane actually runs `show --format graph`, so its chain is entrypoint 4's. The plan files it under entrypoint 6 and says so.
- **Every unit is closed:** metro-map.ts, compact-rules.ts and compact.ts finished their reviews, so no section carries a "may change" line.
- **Same items in every drawing (spec §5.9 promise 1):** tests check the adapters now. A proof that ties each drawing to `progressGroups`' items is a follow-up.
- **The switch rule's inputs:** view.ts's measures of the tallest box and its cuts stay tested. A proof is a follow-up.
- **`g` and Tab in `watch`:** watchAction's proofs and the panel's tests cover them separately. An end-to-end test that presses them is a follow-up.
- **OpenCode, Amp and Copilot's extension:** /pdd-graph waits until each agent's drawing surface is checked against its release (spec §9).
- **What the proofs assume:** a model relays `show` unchanged, a viewer draws Mermaid as written, and the TLA+ model stops at five moves back and two folds, with no liveness property.
- **The comment in graph-rules.ts (11be7da5) stays:** `plan check` needs it to place allMoves's tests under an invariant.
- **Test runs for this restructure:** 373 Node tests of the progress drawings, panel and rules passed on 34953601, and 477 after the merge of 4aac2b35. The Atomic and Pi extension tests and OpenCode's dialog tests passed (28, 2 skipped for an unbuilt native module) once the worktree's own core was linked; run from the worktree without that link, they resolve the main checkout's core and fail. The three /pdd-graph plugin tests passed. No Lean gate and no TLC run was repeated: the gate counts come from the runs recorded during the work.

# After merging origin/feat/pdd-graph at 4aac2b35

- **Metro, round 2's fixes:** the gate is at 251 proven and 65 refuted; the metro-layout plan shows the new contracts (rows, lines and columns in the map, every station drawn once, the selection exactly when picked, the note words, the turn tones, the shared tag words). Open: no overlap (two placement mutants survive the proof; tests kill them) and the largest fitting choice (tested, not proven, by your choice). Metro then went into review round 3.
- **Compact, closed:** one reviewer approved round 2 and the other's fixes are in; the gate is at 155 proven and 52 refuted. Open: row assembly in the adapter, tested.
- **Flow, LF-3:** flow-chart.ts checks each number before it calls a proven flow rule.
- **Test runs after the merge:** 477 Node tests of the progress drawings, panel and rules passed; the Atomic, Pi and OpenCode tests passed (28, 2 skipped for the unbuilt native module) with the worktree's own core linked; the three /pdd-graph plugin tests and the one-plan-per-slug test passed.

# Metro round 3, closed

- **Metro is closed:** round 3's fixes are proven, and every round-3 mutant fails. The gate on metro-map.ts, metro-rules.ts, marks.ts and their tests is justified with 271 proven and 70 refuted (251 and 65 after round 2). The metro-layout plan has no "in review" lines.
- **What round 3 added:** the selected move's words and column are in the contract, and whatever is selected shows at least one character in the selected tone; every note's words, slot, cell and tone are pinned, so "may stop" can't be dropped; `metroMap` requires every move that isn't a fold to go back to a station, and every station to be one of the eight milestones, which metro.ts now ensures by leaving out the rest with their selection; each row's track lines are stated.
- **A trade-off you can overrule:** a note longer than its room is cut at the same point in both styles, beside the wider of its two symbols, so both styles keep the same words. At 100 columns the tenth security try reads "⟲ 10 of …" in Unicode and "try 10 of ." in ASCII: the words match, but neither shows the cap. The full "try 10 of 10" still shows in the Now line, the checklist and the selected row, and spec §5.5 says a note longer than its room is cut at the same point in both styles.
- **Still open, all tested:** no overlap (the cells hold each text only when no two parts overlap; metro.ts throws and the panel shows the checklist), the largest fitting choice (tested, not proven, as you chose), and the metro.ts adapter (its move source and target, the dropped items, the fold flag, the caps, the clock and U+FFFD).
