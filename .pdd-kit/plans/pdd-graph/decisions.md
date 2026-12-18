Status: draft

# Intent review: the question for you

**Does this plan match what you meant?** Not answered yet.

This is the top plan for /pdd-graph. It covers the seven entrypoints the hosts register and, for each, the chain from the host down to the proven units:

- **Behavior:** /pdd-graph and /pdd-status in Atomic and Pi open one panel on the graph or the checklist; OpenCode lists the same items; `show --format graph` prints the drawing; `show --format mermaid` prints the Mermaid chart; `watch` opens the panel in a terminal, and Claude Code's /pdd-graph shows the printed graph in a pane; the agents' skills relay `show`'s output.
- **What is proven:** the items, the focus and every move back (graph-rules); the marks and the Mermaid chart (graph-renderers); the metro map and its rules (metro-layout; metro-map.ts in review); the flow chart's rules (flow-layout); the compact line and the switch rule (compact-layout, in review); the keys watch reads (watch-keys).
- **What is modelled:** the panel's selection, view switch, folds and reloads, in TLA+ (status-panel).
- **What is only tested:** every adapter (render.ts's `progressGroups`, metro.ts, flow.ts, compact-drawing.ts, graph.ts), view.ts's sizes for the switch rule, the flow chart itself, key decoding in Atomic and Pi, the skill files.
- **What is trusted:** the hosts' TUIs and dialogs, the terminal, the agent's model when it relays, and how a viewer draws Mermaid.
- **Honest gaps:** no clause says a drawing shows the checklist's items (spec §5.9 promise 1); the metro map's no-overlap is a run-time check, not a proof; the flow chart isn't proven; the switch rule's inputs are tested only.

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

# Assumed decisions

These calls were made while you couldn't answer. Each one is an assumption you can override.

- **The layout:** one top plan (this one) with the seven entrypoints, and seven unit plans beneath it: graph-rules, graph-renderers (marks.ts and mermaid.ts, under the slug the progress record already uses), metro-layout, flow-layout, compact-layout (the name the spec's §5.9 gives), watch-keys and status-panel. The five earlier plans were reused and extended, not duplicated.
- **The top plan cites, the unit plans prove:** the top plan shows no contract of its own, since its entrypoints have none. Each proven unit appears in its Trusted Computing Base as a piece another plan proves, with its gate's counts. A formal group here would make the plan check ask for every test of every unit again.
- **Claude Code's pane under watch, as you grouped it:** the pane actually runs `show --format graph`, so its chain is entrypoint 4's. The plan files it under entrypoint 6 and says so.
- **Units in review keep their sections:** metro-map.ts, compact-rules.ts and compact.ts have their sections now, each invariant with a `Still open:` line saying the contracts may change.
- **Test runs for this restructure:** 373 Node tests of the progress drawings, panel and rules passed on 34953601. The Atomic and Pi extension tests and OpenCode's dialog tests passed (28, 2 skipped for an unbuilt native module) once the worktree's own core was linked; run from the worktree without that link, they resolve the main checkout's core and fail. The three /pdd-graph plugin tests passed. No Lean gate and no TLC run was repeated: the gate counts come from the runs recorded during the work.
