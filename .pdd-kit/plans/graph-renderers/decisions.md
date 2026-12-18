Status: draft

# Intent review: the question for you

**Does this plan match what you meant?** Not answered yet.

It covers the marks every view shares and the Mermaid chart, proven with LemmaScript for every input:

- **Behavior:** each status's mark in Unicode and ASCII, each milestone's short name and label; the Mermaid chart: a node per station (a diamond for the reviewers, the approval and security testing), an arrow per step, dotted ahead and solid once under way, the way out of security testing, and exactly the moves back between two stations, in history order, each labelled no or edit and its time.
- **Conditions:** the stations come in milestone order, each milestone at most once; a move back to or from a milestone that isn't a station draws nothing.
- **Scope:** marks.ts and mermaid.ts, both closed after five review rounds. graph.ts's `mermaidGraph`, the adapter, is tested.
- **Trust limits:** `isLabelSpace` and `isLabelSyntax` state only that each call is itself; a test checks them on every character of the Basic Multilingual Plane. How GitHub draws Mermaid isn't checked.

Answer with one of:

- **Matches my intent**
- **Change the intent**: name the promise to change.
- **Explain or simplify**: another example or a diagram, with the same promises.
- **Review the formal spec**

You chose to give one intent review, on these restructured plans. Start with the `pdd-graph` plan, entrypoint 5.

# Assumed decisions

These calls were made while nobody could answer. Each one is an assumption you can override.

- **The chart follows the spec's sample:** `flowchart LR`, the stop node `x(["stops"])`, and moves back labelled "no · ↩ HH:MM" out of the reviewers or the approval and "edit · ↩ HH:MM" otherwise.
- **The way out only with security testing:** the stop edge is drawn only when security testing is among the stations.
- **Exactly the moves back:** a move forward, a move to its own milestone, and a move with an end that isn't a station draw nothing; the others draw in input order.
- **Each milestone once:** `mermaidChart` requires the stations in milestone order, each milestone at most once, so no node is drawn two ways.
- **Labels cleaned in one loop:** `mermaidLabel` is a loop proven equal to its one-character-at-a-time definition, so a 20,000-character label doesn't overflow the stack.
- **The marks' unions are spelled out:** lsc 0.6.19 writes an imported union after the records that use it, so the status is spelled out as a string union.
- **The plan's slug:** `graph-renderers`, the slug the progress record already uses for this work.

# Review so far (five rounds, closed)

- **Gate:** justified with 184 proven and 76 refuted on graph-rules.ts, marks.ts and mermaid.ts together; 7 of 7 hand mutants failed; output byte-identical on 8,000 records before the fixes changed it on purpose.
- **Findings and fixes:** self-equal helper contracts became exact; the stop edge needed security testing; the adapter's fold expansion was untested (now `foldKey` and five-edge tests); a sort mutant and an ignore-the-legal-flags mutant passed the tests (now pinned through `mermaidGraph`); duplicate milestones were allowed (now required away); forward and self edges were allowed (now refused, with refuted twins); finished tries were unpinned (now a test). Round 5 was the last; its fixes weren't reviewed again.
- **A shared test name:** mermaid.ts's `spotOneStation` and mermaid.test.ts's `refuteOneStation` share their names with metro-map's. The plan check matches tests by name, so this plan fails on metro-map.test.ts's tests until the metro rename lands; with it, it passes.
