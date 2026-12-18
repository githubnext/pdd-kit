# /pdd-graph entrypoints Specification

| Author(s) | Tags |
| --- | --- |
| Disa Mhembere | `progress`, `graph`, `panel`, `entrypoints`, `LemmaScript` |

# Summary

- **What it does:** Shows a verification run as a checklist or a graph, in seven entrypoints the hosts register. Each entrypoint reaches proven rules and drawings through tested adapters; the panel's selection is modelled in TLA+. This plan names, for each, what is proven, what is only tested and what is trusted.
- **Entrypoints:**
  - `Atomic /pdd-graph`, `Pi /pdd-graph` → `pddKit`, `pddKit`, `progressPanel`: Both commands open the progress panel over the chat on the graph view, drawn as the metro map, the flow chart or the compact line by the room the panel has.
  - `Atomic /pdd-status`, `Pi /pdd-status` → `pddKit`, `pddKit`, `progressPanel`: Both commands open the same panel on the checklist, where g switches to the graph with the same item selected.
  - `OpenCode 1 /pdd-status` → `registerStatusDialog`: The command lists the recorded steps and answered questions in OpenCode's dialog, from the same groups the checklist reads, and opens one's card.
  - `pdd-kit tool progress show --format graph` → `progressGraph`: Prints the checklist's top, then the plan drawn as the metro map, the flow chart or the compact line, then the record note, for 80 columns unless a width is given.
  - `pdd-kit tool progress show --format mermaid` → `mermaidGraph`: Prints the focused plan as a Mermaid flow chart, for a pull request or a plan, with every move back the history records.
  - `pdd-kit tool progress watch`, `Claude Code /pdd-graph` → `watchPanel`, `pdd-status.mjs`: watch opens the same panel full-screen in a terminal beside any agent, and Claude Code's /pdd-graph shows the printed graph in a pane titled PDD graph.
  - `Codex, Copilot and Kiro pdd-graph skill`, `Droid and Gemini /pdd-graph` → `SKILL.md`, `pdd-graph.md`, `pdd-graph.toml`: The agent runs show --format graph, its flow chart or its Mermaid chart and replies with pdd-kit's output exactly, in one fenced block.

| Entrypoint | Proven for every input | Modelled in TLA+ | Tested only | Trusted |
| --- | --- | --- | --- | --- |
| 1, Atomic and Pi /pdd-graph | progressGroupsOf, focusIndex, marks; metroMap with metro-rules (metro-map in review); flow-rules; compactDrawing with compact-rules and panelDrawing | the panel's selection, view switch, folds and reloads | progressPanel's drawing, render.ts's progressGroups, metro.ts, the metro layout's largest fitting choice, flow.ts and flowChart, compact-drawing.ts and its row assembly, the switch rule's sizes, key decoding | the agent's TUI and the terminal |
| 2, Atomic and Pi /pdd-status | progressGroupsOf, focusIndex, marks | the same model | checklistRows and the adapter | the agent's TUI |
| 3, OpenCode /pdd-status | progressGroupsOf, focusIndex | the dialog's cards | the dialog and panelChecklist | OpenCode's dialogs |
| 4, show --format graph | as entrypoint 1, without panelDrawing | none | progressGraph and the adapters | the terminal or the reader |
| 5, show --format mermaid | progressGroupsOf, allMoves, mermaidChart | none | mermaidGraph | the Mermaid viewer |
| 6, watch and Claude Code's pane | watchAction, missingTerminal, and entrypoint 1's or 4's units | the panel, as entrypoint 1 | key splitting, the terminal setup, the pane | the terminal, Claude Code's pane |
| 7, the agents' skills | entrypoints 4 and 5's units | none | the skill and command files' text | the model's relay |

**Caption:** What each entrypoint rests on. The unit plans hold the contracts: `graph-rules`, `graph-renderers`, `metro-layout`, `flow-layout`, `compact-layout`, `watch-keys` and `status-panel`.

Still open: does the layout itself match your intent: seven entrypoints, each a chain from the host down to the proven units, with the rule functions as proven helpers in the unit plans? Until someone answers, the plan assumes it does.

# Entrypoints

## 1. `Atomic /pdd-graph`, `Pi /pdd-graph` → [`pddKit`](https://github.com/githubnext/pdd-kit/blob/4aac2b35681ac02bd6606a2fe8e3e06e360db86b/apps/atomic-extension/index.ts#L101-L104), [`pddKit`](https://github.com/githubnext/pdd-kit/blob/4aac2b35681ac02bd6606a2fe8e3e06e360db86b/apps/pi-extension/index.ts#L102-L105), [`progressPanel`](https://github.com/githubnext/pdd-kit/blob/4aac2b35681ac02bd6606a2fe8e3e06e360db86b/packages/core/src/progress/view.ts#L478-L609)

- **Description:** Both commands open the progress panel over the chat on the graph view, drawn as the metro map, the flow chart or the compact line by the room the panel has.

### Invariants

<details>
<summary>The graph view shows the checklist's items, each drawn once, in the checklist's order</summary>

```mermaid
flowchart TB
  host["Atomic or Pi command: tested"] --> panel["progressPanel in view.ts: selection modelled in TLA+, drawing tested"]
  panel --> groups["progressGroups in render.ts: tested adapter"] --> pgo["progressGroupsOf, focusIndex, marks: proven"]
  panel --> pick["graphViewRows: sizes tested"] --> pd["panelDrawing: proven"]
  panel --> metro["metro.ts: tested adapter"] --> mm["metroMap: proven, in review; overlap checked at run time; largest fitting choice tested"] --> mr["metro rules: proven"]
  panel --> flow["flow.ts: tested adapter"] --> fc["flowChart: tested only; checks each number it hands a rule"] --> fr["flow rules: proven"]
  panel --> comp["compact-drawing.ts: tested adapter, rows assembled there"] --> cd["compactDrawing and compact rules: proven"]
```

**Caption:** From the command down to the proven rules. Each box names its evidence in words: proven by LemmaScript for every input, modelled in TLA+, or tested on fixed inputs. Proven boxes rest on the tested boxes above them for their inputs.

**Tests**

<details>
<summary>Scenario: each selectable item is drawn exactly once, and only the selected one has the selected tone</summary>

```gherkin
@unit @passed
Scenario: each selectable item is drawn exactly once, and only the selected one has the selected tone
  Given the metro fixture runs, each item selected in turn
  When  metroRows draws them
  Then  each item's key shows once
```

</details>

<details>
<summary>Scenario: each item that has a key is drawn exactly once, in the order progressGroups lists them</summary>

```gherkin
@unit @passed
Scenario: each item that has a key is drawn exactly once, in the order progressGroups lists them
  Given the flow fixture runs
  When  flowRows draws them
  Then  each keyed item shows once, in progressGroups' order
```

</details>

<details>
<summary>Scenario: a selected '+N earlier' fold whose moves went back to two steps brackets both hooks</summary>

```gherkin
@unit @passed
Scenario: a selected '+N earlier' fold whose moves went back to two steps brackets both hooks
  Given a fold over moves back to two stations, selected, no colour
  When  compactRows draws it
  Then  both hooks stand between brackets
```

</details>

<details>
<summary>Scenario: /pdd-graph opens the same panel on the graph, g switches it to the checklist with the same step chosen, and Esc closes it</summary>

```gherkin
@integration @passed
Scenario: /pdd-graph opens the same panel on the graph, g switches it to the checklist with the same step chosen, and Esc closes it
  Given a synthetic refunds plan, in Atomic and in Pi
  When  /pdd-graph opens with a terminal interface
  Then  the graph names its steps
  And   g shows the checklist with the same step chosen, and Esc closes the panel
```

</details>

Still open: should a proof tie each drawing to the checklist's items, the spec's first promise? Today no clause says a drawing shows progressGroups' items: the adapters metro.ts, flow.ts, compact-drawing.ts and graph.ts build each drawing's input, and tests alone check them. Until someone answers, the plan assumes the tests stand in for that proof

Still open: metro-map.ts is in its third review, so its contracts may change. Until that review ends, the plan assumes its contracts at this commit

</details>

<details>
<summary>The graph view shows the person's drawing when its whole box fits, else the compact line from 24 columns, else the checklist</summary>

```mermaid
flowchart LR
  v["graphViewRows measures: tested"] --> r["panelDrawing: proven"]
  r --> d["metro or flow"]
  r --> c["compact"]
  r --> l["checklist"]
```

**Caption:** panelDrawing is proven to pick by its rule. The two numbers it reads, the tallest box any selection gives and whether the drawing cuts a text, come from view.ts and only tests check them.

**Tests**

<details>
<summary>Scenario: the panel shows the chosen drawing when its whole box fits, else compact, else the checklist below 24 columns (§5.7)</summary>

```gherkin
@unit @passed
Scenario: the panel shows the chosen drawing when its whole box fits, else compact, else the checklist below 24 columns (§5.7)
  Given the fixture runs at many panel sizes
  When  the panel draws the graph view
  Then  it shows the drawing the rule names
```

</details>

<details>
<summary>Scenario: the selection never switches the drawing: the fit test reads the tallest box any selection gives</summary>

```gherkin
@unit @passed
Scenario: the selection never switches the drawing: the fit test reads the tallest box any selection gives
  Given a run whose boxes differ in height with the selection
  When  the selection moves through every item
  Then  the drawing stays the same
```

</details>

<details>
<summary>Scenario: the switch rule measures the drawing in the style it is drawn in: a full drawing shows every move's time whole (§5.7)</summary>

```gherkin
@unit @passed
Scenario: the switch rule measures the drawing in the style it is drawn in: a full drawing shows every move's time whole (§5.7)
  Given a full drawing at 30 by 60 in ASCII
  When  the panel draws the graph view
  Then  no move's time is cut
```

</details>

Still open: should a proof cover the numbers view.ts measures for the switch rule? Until someone answers, the plan assumes the tests stand in for one

</details>

<details>
<summary>Each drawing marks every milestone with its status's mark and tone, and meaning never rests on colour</summary>

```mermaid
flowchart LR
  s["status: done, now, to do, stopped"] --> m["mark: ✓ ● ○ ✗, or ASCII"]
  s --> t["tone: green, orange, dim, red"]
  s --> w["the checklist's words"]
```

**Caption:** The marks are proven in marks.ts, metroMap and compactDrawing put each mark at its cell in its status's tone (metroMap only where nothing overlaps), and flowChart's marks are tested only. Without colour the marks and words say the same.

**Tests**

<details>
<summary>Scenario: colour goes on marks and travelled lines; labels are plain when done, bold when now and dim when to do</summary>

```gherkin
@unit @passed
Scenario: colour goes on marks and travelled lines; labels are plain when done, bold when now and dim when to do
  Given the metro fixture runs
  When  metroRows draws them with colour
  Then  each mark and label has its status's tone
```

</details>

<details>
<summary>Scenario: at every width, in both styles, each box keeps its mark and the selected item shows as selected</summary>

```gherkin
@unit @passed
Scenario: at every width, in both styles, each box keeps its mark and the selected item shows as selected
  Given the flow fixture runs at every width
  When  flowRows draws them
  Then  each box keeps its mark
```

</details>

<details>
<summary>Scenario: the compact line paints each part in its tone: done, now, to do, stopped, the dim line ahead and the bold label</summary>

```gherkin
@unit @passed
Scenario: the compact line paints each part in its tone: done, now, to do, stopped, the dim line ahead and the bold label
  Given the compact fixture states
  When  compactRows draws them
  Then  each part has its tone
```

</details>

Still open: when does the flow chart's proof land? flow-chart.ts is tested, not proven; its proof continues on feat/pdd-graph-flow-proof-wip, with about 28 functions left. It checks that each number it hands a proven flow rule is a safe integer, as the class guard LF-3 asks. Until someone answers, the plan assumes the flow chart ships tested only

</details>

<details>
<summary>No two parts of a drawing overlap, and no line of the panel runs past its width</summary>

```mermaid
flowchart LR
  m["metro: overlap reported at run time, then the checklist"]
  f["flow: tested only"]
  c["compact: proven"]
  w["every line fitted to the width: tested"]
```

**Caption:** Only the compact line's no-overlap is proven. The metro map detects an overlap and the panel then shows the checklist. The flow chart's is tested. The panel cuts every line to its width.

**Tests**

<details>
<summary>Scenario: no label, note, tag, stub or line is drawn over another, and no line runs into text, at any width in either style</summary>

```gherkin
@unit @passed
Scenario: no label, note, tag, stub or line is drawn over another, and no line runs into text, at any width in either style
  Given the metro fixture runs
  When  metroRows draws each at every width from 1 to 120, in both styles
  Then  no draw reports an overlap
```

</details>

<details>
<summary>Scenario: a long stage name is cut, never drawn over the return line into its box</summary>

```gherkin
@unit @passed
Scenario: a long stage name is cut, never drawn over the return line into its box
  Given a flow chart with a long stage name
  When  flowRows draws it
  Then  the name is cut before the return line
```

</details>

<details>
<summary>Scenario: no two of the core's pieces on one row overlap, whatever the width, style, colour or selection</summary>

```gherkin
@unit @passed
Scenario: no two of the core's pieces on one row overlap, whatever the width, style, colour or selection
  Given the compact fixture states
  When  compactDrawing draws each
  Then  no two pieces of a row share a column
```

</details>

<details>
<summary>Scenario: the panel's lines never run past the width, down to one column, in both views and both styles</summary>

```gherkin
@unit @passed
Scenario: the panel's lines never run past the width, down to one column, in both views and both styles
  Given the panel's fixtures
  When  the panel draws at every width down to 1
  Then  no line is wider than the width
```

</details>

<details>
<summary>Scenario: a drawing whose layout faults leaves the graph view showing the checklist, not an error in the agent's screen</summary>

```gherkin
@unit @passed
Scenario: a drawing whose layout faults leaves the graph view showing the checklist, not an error in the agent's screen
  Given a drawing that throws
  When  the graph view draws it
  Then  the checklist shows, with the graph's keys
```

</details>

Still open: should a proof rule out overlaps on the metro map, an estimated 20 to 30 hours? Today metroMap reports an overlap, metro.ts throws, and the panel shows the checklist. Until someone answers, the plan assumes the run-time check and the tests stand in for that proof

Still open: when does the flow chart's proof land? flow-chart.ts is tested, not proven; its proof continues on feat/pdd-graph-flow-proof-wip, with about 28 functions left. It checks that each number it hands a proven flow rule is a safe integer, as the class guard LF-3 asks. Until someone answers, the plan assumes the flow chart ships tested only

</details>

## 2. `Atomic /pdd-status`, `Pi /pdd-status` → [`pddKit`](https://github.com/githubnext/pdd-kit/blob/4aac2b35681ac02bd6606a2fe8e3e06e360db86b/apps/atomic-extension/index.ts#L96-L99), [`pddKit`](https://github.com/githubnext/pdd-kit/blob/4aac2b35681ac02bd6606a2fe8e3e06e360db86b/apps/pi-extension/index.ts#L97-L100), [`progressPanel`](https://github.com/githubnext/pdd-kit/blob/4aac2b35681ac02bd6606a2fe8e3e06e360db86b/packages/core/src/progress/view.ts#L478-L609)

- **Description:** Both commands open the same panel on the checklist, where g switches to the graph with the same item selected.

### Invariants

<details>
<summary>The checklist lists the focused plan's groups and items, each status named in words beside its mark</summary>

```mermaid
flowchart TB
  host["Atomic or Pi command: tested"] --> panel["progressPanel: modelled in TLA+"] --> rows["checklistRows in render.ts: tested"]
  rows --> groups["progressGroups: tested adapter"] --> pgo["progressGroupsOf, focusIndex: proven"]
  rows --> marks["statusMarkOf, milestoneLabel: proven"]
```

**Caption:** The items, their statuses, counts, folds and moves back are proven in graph-rules.ts. render.ts reads the record into them and lays out the rows, and tests check that.

**Tests**

<details>
<summary>Scenario: /pdd-status opens the checklist over the chat in the theme's colours, each status also named in words, and Esc closes it</summary>

```gherkin
@integration @passed
Scenario: /pdd-status opens the checklist over the chat in the theme's colours, each status also named in words, and Esc closes it
  Given a synthetic refunds plan, in Atomic and in Pi
  When  /pdd-status opens with a terminal interface
  Then  each status is named in words beside its mark, and Esc closes the panel
```

</details>

<details>
<summary>Scenario: the checklist opens on what is happening now and next, then names each step's status in words beside its mark</summary>

```gherkin
@unit @passed
Scenario: the checklist opens on what is happening now and next, then names each step's status in words beside its mark
  Given a run on the reviewers
  When  the checklist is drawn
  Then  now, next and each step's status show in words
```

</details>

<details>
<summary>Scenario: an open fold says how many earlier moves back it folds again, in the singular for one</summary>

```gherkin
@unit @passed
Scenario: an open fold says how many earlier moves back it folds again, in the singular for one
  Given folds of one and of two moves back, open
  When  the checklist is drawn
  Then  each says how many it folds again
```

</details>

</details>

<details>
<summary>g switches between the checklist and the graph and keeps the selected item; moves back and folds are rows the person can select</summary>

```mermaid
stateDiagram-v2
  Checklist --> Graph: g, same item selected
  Graph --> Checklist: g, same item selected
```

**Caption:** The status-panel plan's TLA+ model checks the selection through view switches, folds and reloads in a bounded model; a replay of the real handlers agrees with it. Atomic and Pi decode the keys outside any proof, the Kitty forms of g and Tab included.

**Tests**

<details>
<summary>Scenario: /pdd-graph opens the same panel on the graph, g switches it to the checklist with the same step chosen, and Esc closes it</summary>

```gherkin
@integration @passed
Scenario: /pdd-graph opens the same panel on the graph, g switches it to the checklist with the same step chosen, and Esc closes it
  Given a synthetic refunds plan, in Atomic and in Pi
  When  g switches the view
  Then  the same step stays chosen
```

</details>

<details>
<summary>Scenario: a fold offers no chat, since Enter only opens it, and the graph names a selected move back's chat as the checklist does</summary>

```gherkin
@unit @passed
Scenario: a fold offers no chat, since Enter only opens it, and the graph names a selected move back's chat as the checklist does
  Given a plan with a fold and a linked move back
  When  each is selected in both views
  Then  the fold offers no chat, and the move back's chat cue matches
```

</details>

Still open: the TLA+ model is bounded: five moves back, two folds in a smaller configuration, no liveness, and the MaxReads3 stress configuration not run. Is that bound enough? Until someone answers, the plan assumes it is, as the status-panel plan says

</details>

## 3. `OpenCode 1 /pdd-status` → [`registerStatusDialog`](https://github.com/githubnext/pdd-kit/blob/4aac2b35681ac02bd6606a2fe8e3e06e360db86b/apps/opencode-plugin/tui-plugin.ts#L72-L127)

- **Description:** The command lists the recorded steps and answered questions in OpenCode's dialog, from the same groups the checklist reads, and opens one's card.

### Invariants

<details>
<summary>OpenCode's dialog lists each recorded step under its stage and each answered question, from the checklist's groups</summary>

```mermaid
flowchart TB
  oc["OpenCode dialog: tested"] --> pc["panelChecklist: tested"] --> groups["progressGroups: tested adapter"] --> pgo["progressGroupsOf: proven"]
  oc --> card["card and chat reads: modelled in TLA+"]
```

**Caption:** OpenCode draws no graph. Its list comes from the same proven groups; the dialog's cards are modelled in the status-panel plan.

**Tests**

<details>
<summary>Scenario: OpenCode 1's /pdd-status lists each recorded step under its stage and each answered question, and opens one's card</summary>

```gherkin
@integration @passed
Scenario: OpenCode 1's /pdd-status lists each recorded step under its stage and each answered question, and opens one's card
  Given a synthetic OpenCode 1 host and a refunds plan
  When  /pdd-status opens
  Then  the list shows each step under its stage and each answer, and a choice opens its card
```

</details>

<details>
<summary>Scenario: OpenCode 2's /pdd-status, in its slash list and palette, shows the same list in a large dialog, and Back on a card returns to it</summary>

```gherkin
@integration @passed
Scenario: OpenCode 2's /pdd-status, in its slash list and palette, shows the same list in a large dialog, and Back on a card returns to it
  Given a synthetic OpenCode 2 host
  When  /pdd-status opens
  Then  the same list shows, and Back returns to it
```

</details>

Still open: should OpenCode, Amp and Copilot's experimental extension get /pdd-graph (spec §9)? Their dialogs must be checked against each release first. Until someone answers, the plan assumes they don't, and OpenCode shows the checklist only

</details>

## 4. `pdd-kit tool progress show --format graph` → [`progressGraph`](https://github.com/githubnext/pdd-kit/blob/4aac2b35681ac02bd6606a2fe8e3e06e360db86b/packages/core/src/progress/graph.ts#L30-L43)

- **Description:** Prints the checklist's top, then the plan drawn as the metro map, the flow chart or the compact line, then the record note, for 80 columns unless a width is given.

### Invariants

<details>
<summary>The printed graph selects nothing, never switches its drawing on its own, and no line passes the width</summary>

```mermaid
flowchart TB
  cli["show --format graph: tested"] --> pg["progressGraph in graph.ts: tested"]
  pg --> groups["progressGroups: tested"] --> pgo["progressGroupsOf: proven"]
  pg --> metro["metro.ts: tested"] --> mm["metroMap: proven, in review"]
  pg --> flow["flow.ts: tested"] --> fc["flowChart: tested only"]
  pg --> comp["compact-drawing.ts: tested"] --> cd["compactDrawing: proven"]
```

**Caption:** show draws the drawing --drawing names, metro by default, at 80 columns off a terminal. panelDrawing isn't used: show never switches on its own. Every line is fitted to the width.

**Tests**

<details>
<summary>Scenario: --drawing compact forces the compact line, and the printed compact graph keeps the record note</summary>

```gherkin
@unit @passed
Scenario: --drawing compact forces the compact line, and the printed compact graph keeps the record note
  Given a run printed with --drawing compact
  When  show --format graph prints it
  Then  the compact line shows, with the record note
```

</details>

<details>
<summary>Scenario: the graph ends with the record note whenever there is progress, even with no plan to draw</summary>

```gherkin
@unit @passed
Scenario: the graph ends with the record note whenever there is progress, even with no plan to draw
  Given a record with setup only
  When  the graph is printed
  Then  the record note ends it
```

</details>

<details>
<summary>Scenario: every line of the map fits its width, at every width from 1 to 120, in Unicode and ASCII</summary>

```gherkin
@unit @passed
Scenario: every line of the map fits its width, at every width from 1 to 120, in Unicode and ASCII
  Given the metro fixture runs
  When  metroRows draws each width
  Then  no line passes its width
```

</details>

Still open: should a proof tie each drawing to the checklist's items, the spec's first promise? Today no clause says a drawing shows progressGroups' items: the adapters metro.ts, flow.ts, compact-drawing.ts and graph.ts build each drawing's input, and tests alone check them. Until someone answers, the plan assumes the tests stand in for that proof

Still open: when does the flow chart's proof land? flow-chart.ts is tested, not proven; its proof continues on feat/pdd-graph-flow-proof-wip, with about 28 functions left. It checks that each number it hands a proven flow rule is a safe integer, as the class guard LF-3 asks. Until someone answers, the plan assumes the flow chart ships tested only

Still open: metro-map.ts is in its third review, so its contracts may change. Until that review ends, the plan assumes its contracts at this commit

</details>

<details>
<summary>A printed drawing that faults prints the plan's stages as the checklist lists them</summary>

```mermaid
flowchart LR
  d["the drawing throws"] --> c["the plan's stages as the checklist lists them"]
```

**Caption:** A metro overlap, or a count over 99 on the compact line, prints the checklist's stages in place of the drawing.

**Tests**

<details>
<summary>Scenario: show --drawing compact prints the plan's stages as the checklist lists them when a step was redone more than 99 times</summary>

```gherkin
@unit @passed
Scenario: show --drawing compact prints the plan's stages as the checklist lists them when a step was redone more than 99 times
  Given a step redone 100 times
  When  show --format graph --drawing compact prints it
  Then  the plan's stages show as the checklist lists them
```

</details>

Still open: should a proof rule out overlaps on the metro map, an estimated 20 to 30 hours? Today metroMap reports an overlap, metro.ts throws, and the panel shows the checklist. Until someone answers, the plan assumes the run-time check and the tests stand in for that proof

</details>

## 5. `pdd-kit tool progress show --format mermaid` → [`mermaidGraph`](https://github.com/githubnext/pdd-kit/blob/4aac2b35681ac02bd6606a2fe8e3e06e360db86b/packages/core/src/progress/graph.ts#L53-L61)

- **Description:** Prints the focused plan as a Mermaid flow chart, for a pull request or a plan, with every move back the history records.

### Invariants

<details>
<summary>The Mermaid chart draws the checklist's stations and every move back the history records, in history order, each with its own time</summary>

```mermaid
flowchart TB
  cli["show --format mermaid: tested"] --> mg["mermaidGraph in graph.ts: tested adapter"]
  mg --> groups["progressGroups: tested"] --> pgo["progressGroupsOf: proven"]
  mg --> am["allMoves: proven"]
  mg --> mc["mermaidChart: proven"]
```

**Caption:** Every link below the adapter is proven and closed: the stations come from progressGroups, every move back from allMoves, folded ones included, and mermaidChart draws exactly the moves back between two stations, in order.

**Tests**

<details>
<summary>Scenario: show --format mermaid draws every move back, the folded ones too: five moves back from the reviewers make five edges</summary>

```gherkin
@unit @passed
Scenario: show --format mermaid draws every move back, the folded ones too: five moves back from the reviewers make five edges
  Given five moves back from the reviewers
  When  show --format mermaid prints the chart
  Then  five move-back edges show
```

</details>

<details>
<summary>Scenario: show --format mermaid lists moves back from several milestones in the order the history records them, each with its own time, and leaves a refused move out</summary>

```gherkin
@unit @passed
Scenario: show --format mermaid lists moves back from several milestones in the order the history records them, each with its own time, and leaves a refused move out
  Given moves back from several milestones, one refused
  When  the chart is printed
  Then  the edges follow the history, each with its time, and the refused move is absent
```

</details>

<details>
<summary>Scenario: the chart and the checklist draw the same plan: a quick entry with no inline check draws the plan in both, and a plan the record can't count in neither</summary>

```gherkin
@unit @passed
Scenario: the chart and the checklist draw the same plan: a quick entry with no inline check draws the plan in both, and a plan the record can't count in neither
  Given those records
  When  the chart and the checklist are drawn
  Then  both draw the same plan, or neither
```

</details>

<details>
<summary>Scenario: show --format mermaid draws each finished loop's tries: two tries at the reviewers and two at security testing</summary>

```gherkin
@unit @passed
Scenario: show --format mermaid draws each finished loop's tries: two tries at the reviewers and two at security testing
  Given two finished loops of two tries
  When  the chart is printed
  Then  each loop's node says 2 tries
```

</details>

Still open: GitHub's and other viewers' drawing of Mermaid isn't checked. Is a text check enough? Until someone answers, the plan assumes it is

</details>

## 6. `pdd-kit tool progress watch`, `Claude Code /pdd-graph` → [`watchPanel`](https://github.com/githubnext/pdd-kit/blob/4aac2b35681ac02bd6606a2fe8e3e06e360db86b/packages/core/src/progress/watch.ts#L116-L257), [`pdd-status.mjs`](https://github.com/githubnext/pdd-kit/blob/4aac2b35681ac02bd6606a2fe8e3e06e360db86b/apps/claude-code-plugin/.plugin-root/scripts/pdd-status.mjs#L1-L25)

- **Description:** watch opens the same panel full-screen in a terminal beside any agent, and Claude Code's /pdd-graph shows the printed graph in a pane titled PDD graph.

### Invariants

<details>
<summary>watch reads each whole key as watchAction names it, opens only with two terminals, and draws the same panel as /pdd-graph</summary>

```mermaid
flowchart TB
  w["watch: tested"] --> keys["splitKeys: tested"] --> wa["watchAction: proven"]
  w --> mt["missingTerminal: proven"]
  w --> panel["the same panel as /pdd-graph: see entrypoint 1"]
```

**Caption:** The key rules are proven in the watch-keys plan: g alone switches view, Tab alone moves to the next plan, and every older key keeps its action. Splitting the input into whole keys is tested.

**Tests**

<details>
<summary>Scenario: keys split whole, and an escape sequence cut between two reads waits for its end</summary>

```gherkin
@unit @passed
Scenario: keys split whole, and an escape sequence cut between two reads waits for its end
  Given input split across reads
  When  watch reads it
  Then  each key arrives whole
```

</details>

<details>
<summary>Scenario: the panel's keys are the arrows, Enter and the page keys, in both cursor modes; j, k and the rest are left to the panel</summary>

```gherkin
@unit @passed
Scenario: the panel's keys are the arrows, Enter and the page keys, in both cursor modes; j, k and the rest are left to the panel
  Given each key in both cursor modes
  When  watch reads it
  Then  it maps as watchAction says
```

</details>

<details>
<summary>Scenario: watch refuses, with exit 2 and one line pointing to show, when its input or output isn't a terminal</summary>

```gherkin
@unit @passed
Scenario: watch refuses, with exit 2 and one line pointing to show, when its input or output isn't a terminal
  Given watch without a terminal
  When  it starts
  Then  it exits 2 with one line pointing to show
```

</details>

<details>
<summary>Scenario: under a real pseudo-terminal, pdd-kit tool progress watch draws the panel and q leaves the terminal as it found it</summary>

```gherkin
@integration @passed
Scenario: under a real pseudo-terminal, pdd-kit tool progress watch draws the panel and q leaves the terminal as it found it
  Given a pseudo-terminal
  When  watch runs and q is pressed
  Then  the panel draws, and the terminal is restored
```

</details>

Still open: no watch test presses g or Tab end to end; watchAction's proof tests and the panel's tests cover them separately. Should one test cover the whole path? Until someone answers, the plan assumes the separate tests suffice

</details>

<details>
<summary>Claude Code's /pdd-graph shows show --format graph's output, or the flow chart's, in a pane titled PDD graph</summary>

```mermaid
flowchart LR
  cc["Claude Code /pdd-graph: tested"] --> s["scripts/pdd-status.mjs: tested"] --> show["show --format graph: entrypoint 4"]
```

**Caption:** The pane prints show's output, not watch's: its chain is entrypoint 4's.

**Tests**

<details>
<summary>Scenario: Claude Code's /pdd-graph mod asks scripts/pdd-status for the graph, or the flow chart, and shows it in the same pane titled PDD graph</summary>

```gherkin
@integration @passed
Scenario: Claude Code's /pdd-graph mod asks scripts/pdd-status for the graph, or the flow chart, and shows it in the same pane titled PDD graph
  Given a synthetic Claude Code host
  When  /pdd-graph and /pdd-graph flow run
  Then  scripts/pdd-status gets graph or graph flow, and a pane titled PDD graph opens
```

</details>

<details>
<summary>Scenario: Claude Code's scripts/pdd-status runs the checklist, the checklist with links, open <number>, or the graph in the project folder</summary>

```gherkin
@integration @passed
Scenario: Claude Code's scripts/pdd-status runs the checklist, the checklist with links, open <number>, or the graph in the project folder
  Given each argument
  When  scripts/pdd-status runs
  Then  it runs the matching pdd-kit command in the project folder
```

</details>

Still open: the pane runs show --format graph, not watch, though this plan files it under watch as decided. Should it move under entrypoint 4? Until someone answers, the plan keeps it here

</details>

## 7. `Codex, Copilot and Kiro pdd-graph skill`, `Droid and Gemini /pdd-graph` → [`SKILL.md`](https://github.com/githubnext/pdd-kit/blob/4aac2b35681ac02bd6606a2fe8e3e06e360db86b/apps/skills/.agent-only/pdd-graph/SKILL.md#L1-L17), [`pdd-graph.md`](https://github.com/githubnext/pdd-kit/blob/4aac2b35681ac02bd6606a2fe8e3e06e360db86b/apps/droid-plugin/.plugin-root/commands/pdd-graph.md#L1-L11), [`pdd-graph.toml`](https://github.com/githubnext/pdd-kit/blob/4aac2b35681ac02bd6606a2fe8e3e06e360db86b/apps/gemini/.plugin-root/commands/pdd-graph.toml#L1-L12)

- **Description:** The agent runs show --format graph, its flow chart or its Mermaid chart and replies with pdd-kit's output exactly, in one fenced block.

### Invariants

<details>
<summary>Each agent's pdd-graph command or skill asks for show's output exactly, in one fenced block, and one plain line when it fails</summary>

```mermaid
flowchart LR
  p["the person types pdd-graph"] --> m["the model: trusted"] --> cmd["show --format graph, flow or mermaid: entrypoints 4 and 5"]
  cmd --> r["the reply: the output exactly, in one fenced block"]
```

**Caption:** The instructions are tested as text. The model's relay is trusted: nothing checks that it copies the output unchanged.

**Tests**

<details>
<summary>Scenario: where the model shows /pdd-graph, the command asks for pdd-kit's output exactly, the right command for the flow chart or Mermaid, and one line when it fails</summary>

```gherkin
@unit @passed
Scenario: where the model shows /pdd-graph, the command asks for pdd-kit's output exactly, the right command for the flow chart or Mermaid, and one line when it fails
  Given the shipped skill and command files
  When  the test reads them
  Then  each names the right command and asks for the output exactly
```

</details>

Still open: nothing checks that a model relays the output unchanged. Is the instruction enough? Until someone answers, the plan assumes it is

</details>

# Glossary

<details>
<summary>Glossary</summary>

Shared vocabulary for humans and agents.

## The views

**Entrypoint**:
A command the host registers, one of seven: /pdd-graph and /pdd-status in Atomic and Pi, /pdd-status in OpenCode, show --format graph, show --format mermaid, watch, and the agents' skills.
_Avoid_: door, rule function

**Host**:
The agent or terminal that runs an entrypoint: Atomic, Pi, OpenCode, Claude Code, a shell.
_Avoid_: client

**Panel**:
The box /pdd-status, /pdd-graph and watch open, with a title, the checklist or the graph, and the keys in its bottom edge.
_Avoid_: overlay, window

**Checklist**:
The panel's list view: now and next, then each group's items with a mark and the status in words.
_Avoid_: list view

**Graph view**:
The panel's drawing view: the checklist's top, then the plan drawn as the **metro map**, the **flow chart** or the **compact line**.
_Avoid_: map view

**Metro map**:
The drawing with each milestone a station on one line that snakes down the panel, and each move back a side track or a stub.
_Avoid_: subway

**Flow chart**:
The drawing with each milestone a box or a question on one vertical line, and each move back a return line into the box it redid.
_Avoid_: flowgraph

**Compact line**:
The drawing for a small terminal: one line of marks, hooks for the moves back, the run's label and the stage names.
_Avoid_: mini map

**Item**:
One selectable row: a milestone, a move back, a "+N earlier" fold, a backend's setup or the inline check.
_Avoid_: node

**Adapter**:
Code that reads the record's items into a proven core's plain values, or writes the core's result into rows. Each is tested, not proven.
_Avoid_: glue, shell

**Proven core**:
A function LemmaScript checked against its contract for every input.
_Avoid_: verified renderer

**Trust gate**:
`pdd-kit tool lemmascript trust` over a unit's files: it builds the proofs and checks that each refuted test is refused. "Justified" means it passed.
_Avoid_: CI check

## Checking

**Invariant**:
A rule about what the code does that must hold in every case, checked by its **tests** and, where the tools allow, by a **formal spec** or **formal model**.
_Avoid_: property, guarantee, promise

**Test**:
One concrete example of an **invariant**, with real values, checked against a **formal spec**, a **formal model**, or the running app.
_Avoid_: SPOT

**Formal spec**:
The contract written on the code itself and proven against it.

**Formal model**:
A description of the code's behaviour in a modelling language, checked in place of the code.

**LemmaScript**:
The tool that checks TypeScript against its `//@` contracts for every input. It translates the code into Lean, and Lean checks the proofs.
_Avoid_: lsc alone

**Refuted test**:
A test that states a wrong result, which the proof must show can't happen. LemmaScript checks that no proof of it is found.
_Avoid_: negative test

**Unit test**:
A Node test that runs the code on fixed inputs. It checks only the inputs it runs.
_Avoid_: example test

**//@ ensures**:
What the function promises about `\result`, the value it returns, for every input that meets its `//@ requires`.
_Avoid_: postcondition

**//@ requires**:
What every caller must make true.
_Avoid_: precondition

**nat**:
A whole number from 0 up.
_Avoid_: unsigned

**<==>**:
"exactly when": `a <==> b` holds when both are true or both are false.
_Avoid_: iff

**==>**:
"if": `a ==> b` means that when `a` holds, `b` holds too.
_Avoid_: implies arrow

**forall**:
A condition for every value of a counter, such as `forall(k: nat, k < n ==> …)`.
_Avoid_: for each

**Integration test**:
A test that runs a command through a synthetic host, such as the Atomic or Pi extension with a fake terminal interface.
_Avoid_: end-to-end test

**TLA+ model**:
A hand-written model of the panel's state, checked by TLC over bounded runs, and compared with the real handlers by a replay of their traces.
_Avoid_: spec

## Relationships

- Each **entrypoint** reaches one or more **proven cores** through **adapters**.
- Entrypoints 1, 2 and 6 share one **panel**, and entrypoints 4 and 7 share `show`.
- Every **drawing** reads the items `progressGroups` builds.

## Flagged ambiguities

- "Entrypoint" once meant each of the 46 rule functions. Settled: it means the seven host entrypoints; the rule functions are helpers in the unit plans.
- "Proven" and "tested" were used loosely for the drawings. Settled: proven means a LemmaScript check for every input; tested means fixed inputs only.

## Trusted Computing Base

**graph-rules: the items, the focus and every move back** *(assumed)*:
progressGroupsOf, focusIndex and allMoves are proven in the `graph-rules` plan. The trust gate on graph-rules.ts, marks.ts and mermaid.ts was justified with 184 proven and 76 refuted. → [`graph-rules.ts:498-503`](https://github.com/githubnext/pdd-kit/blob/11be7da57c1316e890deb8184ed942e78885917a/packages/core/src/progress/graph-rules.ts#L498-L503)

**graph-renderers: the marks and the Mermaid chart** *(assumed)*:
statusMarkOf, milestoneShortName, milestoneLabel and mermaidChart are proven in the `graph-renderers` plan, under the same gate. → [`mermaid.ts:253-275`](https://github.com/githubnext/pdd-kit/blob/4aac2b35681ac02bd6606a2fe8e3e06e360db86b/packages/core/src/progress/mermaid.ts#L253-L275)

**metro-layout: the metro map** *(assumed)*:
metroMap and metro-map.ts are proven in the `metro-layout` plan: the gate on metro-map.ts, metro-rules.ts, marks.ts and their tests was justified with 251 proven and 65 refuted. metro-map.ts is in its third review. It doesn't prove that parts never overlap, nor that the layout takes the largest fitting choice; tests check both. → [`metro-map.ts:2102-2140`](https://github.com/githubnext/pdd-kit/blob/4aac2b35681ac02bd6606a2fe8e3e06e360db86b/packages/core/src/progress/metro-map.ts#L2102-L2140)

**flow-layout: the flow chart's rules** *(assumed)*:
flow-rules.ts is proven in the `flow-layout` plan, gate justified with 61 proven and 19 refuted. flow-chart.ts, which puts the parts in rows, is tested, not proven. → [`flow-rules.ts:11-16`](https://github.com/githubnext/pdd-kit/blob/4aac2b35681ac02bd6606a2fe8e3e06e360db86b/packages/core/src/progress/flow-rules.ts#L11-L16)

**compact-layout: the compact line and the switch rule** *(assumed)*:
compactDrawing, the compact rules and panelDrawing are proven in the `compact-layout` plan, whose reviews are closed: the gate was justified with 155 proven and 52 refuted. Row assembly in compact-drawing.ts is tested, not proven. → [`compact.ts:277-357`](https://github.com/githubnext/pdd-kit/blob/4aac2b35681ac02bd6606a2fe8e3e06e360db86b/packages/core/src/progress/compact.ts#L277-L357)

**watch-keys: the keys watch reads** *(assumed)*:
watchAction and missingTerminal are proven in the `watch-keys` plan, whose trust gate passed. → [`watch-rules.ts:7-17`](https://github.com/githubnext/pdd-kit/blob/4aac2b35681ac02bd6606a2fe8e3e06e360db86b/packages/core/src/progress/watch-rules.ts#L7-L17)

**status-panel: the model's fidelity to the panel** *(assumed)*:
The `status-panel` plan's TLA+ model stands for progressPanel's selection, view switch, folds and reloads. A replay of the real Atomic and Pi handlers agreed with it on 124 traces. → [`view.ts:478-609`](https://github.com/githubnext/pdd-kit/blob/4aac2b35681ac02bd6606a2fe8e3e06e360db86b/packages/core/src/progress/view.ts#L478-L609)

**The adapters** *(assumed)*:
render.ts's progressGroups, metro.ts, flow.ts, compact-drawing.ts and graph.ts read the record into the cores' values and write rows. They are tested, not proven: 477 Node tests of the progress drawings, panel and rules passed after the merge of 4aac2b35. → [`graph.ts:30-61`](https://github.com/githubnext/pdd-kit/blob/4aac2b35681ac02bd6606a2fe8e3e06e360db86b/packages/core/src/progress/graph.ts#L30-L61)

**The flow chart** *(assumed)*:
flow-chart.ts puts the flow chart's parts in rows by the proven rules. Its contracts are kept as `// @` comments that LemmaScript doesn't read, and its proof continues on another branch. It checks that each number it hands a proven flow rule or marks.ts is a safe integer, as the class guard LF-3 asks. Tests check it at every width from 1 to 120 in both styles. → [`flow.ts:101`](https://github.com/githubnext/pdd-kit/blob/4aac2b35681ac02bd6606a2fe8e3e06e360db86b/packages/core/src/progress/flow.ts#L101)

**The hosts** *(assumed)*:
Atomic's and Pi's TUI draws the panel's lines, measures their width and reports the terminal's rows; OpenCode and Claude Code show their dialogs and panes; a terminal draws each character in the columns the panel counts. → [`index.ts:79-94`](https://github.com/githubnext/pdd-kit/blob/4aac2b35681ac02bd6606a2fe8e3e06e360db86b/apps/atomic-extension/index.ts#L79-L94)

**The agent's model** *(assumed)*:
An agent that relays show's output copies it unchanged, as its skill or command asks. → [`SKILL.md:9-17`](https://github.com/githubnext/pdd-kit/blob/4aac2b35681ac02bd6606a2fe8e3e06e360db86b/apps/skills/.agent-only/pdd-graph/SKILL.md#L9-L17)

**How a viewer draws Mermaid** *(assumed)*:
GitHub or another viewer lays the chart out from its text. → [`graph.ts:53-61`](https://github.com/githubnext/pdd-kit/blob/4aac2b35681ac02bd6606a2fe8e3e06e360db86b/packages/core/src/progress/graph.ts#L53-L61)

</details>
