# Graph renderers Specification

| Author(s) | Tags |
| --- | --- |
| Disa Mhembere | `progress`, `LemmaScript`, `mermaid`, `marks`, `graph` |

# Summary

- **What it does:** Draws the focused plan as a Mermaid flow chart for show --format mermaid, and gives every view its status marks, short names and labels. LemmaScript checked each function for every input; the adapter that reads the record is tested.
- **Entrypoints:**
  - `show --format mermaid` → `mermaidChart`: Draws the focused plan as the lines of a left-to-right Mermaid flow chart: a node per station, an arrow per step, the way out of security testing, and an arrow per move back.
  - `show --format mermaid` → `stationNode`: Writes a station as a Mermaid node: a diamond for a decision, a rounded box for every other milestone, with its status's class.
  - `show --format mermaid` → `stepLine`: Writes the arrow from a station to the next, with the answer a decision gives.
  - `show --format mermaid` → `moveLine`: Writes a move back as a thick arrow, labelled with its answer and its time.
  - `show --format mermaid` → `mermaidLabel`: Cleans a text for a quoted Mermaid label: no character that could close the node, and its spaces closed up.
  - `/pdd-status`, `/pdd-graph`, `show`, `watch` → `statusMarkOf`: Gives the mark the checklist and every drawing show for a status, in Unicode or in ASCII.
  - `/pdd-graph`, `show`, `watch` → `milestoneShortName`: Gives the short name a drawing's station and a checklist move-back row use for a milestone.
  - `/pdd-status`, `/pdd-graph`, `show`, `watch` → `milestoneLabel`: Gives the label the checklist's row shows for a milestone.

# Entrypoints

## 1. `show --format mermaid` → [`mermaidChart`](https://github.com/githubnext/pdd-kit/blob/34953601a615c10a1c3400c93c5631fc0905529b/packages/core/src/progress/mermaid.ts#L253-L275)

- **Description:** Draws the focused plan as the lines of a left-to-right Mermaid flow chart: a node per station, an arrow per step, the way out of security testing, and an arrow per move back.

### Formal Spec

<details>
<summary>Formal spec</summary>

[`mermaid.ts:253-275`](https://github.com/githubnext/pdd-kit/blob/34953601a615c10a1c3400c93c5631fc0905529b/packages/core/src/progress/mermaid.ts#L253-L275)

```typescript
export function mermaidChart(stations: Station[], moves: MoveBack[]): string[] {
  //@ requires ascending(stations, stations.length)
  //@ type at nat
  //@ type j nat
  // Note: no stations draw no chart.
  //@ ensures stations.length === 0 ==> \result.length === 0
  // Note: a chart is a left-to-right flow chart.
  //@ ensures stations.length > 0 ==> \result.length === 5 + stepCount(stations.length) + wayOut(stations) + keptBefore(stations, moves, moves.length)
  //@ ensures stations.length > 0 ==> \result[0] === "flowchart LR"
  // Each milestone is one node, drawn the same wherever the chart names it, and each step leads to the next
  //@ ensures forall(k: nat, k + 1 < stations.length ==> 1 + k < \result.length && \result[1 + k] === "  " + stationNode(stations[k], stationLabel(stations[k])) + " " + (stations[k + 1].status === "to-do" ? "-.->" : "-->") + (stations[k].milestone === 6 ? "|proven|" : stations[k].milestone === 2 || stations[k].milestone === 4 ? "|yes|" : "") + " " + stationNode(stations[k + 1], stationLabel(stations[k + 1])))
  //@ ensures stations.length === 1 ==> 1 < \result.length && \result[1] === "  " + stationNode(stations[0], stationLabel(stations[0]))
  // Security testing can stop the plan when it is blocked or fails, and the chart draws that way out only when security testing is one of its stations
  //@ ensures stations.length > 0 && wayOut(stations) === 1 ==> \result[1 + stepCount(stations.length)] === "  m6 -.->|blocked or failed| x([\"stops\"]):::todo"
  // Each move back is an arrow from the milestone it left to the one it went back to, labelled no or edit and its time, and each move back between two stations is drawn, in order
  //@ ensures stations.length > 0 ==> forall(k: nat, (k < moves.length && hasMilestone(stations, moves[k].from, stations.length) && hasMilestone(stations, moves[k].to, stations.length) && moves[k].to < moves[k].from) ==> lineAt(\result, 1 + stepCount(stations.length) + wayOut(stations) + keptBefore(stations, moves, k)) === "  m" + moves[k].from + " ==>|\"" + labelFrom((moves[k].from === 2 || moves[k].from === 4 ? "no" : "edit") + " · ↩ " + moves[k].clock, 0, false, false) + "\"| m" + moves[k].to)
  // Note: the four classes the nodes use.
  //@ ensures stations.length > 0 ==> \result[1 + stepCount(stations.length) + wayOut(stations) + keptBefore(stations, moves, moves.length)] === "  classDef done fill:#dafbe1,stroke:#1a7f37,color:#1a7f37"
  //@ ensures stations.length > 0 ==> \result[2 + stepCount(stations.length) + wayOut(stations) + keptBefore(stations, moves, moves.length)] === "  classDef now fill:#fff1e5,stroke:#bc4c00,color:#bc4c00,stroke-width:3px"
  //@ ensures stations.length > 0 ==> \result[3 + stepCount(stations.length) + wayOut(stations) + keptBefore(stations, moves, moves.length)] === "  classDef stopped fill:#ffebe9,stroke:#cf222e,color:#cf222e"
  //@ ensures stations.length > 0 ==> \result[4 + stepCount(stations.length) + wayOut(stations) + keptBefore(stations, moves, moves.length)] === "  classDef todo fill:#ffffff,stroke:#8c959f,color:#57606a,stroke-dasharray:4 3"
  // Note: each milestone is one station at most, so the chart draws each node one way.
  //@ ensures forall(i: nat, forall(k: nat, (i < k && k < stations.length) ==> stations[i].milestone < stations[k].milestone))
```

</details>

### Invariants

<details>
<summary>Each milestone is one node, drawn the same wherever the chart names it, and each step leads to the next</summary>

```mermaid
flowchart LR
  m0(["✓ intent"]):::done --> m1(["● contracts · redone ×1"]):::now
  m1 ==>|"edit · ↩ 14:02"| m0
  classDef done fill:#dafbe1,stroke:#1a7f37,color:#1a7f37
  classDef now fill:#fff1e5,stroke:#bc4c00,color:#bc4c00,stroke-width:3px
```

**Caption:** The chart mermaidChart draws for two stations and one move back, as GitHub renders it: green for done, orange for now. The heading line is first, then one line per step, then the moves back, then the four classes.

**Formal spec**

[`mermaid.ts:253-275`](https://github.com/githubnext/pdd-kit/blob/34953601a615c10a1c3400c93c5631fc0905529b/packages/core/src/progress/mermaid.ts#L253-L275)

```typescript
export function mermaidChart(stations: Station[], moves: MoveBack[]): string[] {
  //@ requires ascending(stations, stations.length)
  //@ type at nat
  //@ type j nat
  // Note: no stations draw no chart.
  //@ ensures stations.length === 0 ==> \result.length === 0
  // Note: a chart is a left-to-right flow chart.
  //@ ensures stations.length > 0 ==> \result.length === 5 + stepCount(stations.length) + wayOut(stations) + keptBefore(stations, moves, moves.length)
  //@ ensures stations.length > 0 ==> \result[0] === "flowchart LR"
  // Each milestone is one node, drawn the same wherever the chart names it, and each step leads to the next
  //@ ensures forall(k: nat, k + 1 < stations.length ==> 1 + k < \result.length && \result[1 + k] === "  " + stationNode(stations[k], stationLabel(stations[k])) + " " + (stations[k + 1].status === "to-do" ? "-.->" : "-->") + (stations[k].milestone === 6 ? "|proven|" : stations[k].milestone === 2 || stations[k].milestone === 4 ? "|yes|" : "") + " " + stationNode(stations[k + 1], stationLabel(stations[k + 1])))
  //@ ensures stations.length === 1 ==> 1 < \result.length && \result[1] === "  " + stationNode(stations[0], stationLabel(stations[0]))
  //@ ensures stations.length > 0 && wayOut(stations) === 1 ==> \result[1 + stepCount(stations.length)] === "  m6 -.->|blocked or failed| x([\"stops\"]):::todo"
  //@ ensures stations.length > 0 ==> forall(k: nat, (k < moves.length && hasMilestone(stations, moves[k].from, stations.length) && hasMilestone(stations, moves[k].to, stations.length) && moves[k].to < moves[k].from) ==> lineAt(\result, 1 + stepCount(stations.length) + wayOut(stations) + keptBefore(stations, moves, k)) === "  m" + moves[k].from + " ==>|\"" + labelFrom((moves[k].from === 2 || moves[k].from === 4 ? "no" : "edit") + " · ↩ " + moves[k].clock, 0, false, false) + "\"| m" + moves[k].to)
  // Note: the four classes the nodes use.
  //@ ensures stations.length > 0 ==> \result[1 + stepCount(stations.length) + wayOut(stations) + keptBefore(stations, moves, moves.length)] === "  classDef done fill:#dafbe1,stroke:#1a7f37,color:#1a7f37"
  //@ ensures stations.length > 0 ==> \result[2 + stepCount(stations.length) + wayOut(stations) + keptBefore(stations, moves, moves.length)] === "  classDef now fill:#fff1e5,stroke:#bc4c00,color:#bc4c00,stroke-width:3px"
  //@ ensures stations.length > 0 ==> \result[3 + stepCount(stations.length) + wayOut(stations) + keptBefore(stations, moves, moves.length)] === "  classDef stopped fill:#ffebe9,stroke:#cf222e,color:#cf222e"
  //@ ensures stations.length > 0 ==> \result[4 + stepCount(stations.length) + wayOut(stations) + keptBefore(stations, moves, moves.length)] === "  classDef todo fill:#ffffff,stroke:#8c959f,color:#57606a,stroke-dasharray:4 3"
  // Note: each milestone is one station at most, so the chart draws each node one way.
  //@ ensures forall(i: nat, forall(k: nat, (i < k && k < stations.length) ==> stations[i].milestone < stations[k].milestone))
```

**Tests**

<details>
<summary>Scenario: two stations and a move back make a chart of seven lines</summary>

```gherkin
@test @proved @spotTwoStations
Scenario: two stations and a move back make a chart of seven lines
  Given intent done and the contracts now, redone once, with a move back from the contracts to intent at 14:02
  When  mermaidChart draws them
  Then  it returns 7 lines, the first "flowchart LR"
  And   line 2 is the step from intent to the contracts, solid, and line 3 the move back
```

</details>

<details>
<summary>Scenario: a station alone is drawn as its node on a line of its own</summary>

```gherkin
@test @proved @spotOneStation
Scenario: a station alone is drawn as its node on a line of its own
  Given intent alone, now, with no move back
  When  mermaidChart draws it
  Then  it returns 6 lines, the second "  m0([\"● intent\"]):::now"
```

</details>

<details>
<summary>Scenario: no stations draw no chart, even with a move back</summary>

```gherkin
@test @proved @spotNoStations
Scenario: no stations draw no chart, even with a move back
  Given no station, and a move back from 2 to 1 at 14:02
  When  mermaidChart draws them
  Then  it returns no line
```

</details>

<details>
<summary>Scenario: no stations never draw the way out</summary>

```gherkin
@test @refuted @refuteNoStations
Scenario: no stations never draw the way out
  Given no station, and a move back from 2 to 1 at 14:02
  When  a test claims the chart has 7 lines
  Then  LemmaScript refuses that claim
```

</details>

<details>
<summary>Scenario: two stations of one milestone aren't in milestone order</summary>

```gherkin
@test @proved @spotDuplicateMilestone
Scenario: two stations of one milestone aren't in milestone order
  Given two stations of security testing, one done and one now
  When  ascending checks their order
  Then  it returns false, so mermaidChart never takes them
```

</details>

<details>
<summary>Scenario: a milestone twice is never in order</summary>

```gherkin
@test @refuted @refuteDuplicateMilestone
Scenario: a milestone twice is never in order
  Given two stations of security testing
  When  a test claims ascending returns true
  Then  LemmaScript refuses that claim
```

</details>

<details>
<summary>Scenario: sparse stations in milestone order are in order</summary>

```gherkin
@test @proved @spotSparseInOrder
Scenario: sparse stations in milestone order are in order
  Given the stations intent, reviewers and security testing
  When  ascending checks their order
  Then  it returns true
```

</details>

<details>
<summary>Scenario: sparse stations are never refused</summary>

```gherkin
@test @refuted @refuteSparseInOrder
Scenario: sparse stations are never refused
  Given the stations intent, reviewers and security testing
  When  a test claims ascending returns false
  Then  LemmaScript refuses that claim
```

</details>

<details>
<summary>Scenario: show --format mermaid draws each finished loop's tries: two tries at the reviewers and two at security testing</summary>

```gherkin
@unit @passed
Scenario: show --format mermaid draws each finished loop's tries: two tries at the reviewers and two at security testing
  Given a finished run: two reviews, a plan, approval, two attacks with a repair between them, then proved
  When  show --format mermaid prints the chart through mermaidGraph
  Then  it holds exactly three diamonds: m2{"✓ reviewers? · 2 tries"}:::done, m4{"✓ approval?"}:::done and m6{"✓ security? · 2 tries"}:::done
```

</details>

<details>
<summary>Scenario: a label of 30,000 characters draws whole</summary>

```gherkin
@unit @passed
Scenario: a label of 30,000 characters draws whole
  Given the contracts now with tries of 30,000 x's
  When  mermaidChart draws it
  Then  line 2 holds the whole label, with no stack overflow
```

</details>

</details>

<details>
<summary>Security testing can stop the plan when it is blocked or fails, and the chart draws that way out only when security testing is one of its stations</summary>

```mermaid
flowchart LR
  m5(["✓ code+proof"]):::done --> m6{"● security?"}:::now
  m6 -.->|blocked or failed| x(["stops"]):::todo
```

**Caption:** With security testing among the stations, a dotted arrow leads out of it to a stop node. Without it, no such arrow is drawn.

**Formal spec**

[`mermaid.ts:253-275`](https://github.com/githubnext/pdd-kit/blob/34953601a615c10a1c3400c93c5631fc0905529b/packages/core/src/progress/mermaid.ts#L253-L275)

```typescript
export function mermaidChart(stations: Station[], moves: MoveBack[]): string[] {
  //@ requires ascending(stations, stations.length)
  //@ type at nat
  //@ type j nat
  // Note: no stations draw no chart.
  //@ ensures stations.length === 0 ==> \result.length === 0
  // Note: a chart is a left-to-right flow chart.
  //@ ensures stations.length > 0 ==> \result.length === 5 + stepCount(stations.length) + wayOut(stations) + keptBefore(stations, moves, moves.length)
  //@ ensures stations.length > 0 ==> \result[0] === "flowchart LR"
  //@ ensures forall(k: nat, k + 1 < stations.length ==> 1 + k < \result.length && \result[1 + k] === "  " + stationNode(stations[k], stationLabel(stations[k])) + " " + (stations[k + 1].status === "to-do" ? "-.->" : "-->") + (stations[k].milestone === 6 ? "|proven|" : stations[k].milestone === 2 || stations[k].milestone === 4 ? "|yes|" : "") + " " + stationNode(stations[k + 1], stationLabel(stations[k + 1])))
  //@ ensures stations.length === 1 ==> 1 < \result.length && \result[1] === "  " + stationNode(stations[0], stationLabel(stations[0]))
  // Security testing can stop the plan when it is blocked or fails, and the chart draws that way out only when security testing is one of its stations
  //@ ensures stations.length > 0 && wayOut(stations) === 1 ==> \result[1 + stepCount(stations.length)] === "  m6 -.->|blocked or failed| x([\"stops\"]):::todo"
  //@ ensures stations.length > 0 ==> forall(k: nat, (k < moves.length && hasMilestone(stations, moves[k].from, stations.length) && hasMilestone(stations, moves[k].to, stations.length) && moves[k].to < moves[k].from) ==> lineAt(\result, 1 + stepCount(stations.length) + wayOut(stations) + keptBefore(stations, moves, k)) === "  m" + moves[k].from + " ==>|\"" + labelFrom((moves[k].from === 2 || moves[k].from === 4 ? "no" : "edit") + " · ↩ " + moves[k].clock, 0, false, false) + "\"| m" + moves[k].to)
  // Note: the four classes the nodes use.
  //@ ensures stations.length > 0 ==> \result[1 + stepCount(stations.length) + wayOut(stations) + keptBefore(stations, moves, moves.length)] === "  classDef done fill:#dafbe1,stroke:#1a7f37,color:#1a7f37"
  //@ ensures stations.length > 0 ==> \result[2 + stepCount(stations.length) + wayOut(stations) + keptBefore(stations, moves, moves.length)] === "  classDef now fill:#fff1e5,stroke:#bc4c00,color:#bc4c00,stroke-width:3px"
  //@ ensures stations.length > 0 ==> \result[3 + stepCount(stations.length) + wayOut(stations) + keptBefore(stations, moves, moves.length)] === "  classDef stopped fill:#ffebe9,stroke:#cf222e,color:#cf222e"
  //@ ensures stations.length > 0 ==> \result[4 + stepCount(stations.length) + wayOut(stations) + keptBefore(stations, moves, moves.length)] === "  classDef todo fill:#ffffff,stroke:#8c959f,color:#57606a,stroke-dasharray:4 3"
  // Note: each milestone is one station at most, so the chart draws each node one way.
  //@ ensures forall(i: nat, forall(k: nat, (i < k && k < stations.length) ==> stations[i].milestone < stations[k].milestone))
```

**Tests**

<details>
<summary>Scenario: with security testing among the stations, the way out follows the steps</summary>

```gherkin
@test @proved @spotSecurityWayOut
Scenario: with security testing among the stations, the way out follows the steps
  Given code+proof done and security testing now, with no move back
  When  mermaidChart draws them
  Then  it returns 7 lines
  And   line 3 is "  m6 -.->|blocked or failed| x([\"stops\"]):::todo"
```

</details>

<details>
<summary>Scenario: security testing is never drawn without its way out</summary>

```gherkin
@test @refuted @refuteSecurityWayOut
Scenario: security testing is never drawn without its way out
  Given code+proof done and security testing now
  When  a test claims the chart has 6 lines
  Then  LemmaScript refuses that claim
```

</details>

<details>
<summary>Scenario: no way out is drawn without security testing</summary>

```gherkin
@test @refuted @refuteTwoStations
Scenario: no way out is drawn without security testing
  Given intent done and the contracts now, redone once, with a move back from the contracts to intent at 14:02
  When  a test claims line 3 is the way out of security testing
  Then  LemmaScript refuses that claim
```

</details>

<details>
<summary>Scenario: a lone station draws no way out</summary>

```gherkin
@test @refuted @refuteOneStation
Scenario: a lone station draws no way out
  Given intent alone, now
  When  a test claims the chart has 7 lines
  Then  LemmaScript refuses that claim
```

</details>

</details>

<details>
<summary>Each move back is an arrow from the milestone it left to the one it went back to, labelled no or edit and its time, and each move back between two stations is drawn, in order</summary>

```mermaid
flowchart LR
  mv["moves, in history order"] --> back{"to an earlier milestone, both ends stations?"}
  back -- yes --> drawn["one thick arrow, in order"]
  back -- no --> left["no arrow"]
```

**Caption:** Only a move back between two stations of the chart becomes an arrow, and only when it goes strictly down: its target milestone is below its source. A move forward, a move to the same milestone and a move with an end that isn't a station draw nothing, so the chart names no node it lacks.

**Formal spec**

[`mermaid.ts:253-275`](https://github.com/githubnext/pdd-kit/blob/34953601a615c10a1c3400c93c5631fc0905529b/packages/core/src/progress/mermaid.ts#L253-L275)

```typescript
export function mermaidChart(stations: Station[], moves: MoveBack[]): string[] {
  //@ requires ascending(stations, stations.length)
  //@ type at nat
  //@ type j nat
  // Note: no stations draw no chart.
  //@ ensures stations.length === 0 ==> \result.length === 0
  // Note: a chart is a left-to-right flow chart.
  //@ ensures stations.length > 0 ==> \result.length === 5 + stepCount(stations.length) + wayOut(stations) + keptBefore(stations, moves, moves.length)
  //@ ensures stations.length > 0 ==> \result[0] === "flowchart LR"
  //@ ensures forall(k: nat, k + 1 < stations.length ==> 1 + k < \result.length && \result[1 + k] === "  " + stationNode(stations[k], stationLabel(stations[k])) + " " + (stations[k + 1].status === "to-do" ? "-.->" : "-->") + (stations[k].milestone === 6 ? "|proven|" : stations[k].milestone === 2 || stations[k].milestone === 4 ? "|yes|" : "") + " " + stationNode(stations[k + 1], stationLabel(stations[k + 1])))
  //@ ensures stations.length === 1 ==> 1 < \result.length && \result[1] === "  " + stationNode(stations[0], stationLabel(stations[0]))
  //@ ensures stations.length > 0 && wayOut(stations) === 1 ==> \result[1 + stepCount(stations.length)] === "  m6 -.->|blocked or failed| x([\"stops\"]):::todo"
  // Each move back is an arrow from the milestone it left to the one it went back to, labelled no or edit and its time, and each move back between two stations is drawn, in order
  //@ ensures stations.length > 0 ==> forall(k: nat, (k < moves.length && hasMilestone(stations, moves[k].from, stations.length) && hasMilestone(stations, moves[k].to, stations.length) && moves[k].to < moves[k].from) ==> lineAt(\result, 1 + stepCount(stations.length) + wayOut(stations) + keptBefore(stations, moves, k)) === "  m" + moves[k].from + " ==>|\"" + labelFrom((moves[k].from === 2 || moves[k].from === 4 ? "no" : "edit") + " · ↩ " + moves[k].clock, 0, false, false) + "\"| m" + moves[k].to)
  // Note: the four classes the nodes use.
  //@ ensures stations.length > 0 ==> \result[1 + stepCount(stations.length) + wayOut(stations) + keptBefore(stations, moves, moves.length)] === "  classDef done fill:#dafbe1,stroke:#1a7f37,color:#1a7f37"
  //@ ensures stations.length > 0 ==> \result[2 + stepCount(stations.length) + wayOut(stations) + keptBefore(stations, moves, moves.length)] === "  classDef now fill:#fff1e5,stroke:#bc4c00,color:#bc4c00,stroke-width:3px"
  //@ ensures stations.length > 0 ==> \result[3 + stepCount(stations.length) + wayOut(stations) + keptBefore(stations, moves, moves.length)] === "  classDef stopped fill:#ffebe9,stroke:#cf222e,color:#cf222e"
  //@ ensures stations.length > 0 ==> \result[4 + stepCount(stations.length) + wayOut(stations) + keptBefore(stations, moves, moves.length)] === "  classDef todo fill:#ffffff,stroke:#8c959f,color:#57606a,stroke-dasharray:4 3"
  // Note: each milestone is one station at most, so the chart draws each node one way.
  //@ ensures forall(i: nat, forall(k: nat, (i < k && k < stations.length) ==> stations[i].milestone < stations[k].milestone))
```

**Tests**

<details>
<summary>Scenario: a move back from a milestone that isn't a station draws no arrow</summary>

```gherkin
@test @proved @spotNoPhantomStation
Scenario: a move back from a milestone that isn't a station draws no arrow
  Given intent alone, now, and a move back from 6 to 0
  When  mermaidChart draws them
  Then  it returns 6 lines
```

</details>

<details>
<summary>Scenario: a phantom station is never drawn</summary>

```gherkin
@test @refuted @refuteNoPhantomStation
Scenario: a phantom station is never drawn
  Given intent alone, now, and a move back from 6 to 0
  When  a test claims the chart has 7 lines
  Then  LemmaScript refuses that claim
```

</details>

<details>
<summary>Scenario: between moves that join no stations, a move back between two stations is still drawn</summary>

```gherkin
@test @proved @spotKeptBetweenPhantoms
Scenario: between moves that join no stations, a move back between two stations is still drawn
  Given intent and the contracts, and the moves 6 to 0 at 14:02, 1 to 0 at 14:05 and 2 to 1 at 14:07
  When  mermaidChart draws them
  Then  it returns 7 lines
  And   line 3 is "  m1 ==>|\"edit · ↩ 14:05\"| m0"
```

</details>

<details>
<summary>Scenario: a phantom move is never drawn first</summary>

```gherkin
@test @refuted @refuteKeptBetweenPhantoms
Scenario: a phantom move is never drawn first
  Given the same stations and moves
  When  a test claims line 3 is the move from 6 to 0 at 14:02
  Then  LemmaScript refuses that claim
```

</details>

<details>
<summary>Scenario: a move back from a station to a milestone that isn't one draws no arrow</summary>

```gherkin
@test @proved @spotNoPhantomTarget
Scenario: a move back from a station to a milestone that isn't one draws no arrow
  Given the reviewers alone, now, and a move back from 2 to 1
  When  mermaidChart draws them
  Then  it returns 6 lines
```

</details>

<details>
<summary>Scenario: a phantom target is never drawn</summary>

```gherkin
@test @refuted @refuteNoPhantomTarget
Scenario: a phantom target is never drawn
  Given the reviewers alone, and a move back from 2 to 1
  When  a test claims the chart has 7 lines
  Then  LemmaScript refuses that claim
```

</details>

<details>
<summary>Scenario: only a move back draws an arrow</summary>

```gherkin
@test @proved @spotOnlyMovesBack
Scenario: only a move back draws an arrow
  Given intent and the contracts, and the moves 0 to 1, 1 to 0 and 1 to 1
  When  mermaidChart draws them
  Then  it returns 7 lines
  And   line 3 is "  m1 ==>|\"edit · ↩ 14:03\"| m0"
```

</details>

<details>
<summary>Scenario: a move forward is never drawn</summary>

```gherkin
@test @refuted @refuteOnlyMovesBack
Scenario: a move forward is never drawn
  Given intent and the contracts, and the moves 0 to 1, 1 to 0 and 1 to 1
  When  a test claims line 3 is the move from 0 to 1 at 14:02
  Then  LemmaScript refuses that claim
```

</details>

<details>
<summary>Scenario: a move to the same milestone is never drawn</summary>

```gherkin
@test @refuted @refuteOnlyMovesBackCount
Scenario: a move to the same milestone is never drawn
  Given intent and the contracts, and the moves 0 to 1, 1 to 0 and 1 to 1
  When  a test claims the chart has 8 lines
  Then  LemmaScript refuses that claim
```

</details>

</details>

## 2. `show --format mermaid` → [`stationNode`](https://github.com/githubnext/pdd-kit/blob/34953601a615c10a1c3400c93c5631fc0905529b/packages/core/src/progress/mermaid.ts#L118-L121)

- **Description:** Writes a station as a Mermaid node: a diamond for a decision, a rounded box for every other milestone, with its status's class.

### Formal Spec

<details>
<summary>Formal spec</summary>

[`mermaid.ts:118-121`](https://github.com/githubnext/pdd-kit/blob/34953601a615c10a1c3400c93c5631fc0905529b/packages/core/src/progress/mermaid.ts#L118-L121)

```typescript
export function stationNode(station: Station, label: string): string {
  // The three milestones that decide something are diamonds, every other milestone a rounded box, each in its status's class
  //@ ensures (station.milestone === 2 || station.milestone === 4 || station.milestone === 6) ==> \result === "m" + station.milestone + "{\"" + label + "\"}:::" + mermaidClass(station.status)
  //@ ensures !(station.milestone === 2 || station.milestone === 4 || station.milestone === 6) ==> \result === "m" + station.milestone + "([\"" + label + "\"]):::" + mermaidClass(station.status)
```

</details>

### Invariants

<details>
<summary>The three milestones that decide something are diamonds, every other milestone a rounded box, each in its status's class</summary>

```mermaid
flowchart LR
  m1(["✓ contracts · redone ×2"]):::done
  m2{"● reviewers? · try 2 of 5"}:::now
  classDef done fill:#dafbe1,stroke:#1a7f37,color:#1a7f37
  classDef now fill:#fff1e5,stroke:#bc4c00,color:#bc4c00,stroke-width:3px
```

**Caption:** A milestone that decides nothing is a rounded box, and a decision a diamond whose label ends in a question mark. The class gives the colour: green done, orange now; red stopped and white to do aren't shown here.

**Formal spec**

[`mermaid.ts:118-121`](https://github.com/githubnext/pdd-kit/blob/34953601a615c10a1c3400c93c5631fc0905529b/packages/core/src/progress/mermaid.ts#L118-L121)

```typescript
export function stationNode(station: Station, label: string): string {
  // The three milestones that decide something are diamonds, every other milestone a rounded box, each in its status's class
  //@ ensures (station.milestone === 2 || station.milestone === 4 || station.milestone === 6) ==> \result === "m" + station.milestone + "{\"" + label + "\"}:::" + mermaidClass(station.status)
  //@ ensures !(station.milestone === 2 || station.milestone === 4 || station.milestone === 6) ==> \result === "m" + station.milestone + "([\"" + label + "\"]):::" + mermaidClass(station.status)
```

[`mermaid.ts:156-158`](https://github.com/githubnext/pdd-kit/blob/34953601a615c10a1c3400c93c5631fc0905529b/packages/core/src/progress/mermaid.ts#L156-L158)

```typescript
export function nodeLine(station: Station): string {
  // Note: a lone station is its node on a line of its own.
  //@ ensures \result === "  " + stationNode(station, stationLabel(station))
```

[`mermaid.ts:103-105`](https://github.com/githubnext/pdd-kit/blob/34953601a615c10a1c3400c93c5631fc0905529b/packages/core/src/progress/mermaid.ts#L103-L105)

```typescript
export function stationText(station: Station): string {
  // Note: the label is the station's mark, its short name, a question mark on a decision, its tries, and how often it was redone.
  //@ ensures \result === statusMarkOf(station.status, false) + " " + milestoneShortName(station.milestone) + (station.milestone === 2 || station.milestone === 4 || station.milestone === 6 ? "?" : "") + (station.tries === "" ? "" : " · " + station.tries) + (station.redone > 0 ? " · redone ×" + station.redone : "")
```

[`mermaid.ts:92-97`](https://github.com/githubnext/pdd-kit/blob/34953601a615c10a1c3400c93c5631fc0905529b/packages/core/src/progress/mermaid.ts#L92-L97)

```typescript
export function mermaidClass(status: "done" | "now" | "to-do" | "stopped"): string {
  // Note: each status draws with its own class, and to do with todo.
  //@ ensures status === "done" ==> \result === "done"
  //@ ensures status === "now" ==> \result === "now"
  //@ ensures status === "stopped" ==> \result === "stopped"
  //@ ensures status === "to-do" ==> \result === "todo"
```

**Tests**

<details>
<summary>Scenario: the reviewers on their second try are a diamond marked now</summary>

```gherkin
@test @proved @spotReviewersDiamond
Scenario: the reviewers on their second try are a diamond marked now
  Given the reviewers, now, at try 2 of 5
  When  nodeLine writes the station
  Then  it returns "  m2{\"● reviewers? · try 2 of 5\"}:::now"
```

</details>

<details>
<summary>Scenario: a decision is never drawn as a box</summary>

```gherkin
@test @refuted @refuteReviewersDiamond
Scenario: a decision is never drawn as a box
  Given the reviewers, now, at try 2 of 5
  When  a test claims the node is the rounded box "  m2([\"● reviewers? · try 2 of 5\"]):::now"
  Then  LemmaScript refuses that claim
```

</details>

<details>
<summary>Scenario: the approval is a diamond too, still to do</summary>

```gherkin
@test @proved @spotApprovalDiamond
Scenario: the approval is a diamond too, still to do
  Given the approval, to do
  When  nodeLine writes the station
  Then  it returns "  m4{\"○ approval?\"}:::todo"
```

</details>

<details>
<summary>Scenario: the approval is never drawn as a box</summary>

```gherkin
@test @refuted @refuteApprovalDiamond
Scenario: the approval is never drawn as a box
  Given the approval, to do
  When  a test claims the node is the rounded box "  m4([\"○ approval?\"]):::todo"
  Then  LemmaScript refuses that claim
```

</details>

<details>
<summary>Scenario: a redone milestone that decides nothing is a rounded box that says how often</summary>

```gherkin
@test @proved @spotRedoneBox
Scenario: a redone milestone that decides nothing is a rounded box that says how often
  Given the contracts, done, redone twice
  When  nodeLine writes the station
  Then  it returns "  m1([\"✓ contracts · redone ×2\"]):::done"
```

</details>

<details>
<summary>Scenario: the redone count is never dropped</summary>

```gherkin
@test @refuted @refuteRedoneBox
Scenario: the redone count is never dropped
  Given the contracts, done, redone twice
  When  a test claims the node reads "✓ contracts" alone
  Then  LemmaScript refuses that claim
```

</details>

<details>
<summary>Scenario: stopped security testing is a diamond in the stopped class, with its tries</summary>

```gherkin
@test @proved @spotStoppedSecurity
Scenario: stopped security testing is a diamond in the stopped class, with its tries
  Given security testing, stopped, at try 3 of 10
  When  nodeLine writes the station
  Then  it returns "  m6{\"✗ security? · try 3 of 10\"}:::stopped"
```

</details>

<details>
<summary>Scenario: stopped is never drawn as now</summary>

```gherkin
@test @refuted @refuteStoppedSecurity
Scenario: stopped is never drawn as now
  Given security testing, stopped, at try 3 of 10
  When  a test claims the node is the same diamond in the class now
  Then  LemmaScript refuses that claim
```

</details>

</details>

## 3. `show --format mermaid` → [`stepLine`](https://github.com/githubnext/pdd-kit/blob/34953601a615c10a1c3400c93c5631fc0905529b/packages/core/src/progress/mermaid.ts#L147-L149)

- **Description:** Writes the arrow from a station to the next, with the answer a decision gives.

### Formal Spec

<details>
<summary>Formal spec</summary>

[`mermaid.ts:147-149`](https://github.com/githubnext/pdd-kit/blob/34953601a615c10a1c3400c93c5631fc0905529b/packages/core/src/progress/mermaid.ts#L147-L149)

```typescript
export function stepLine(station: Station, next: Station): string {
  // Each step leads to the next: dotted while the next is to do, solid once it is under way, answering yes out of the reviewers and the approval and proven out of security testing
  //@ ensures \result === "  " + stationNode(station, stationLabel(station)) + " " + (next.status === "to-do" ? "-.->" : "-->") + (station.milestone === 6 ? "|proven|" : station.milestone === 2 || station.milestone === 4 ? "|yes|" : "") + " " + stationNode(next, stationLabel(next))
```

</details>

### Invariants

<details>
<summary>Each step leads to the next: dotted while the next is to do, solid once it is under way, answering yes out of the reviewers and the approval and proven out of security testing</summary>

```mermaid
flowchart LR
  m2{"● reviewers?"}:::now -.->|yes| m3(["○ plan"]):::todo
  m6{"✓ security?"}:::done -->|proven| m7(["● ship"]):::now
```

**Caption:** A dotted arrow leads to a milestone still to do, a solid one to a milestone under way or done. The reviewers and the approval answer yes, security testing answers proven.

**Formal spec**

[`mermaid.ts:147-149`](https://github.com/githubnext/pdd-kit/blob/34953601a615c10a1c3400c93c5631fc0905529b/packages/core/src/progress/mermaid.ts#L147-L149)

```typescript
export function stepLine(station: Station, next: Station): string {
  // Each step leads to the next: dotted while the next is to do, solid once it is under way, answering yes out of the reviewers and the approval and proven out of security testing
  //@ ensures \result === "  " + stationNode(station, stationLabel(station)) + " " + (next.status === "to-do" ? "-.->" : "-->") + (station.milestone === 6 ? "|proven|" : station.milestone === 2 || station.milestone === 4 ? "|yes|" : "") + " " + stationNode(next, stationLabel(next))
```

**Tests**

<details>
<summary>Scenario: the step from the reviewers to a plan still to do is dotted and answers yes</summary>

```gherkin
@test @proved @spotDottedAhead
Scenario: the step from the reviewers to a plan still to do is dotted and answers yes
  Given the reviewers now and the plan to do
  When  stepLine writes the arrow
  Then  it returns "  m2{\"● reviewers? · try 2 of 5\"}:::now -.->|yes| m3([\"○ plan\"]):::todo"
```

</details>

<details>
<summary>Scenario: a step ahead is never solid</summary>

```gherkin
@test @refuted @refuteDottedAhead
Scenario: a step ahead is never solid
  Given the reviewers now and the plan to do
  When  a test claims the arrow is solid, -->
  Then  LemmaScript refuses that claim
```

</details>

<details>
<summary>Scenario: the step out of the approval answers yes</summary>

```gherkin
@test @proved @spotApprovalAnswersYes
Scenario: the step out of the approval answers yes
  Given the approval now and code+proof to do
  When  stepLine writes the arrow
  Then  it returns "  m4{\"● approval?\"}:::now -.->|yes| m5([\"○ code+proof\"]):::todo"
```

</details>

<details>
<summary>Scenario: the approval's step never answers nothing</summary>

```gherkin
@test @refuted @refuteApprovalAnswersYes
Scenario: the approval's step never answers nothing
  Given the approval now and code+proof to do
  When  a test claims the arrow is dotted and carries no |yes|
  Then  LemmaScript refuses that claim
```

</details>

<details>
<summary>Scenario: once shipping is under way, the step from security testing is solid and answers proven</summary>

```gherkin
@test @proved @spotSolidProven
Scenario: once shipping is under way, the step from security testing is solid and answers proven
  Given security testing done after 2 tries, and ship now
  When  stepLine writes the arrow
  Then  it returns "  m6{\"✓ security? · 2 tries\"}:::done -->|proven| m7([\"● ship\"]):::now"
```

</details>

<details>
<summary>Scenario: security testing never answers yes</summary>

```gherkin
@test @refuted @refuteSolidProven
Scenario: security testing never answers yes
  Given security testing done and ship now
  When  a test claims the arrow answers yes
  Then  LemmaScript refuses that claim
```

</details>

<details>
<summary>Scenario: a step between two done milestones is solid and answers nothing out of a box</summary>

```gherkin
@test @proved @spotDoneToDone
Scenario: a step between two done milestones is solid and answers nothing out of a box
  Given intent done and the contracts done
  When  stepLine writes the arrow
  Then  it returns "  m0([\"✓ intent\"]):::done --> m1([\"✓ contracts\"]):::done"
```

</details>

<details>
<summary>Scenario: a done step is never dotted</summary>

```gherkin
@test @refuted @refuteDoneToDone
Scenario: a done step is never dotted
  Given intent done and the contracts done
  When  a test claims the arrow is dotted
  Then  LemmaScript refuses that claim
```

</details>

<details>
<summary>Scenario: the step into stopped security testing is solid</summary>

```gherkin
@test @proved @spotDoneToStopped
Scenario: the step into stopped security testing is solid
  Given code+proof done and security testing stopped at try 3 of 10
  When  stepLine writes the arrow
  Then  it returns "  m5([\"✓ code+proof\"]):::done --> m6{\"✗ security? · try 3 of 10\"}:::stopped"
```

</details>

<details>
<summary>Scenario: a step into a stopped milestone is never dotted</summary>

```gherkin
@test @refuted @refuteDoneToStopped
Scenario: a step into a stopped milestone is never dotted
  Given code+proof done and security testing stopped
  When  a test claims the arrow is dotted
  Then  LemmaScript refuses that claim
```

</details>

</details>

## 4. `show --format mermaid` → [`moveLine`](https://github.com/githubnext/pdd-kit/blob/34953601a615c10a1c3400c93c5631fc0905529b/packages/core/src/progress/mermaid.ts#L167-L169)

- **Description:** Writes a move back as a thick arrow, labelled with its answer and its time.

### Formal Spec

<details>
<summary>Formal spec</summary>

[`mermaid.ts:167-169`](https://github.com/githubnext/pdd-kit/blob/34953601a615c10a1c3400c93c5631fc0905529b/packages/core/src/progress/mermaid.ts#L167-L169)

```typescript
export function moveLine(move: MoveBack): string {
  // Each move back is an arrow from the milestone it left to the one it went back to, labelled no or edit and its time
  //@ ensures \result === "  m" + move.from + " ==>|\"" + labelFrom((move.from === 2 || move.from === 4 ? "no" : "edit") + " · ↩ " + move.clock, 0, false, false) + "\"| m" + move.to
```

</details>

### Invariants

<details>
<summary>Each move back is an arrow from the milestone it left to the one it went back to, labelled no or edit and its time</summary>

```mermaid
flowchart LR
  m1(["contracts"]) ~~~ m2{"reviewers?"}
  m2 ==>|"no · ↩ 14:02"| m1
```

**Caption:** A move back out of the reviewers or the approval answers no; any other answers edit. The time is cleaned like any label.

**Formal spec**

[`mermaid.ts:167-169`](https://github.com/githubnext/pdd-kit/blob/34953601a615c10a1c3400c93c5631fc0905529b/packages/core/src/progress/mermaid.ts#L167-L169)

```typescript
export function moveLine(move: MoveBack): string {
  // Each move back is an arrow from the milestone it left to the one it went back to, labelled no or edit and its time
  //@ ensures \result === "  m" + move.from + " ==>|\"" + labelFrom((move.from === 2 || move.from === 4 ? "no" : "edit") + " · ↩ " + move.clock, 0, false, false) + "\"| m" + move.to
```

**Tests**

<details>
<summary>Scenario: a move back from the reviewers to the contracts answers no, with its time</summary>

```gherkin
@test @proved @spotMoveBack
Scenario: a move back from the reviewers to the contracts answers no, with its time
  Given a move back from 2 to 1 at 14:02
  When  moveLine writes the arrow
  Then  it returns "  m2 ==>|\"no · ↩ 14:02\"| m1"
```

</details>

<details>
<summary>Scenario: a move back never loses its answer</summary>

```gherkin
@test @refuted @refuteMoveBack
Scenario: a move back never loses its answer
  Given a move back from 2 to 1 at 14:02
  When  a test claims the label is "↩ 14:02"
  Then  LemmaScript refuses that claim
```

</details>

<details>
<summary>Scenario: a move back from security testing is an edit</summary>

```gherkin
@test @proved @spotEditBack
Scenario: a move back from security testing is an edit
  Given a move back from 6 to 1 at 16:40
  When  moveLine writes the arrow
  Then  it returns "  m6 ==>|\"edit · ↩ 16:40\"| m1"
```

</details>

<details>
<summary>Scenario: a move back from security testing never answers no</summary>

```gherkin
@test @refuted @refuteEditBack
Scenario: a move back from security testing never answers no
  Given a move back from 6 to 1 at 16:40
  When  a test claims the label is "no · ↩ 16:40"
  Then  LemmaScript refuses that claim
```

</details>

<details>
<summary>Scenario: a move back's time is cleaned, so it can't end the arrow or start a node</summary>

```gherkin
@test @proved @spotClockCleaned
Scenario: a move back's time is cleaned, so it can't end the arrow or start a node
  Given a move back from 1 to 0 whose time holds a quote, a bar, a line break and a bracket
  When  moveLine writes the arrow
  Then  it returns "  m1 ==>|\"edit · ↩ 14:02 m0 evil pwn\"| m0"
```

</details>

<details>
<summary>Scenario: a time is never left raw</summary>

```gherkin
@test @refuted @refuteClockCleaned
Scenario: a time is never left raw
  Given the same move back
  When  a test claims the label ends at 14:02 and a line break starts the node evil
  Then  LemmaScript refuses that claim
```

</details>

</details>

## 5. `show --format mermaid` → [`mermaidLabel`](https://github.com/githubnext/pdd-kit/blob/34953601a615c10a1c3400c93c5631fc0905529b/packages/core/src/progress/mermaid.ts#L55-L60)

- **Description:** Cleans a text for a quoted Mermaid label: no character that could close the node, and its spaces closed up.

### Formal Spec

<details>
<summary>Formal spec</summary>

[`mermaid.ts:55-60`](https://github.com/githubnext/pdd-kit/blob/34953601a615c10a1c3400c93c5631fc0905529b/packages/core/src/progress/mermaid.ts#L55-L60)

```typescript
export function mermaidLabel(text: string): string {
  //@ type i nat
  // Labels are quoted, so a slug can't break the flowchart
  //@ ensures forall(k: nat, k < \result.length ==> !isLabelSyntax(\result.slice(k, k + 1)))
  // Note: white space and every character that could end the node close up into single spaces, none starts or ends the label, and every other character is kept in order.
  //@ ensures \result === labelFrom(text, 0, false, false)
```

</details>

### Invariants

<details>
<summary>Labels are quoted, so a slug can't break the flowchart</summary>

```mermaid
flowchart LR
  raw["  a quote b, line break, bracket c  "] --> clean["a b c"]
```

**Caption:** Quotes, line breaks, backslashes, brackets, <, >, |, # and ; become spaces, every run of spaces becomes one, and none starts or ends the label. Every other character is kept in order.

**Formal spec**

[`mermaid.ts:55-60`](https://github.com/githubnext/pdd-kit/blob/34953601a615c10a1c3400c93c5631fc0905529b/packages/core/src/progress/mermaid.ts#L55-L60)

```typescript
export function mermaidLabel(text: string): string {
  //@ type i nat
  // Labels are quoted, so a slug can't break the flowchart
  //@ ensures forall(k: nat, k < \result.length ==> !isLabelSyntax(\result.slice(k, k + 1)))
  // Note: white space and every character that could end the node close up into single spaces, none starts or ends the label, and every other character is kept in order.
  //@ ensures \result === labelFrom(text, 0, false, false)
```

**Tests**

<details>
<summary>Scenario: a label loses its quotes, brackets and line breaks, and its spaces close up</summary>

```gherkin
@test @proved @spotLabelCleaned
Scenario: a label loses its quotes, brackets and line breaks, and its spaces close up
  Given the text '  a "b"', a line break, '[c] '
  When  mermaidLabel cleans it
  Then  it returns "a b c"
```

</details>

<details>
<summary>Scenario: a label never keeps its quotes</summary>

```gherkin
@test @refuted @refuteLabelCleaned
Scenario: a label never keeps its quotes
  Given the same text
  When  a test claims the result is 'a "b" [c]', its quotes and brackets kept
  Then  LemmaScript refuses that claim
```

</details>

<details>
<summary>Scenario: every character that could end a label counts as a space</summary>

```gherkin
@test @proved @spotLabelSyntaxGone
Scenario: every character that could end a label counts as a space
  Given a, then each of " \r \n \ [ ] { } ( ) < > | # ;, between the letters b to p
  When  mermaidLabel cleans it
  Then  it returns "a b c d e f g h i j k l m n o p"
```

</details>

<details>
<summary>Scenario: a # is never kept in a label</summary>

```gherkin
@test @refuted @refuteLabelSyntaxGone
Scenario: a # is never kept in a label
  Given the same text
  When  a test claims the result is "a b c d e f g h i j k l m n#o p", the # kept
  Then  LemmaScript refuses that claim
```

</details>

<details>
<summary>Scenario: a label keeps every other character as it is, in order</summary>

```gherkin
@test @proved @spotLabelKeeps
Scenario: a label keeps every other character as it is, in order
  Given a tab, then "✓  é·x+y "
  When  mermaidLabel cleans it
  Then  it returns "✓ é·x+y"
```

</details>

<details>
<summary>Scenario: a label never drops what it should keep</summary>

```gherkin
@test @refuted @refuteLabelKeeps
Scenario: a label never drops what it should keep
  Given a tab, then "✓  é·x+y "
  When  a test claims the result is ""
  Then  LemmaScript refuses that claim
```

</details>

<details>
<summary>Scenario: mermaidLabel cleans a 20,000-character label</summary>

```gherkin
@unit @passed
Scenario: mermaidLabel cleans a 20,000-character label
  Given a label of 20,000 a's, and one of 20,000 "ab " and line breaks
  When  mermaidLabel cleans them
  Then  the first comes back whole
  And   the second reads "ab" 20,000 times, one space apart
```

</details>

<details>
<summary>Scenario: mermaidLabel cleans as the regular expressions did</summary>

```gherkin
@unit @passed
Scenario: mermaidLabel cleans as the regular expressions did
  Given every character of the Basic Multilingual Plane but the surrogates, alone and between letters
  And   20,000 strings built from 19 parts with seed 7
  When  mermaidLabel and the regular expressions it replaced clean each
  Then  both give the same text every time
```

</details>

</details>

## 6. `/pdd-status`, `/pdd-graph`, `show`, `watch` → [`statusMarkOf`](https://github.com/githubnext/pdd-kit/blob/34953601a615c10a1c3400c93c5631fc0905529b/packages/core/src/progress/marks.ts#L13-L18)

- **Description:** Gives the mark the checklist and every drawing show for a status, in Unicode or in ASCII.

### Formal Spec

<details>
<summary>Formal spec</summary>

[`marks.ts:13-18`](https://github.com/githubnext/pdd-kit/blob/34953601a615c10a1c3400c93c5631fc0905529b/packages/core/src/progress/marks.ts#L13-L18)

```typescript
export function statusMarkOf(status: "done" | "now" | "to-do" | "stopped", ascii: boolean): string {
  // Each status has a mark of its own, in Unicode and in ASCII
  //@ ensures status === "done" ==> \result === (ascii ? "[x]" : "✓")
  //@ ensures status === "now" ==> \result === (ascii ? "[>]" : "●")
  //@ ensures status === "to-do" ==> \result === (ascii ? "[ ]" : "○")
  //@ ensures status === "stopped" ==> \result === (ascii ? "[!]" : "✗")
```

</details>

### Invariants

<details>
<summary>Each status has a mark of its own, in Unicode and in ASCII</summary>

```mermaid
flowchart LR
  d["done"] --> d1["✓ or [x]"]
  n["now"] --> n1["● or [>]"]
  t["to do"] --> t1["○ or [ ]"]
  s["stopped"] --> s1["✗ or [!]"]
```

**Caption:** Each status, left, gets its Unicode mark or its ASCII mark, right. The metro map and the compact line draw their own one-column ASCII marks; the checklist, the flow chart and Mermaid use these.

**Formal spec**

[`marks.ts:13-18`](https://github.com/githubnext/pdd-kit/blob/34953601a615c10a1c3400c93c5631fc0905529b/packages/core/src/progress/marks.ts#L13-L18)

```typescript
export function statusMarkOf(status: "done" | "now" | "to-do" | "stopped", ascii: boolean): string {
  // Each status has a mark of its own, in Unicode and in ASCII
  //@ ensures status === "done" ==> \result === (ascii ? "[x]" : "✓")
  //@ ensures status === "now" ==> \result === (ascii ? "[>]" : "●")
  //@ ensures status === "to-do" ==> \result === (ascii ? "[ ]" : "○")
  //@ ensures status === "stopped" ==> \result === (ascii ? "[!]" : "✗")
```

**Tests**

<details>
<summary>Scenario: in ASCII the current step is marked [>]</summary>

```gherkin
@test @proved @spotAsciiNow
Scenario: in ASCII the current step is marked [>]
  Given the status now, in ASCII
  When  statusMarkOf gives its mark
  Then  it returns "[>]"
```

</details>

<details>
<summary>Scenario: ASCII never keeps the Unicode marks</summary>

```gherkin
@test @refuted @refuteAsciiNow
Scenario: ASCII never keeps the Unicode marks
  Given the status now, in ASCII
  When  a test claims it returns "●"
  Then  LemmaScript refuses that claim
```

</details>

<details>
<summary>Scenario: in Unicode a stopped step is marked ✗</summary>

```gherkin
@test @proved @spotUnicodeStopped
Scenario: in Unicode a stopped step is marked ✗
  Given the status stopped, in Unicode
  When  statusMarkOf gives its mark
  Then  it returns "✗"
```

</details>

<details>
<summary>Scenario: in Unicode a done step is marked ✓</summary>

```gherkin
@test @proved @spotUnicodeDone
Scenario: in Unicode a done step is marked ✓
  Given the status done, in Unicode
  When  statusMarkOf gives its mark
  Then  it returns "✓"
```

</details>

<details>
<summary>Scenario: done is never marked as now</summary>

```gherkin
@test @refuted @refuteUnicodeDone
Scenario: done is never marked as now
  Given the status done, in Unicode
  When  a test claims it returns "●"
  Then  LemmaScript refuses that claim
```

</details>

<details>
<summary>Scenario: in ASCII a step to do is marked [ ]</summary>

```gherkin
@test @proved @spotAsciiToDo
Scenario: in ASCII a step to do is marked [ ]
  Given the status to do, in ASCII
  When  statusMarkOf gives its mark
  Then  it returns "[ ]"
```

</details>

<details>
<summary>Scenario: in ASCII a step to do is never crossed</summary>

```gherkin
@test @refuted @refuteAsciiToDo
Scenario: in ASCII a step to do is never crossed
  Given the status to do, in ASCII
  When  a test claims it returns "[x]"
  Then  LemmaScript refuses that claim
```

</details>

</details>

## 7. `/pdd-graph`, `show`, `watch` → [`milestoneShortName`](https://github.com/githubnext/pdd-kit/blob/34953601a615c10a1c3400c93c5631fc0905529b/packages/core/src/progress/marks.ts#L27-L29)

- **Description:** Gives the short name a drawing's station and a checklist move-back row use for a milestone.

### Formal Spec

<details>
<summary>Formal spec</summary>

[`marks.ts:27-29`](https://github.com/githubnext/pdd-kit/blob/34953601a615c10a1c3400c93c5631fc0905529b/packages/core/src/progress/marks.ts#L27-L29)

```typescript
export function milestoneShortName(index: number): string {
  // Each of the eight milestones has its short name, in the order a plan goes through them
  //@ ensures \result === (index === 0 ? "intent" : index === 1 ? "contracts" : index === 2 ? "reviewers" : index === 3 ? "plan" : index === 4 ? "approval" : index === 5 ? "code+proof" : index === 6 ? "security" : index === 7 ? "ship" : "")
```

</details>

### Invariants

<details>
<summary>Each of the eight milestones has its short name, in the order a plan goes through them</summary>

```mermaid
flowchart LR
  0["0 intent"] --> 1["1 contracts"] --> 2["2 reviewers"] --> 3["3 plan"] --> 4["4 approval"] --> 5["5 code+proof"] --> 6["6 security"] --> 7["7 ship"]
```

**Caption:** The eight short names in milestone order. Any other number has no name: "".

**Formal spec**

[`marks.ts:27-29`](https://github.com/githubnext/pdd-kit/blob/34953601a615c10a1c3400c93c5631fc0905529b/packages/core/src/progress/marks.ts#L27-L29)

```typescript
export function milestoneShortName(index: number): string {
  // Each of the eight milestones has its short name, in the order a plan goes through them
  //@ ensures \result === (index === 0 ? "intent" : index === 1 ? "contracts" : index === 2 ? "reviewers" : index === 3 ? "plan" : index === 4 ? "approval" : index === 5 ? "code+proof" : index === 6 ? "security" : index === 7 ? "ship" : "")
```

**Tests**

<details>
<summary>Scenario: the sixth milestone is the code and its proof</summary>

```gherkin
@test @proved @spotSixthMilestone
Scenario: the sixth milestone is the code and its proof
  Given milestone 5
  When  milestoneShortName names it
  Then  it returns "code+proof"
```

</details>

<details>
<summary>Scenario: milestones are never counted from one</summary>

```gherkin
@test @refuted @refuteSixthMilestone
Scenario: milestones are never counted from one
  Given milestone 5
  When  a test claims it returns "security"
  Then  LemmaScript refuses that claim
```

</details>

<details>
<summary>Scenario: past the eighth milestone there is no name</summary>

```gherkin
@test @proved @spotPastTheLast
Scenario: past the eighth milestone there is no name
  Given milestone 8
  When  milestoneShortName names it
  Then  it returns ""
```

</details>

</details>

## 8. `/pdd-status`, `/pdd-graph`, `show`, `watch` → [`milestoneLabel`](https://github.com/githubnext/pdd-kit/blob/34953601a615c10a1c3400c93c5631fc0905529b/packages/core/src/progress/marks.ts#L43-L45)

- **Description:** Gives the label the checklist's row shows for a milestone.

### Formal Spec

<details>
<summary>Formal spec</summary>

[`marks.ts:43-45`](https://github.com/githubnext/pdd-kit/blob/34953601a615c10a1c3400c93c5631fc0905529b/packages/core/src/progress/marks.ts#L43-L45)

```typescript
export function milestoneLabel(index: number): string {
  // Each of the eight milestones has its label, in the order a plan goes through them
  //@ ensures \result === (index === 0 ? "What it should do, and how to check it" : index === 1 ? "Contracts written and checked" : index === 2 ? "Reviewers agree with the contracts" : index === 3 ? "Plan written for you to read" : index === 4 ? "You approve the plan" : index === 5 ? "Code and its proof" : index === 6 ? "Proof passes security testing" : index === 7 ? "Build and CI check the proof" : "")
```

</details>

### Invariants

<details>
<summary>Each of the eight milestones has its label, in the order a plan goes through them</summary>

```mermaid
flowchart TB
  0["0 What it should do, and how to check it"] --> 1["1 Contracts written and checked"] --> 2["2 Reviewers agree with the contracts"] --> 3["3 Plan written for you to read"]
  3 --> 4["4 You approve the plan"] --> 5["5 Code and its proof"] --> 6["6 Proof passes security testing"] --> 7["7 Build and CI check the proof"]
```

**Caption:** The eight labels in milestone order. Any other number, below 0 or past 7, has no label: "".

**Formal spec**

[`marks.ts:43-45`](https://github.com/githubnext/pdd-kit/blob/34953601a615c10a1c3400c93c5631fc0905529b/packages/core/src/progress/marks.ts#L43-L45)

```typescript
export function milestoneLabel(index: number): string {
  // Each of the eight milestones has its label, in the order a plan goes through them
  //@ ensures \result === (index === 0 ? "What it should do, and how to check it" : index === 1 ? "Contracts written and checked" : index === 2 ? "Reviewers agree with the contracts" : index === 3 ? "Plan written for you to read" : index === 4 ? "You approve the plan" : index === 5 ? "Code and its proof" : index === 6 ? "Proof passes security testing" : index === 7 ? "Build and CI check the proof" : "")
```

**Tests**

<details>
<summary>Scenario: the first milestone's label asks what it should do</summary>

```gherkin
@test @proved @spotFirstLabel
Scenario: the first milestone's label asks what it should do
  Given milestone 0
  When  milestoneLabel names it
  Then  it returns "What it should do, and how to check it"
```

</details>

<details>
<summary>Scenario: labels are never counted from one</summary>

```gherkin
@test @refuted @refuteFirstLabel
Scenario: labels are never counted from one
  Given milestone 0
  When  a test claims it returns "Contracts written and checked"
  Then  LemmaScript refuses that claim
```

</details>

<details>
<summary>Scenario: the seventh milestone's label is security testing</summary>

```gherkin
@test @proved @spotSeventhLabel
Scenario: the seventh milestone's label is security testing
  Given milestone 6
  When  milestoneLabel names it
  Then  it returns "Proof passes security testing"
```

</details>

<details>
<summary>Scenario: the seventh label is never the code</summary>

```gherkin
@test @refuted @refuteSeventhLabel
Scenario: the seventh label is never the code
  Given milestone 6
  When  a test claims it returns "Code and its proof"
  Then  LemmaScript refuses that claim
```

</details>

<details>
<summary>Scenario: past the eighth milestone there is no label</summary>

```gherkin
@test @proved @spotLabelPastTheLast
Scenario: past the eighth milestone there is no label
  Given milestone 8
  When  milestoneLabel names it
  Then  it returns ""
```

</details>

<details>
<summary>Scenario: labels never wrap past the last</summary>

```gherkin
@test @refuted @refuteLabelPastTheLast
Scenario: labels never wrap past the last
  Given milestone 8
  When  a test claims it returns "What it should do, and how to check it"
  Then  LemmaScript refuses that claim
```

</details>

<details>
<summary>Scenario: before the first milestone there is no label</summary>

```gherkin
@test @proved @spotLabelBeforeTheFirst
Scenario: before the first milestone there is no label
  Given milestone -1
  When  milestoneLabel names it
  Then  it returns ""
```

</details>

</details>

# Glossary

<details>
<summary>Glossary</summary>

Shared vocabulary for humans and agents.

## The chart and its parts

**Station**:
A milestone as the chart draws it: which milestone (0 to 7), its status, its tries in words ("" for none) and how often it was redone, such as reviewers, now, "try 2 of 5", 0.
_Avoid_: node data, box

**MoveBack**:
A move back as the chart draws it: the milestone it left, the one it went back to, and its time as the chart prints it, such as 2, 1, "14:02".
_Avoid_: edge, jump

**Decision**:
One of the three milestones that decide something: the reviewers (2), the person's approval (4) and security testing (6). Each is drawn as a diamond, its label ending in a question mark.
_Avoid_: question node

**Class**:
The Mermaid style a node draws with: done, now, stopped, or todo for to do. Each sets the node's fill, outline and text colour.
_Avoid_: colour, theme

**stationNode**:
A station as a Mermaid node with a given label: `m<milestone>{"<label>"}:::<class>` for a **decision**, `m<milestone>(["<label>"]):::<class>` for any other.
_Avoid_: node writer

**stationText**:
A station's label before cleaning: its Unicode mark, its short name, "?" on a **decision**, then " · " and its tries when it has some, then " · redone ×N" when it was redone.
_Avoid_: raw label

**stationLabel**:
**stationText** cleaned as **mermaidLabel** cleans it.
_Avoid_: clean label

**mermaidClass**:
The **class** a status draws with: its own name, and todo for to do.
_Avoid_: status style

**mermaidLabel**:
A text cleaned for a quoted Mermaid label: each character **isLabelSyntax** names counts as a space, each run of spaces becomes one, none starts or ends it, and every other character stays in order. It computes **labelFrom** with a loop.
_Avoid_: escape

**labelFrom**:
What a label keeps of a text from a given character on, defined one character at a time. The proofs read it; the code calls **mermaidLabel**, its loop.
_Avoid_: label helper

**isLabelSyntax**:
Whether a character could end a quoted label or its node: a quote, a carriage return, a line feed, a backslash, a bracket of any kind, <, >, |, # or ;.
_Avoid_: unsafe character

**isLabelSpace**:
Whether a character is white space as JavaScript's `\s` reads it.
_Avoid_: whitespace test

**stepCount**:
How many lines the stations take: one per arrow between two stations, or one for a station alone.
_Avoid_: line count

**wayOut**:
1 when security testing is among the stations, so the chart draws its way out, else 0.
_Avoid_: stop flag

**hasMilestone**:
Whether one of the first `n` stations is a given milestone.
_Avoid_: contains

**keptBefore**:
How many of the first `n` moves go back from one station to an earlier station: the ones the chart draws.
_Avoid_: edge count

**lineAt**:
Line `i` of a list of lines, or "" past its end.
_Avoid_: get

**ascending**:
Whether the stations come in milestone order, each milestone at most once. A gap, such as intent, reviewers, security testing, is in order.
_Avoid_: sorted

## Marks and names

**Mark**:
The symbol a status shows: ✓ ● ○ ✗ in Unicode, [x] [>] [ ] [!] in ASCII.
_Avoid_: icon, glyph

**Short name**:
A milestone's name on a drawing's station: intent, contracts, reviewers, plan, approval, code+proof, security, ship.
_Avoid_: abbreviation

**Label**:
A milestone's name on a checklist row, such as "Reviewers agree with the contracts".
_Avoid_: title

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

## Relationships

- A chart has one node per **station** and one thick arrow per **MoveBack** between two stations, in the order the moves were made.
- A **station** has one **mark**, one **short name** and one **class**, all from its status and milestone.
- The checklist uses the **label**, and the drawings use the **short name**, of the same milestone.

## Flagged ambiguities

- "Label" means a checklist row's text in marks.ts and a node's or arrow's quoted text in mermaid.ts. Settled: **Label** is the checklist's text, and a node's text is its **stationLabel**.
- "Move back" and "jump" name the same thing. Settled: this plan says move back.

## Trusted Computing Base

**The adapter mermaidGraph in graph.ts** *(assumed)*:
It reads the record, takes the **stations** from render.ts's `progressGroups` (one per milestone item, in order), the moves from `allMoves` over the drawn plan, and each move's time from its recorded entry through `clockOf`. It returns nothing when the chart has no line. Unit tests cover it: every move back drawn, folded ones included, each with its own time, in history order, a refused move left out, and finished tries. It is tested, not proven. → [`graph.ts:53-61`](https://github.com/githubnext/pdd-kit/blob/34953601a615c10a1c3400c93c5631fc0905529b/packages/core/src/progress/graph.ts#L53-L61)

**progressGroupsOf and allMoves** *(assumed)*:
The items and the moves back the chart reads are proven in the graph-rules plan: the groups and items of the focused plan, and every move back the history records, once each, in history order. → [`graph-rules.ts:498-503`](https://github.com/githubnext/pdd-kit/blob/11be7da57c1316e890deb8184ed942e78885917a/packages/core/src/progress/graph-rules.ts#L498-L503)

**isLabelSpace and isLabelSyntax** *(assumed)*:
Their contracts say only that each call is the function itself, because LemmaScript's clauses read no `\r` and no `\u` escape. A unit test checks both against the regular expressions they replaced on every character of the Basic Multilingual Plane. → [`mermaid.ts:22-36`](https://github.com/githubnext/pdd-kit/blob/34953601a615c10a1c3400c93c5631fc0905529b/packages/core/src/progress/mermaid.ts#L22-L36)

**Characters as Lean reads them** *(assumed)*:
Lean reads a string as its characters, and JavaScript as UTF-16 code units. They agree on text without lone surrogates; render.ts writes a lone surrogate as U+FFFD before the chart sees it. → [`render.ts:119-128`](https://github.com/githubnext/pdd-kit/blob/34953601a615c10a1c3400c93c5631fc0905529b/packages/core/src/progress/render.ts#L119-L128)

**lsc-translation** *(assumed)*:
LemmaScript's translator writes Lean that means what the TypeScript means. Nothing checks this translation. The Node tests run the same proof tests on the TypeScript. → [`mermaid.ts:253-275`](https://github.com/githubnext/pdd-kit/blob/34953601a615c10a1c3400c93c5631fc0905529b/packages/core/src/progress/mermaid.ts#L253-L275)

**How GitHub draws Mermaid** *(assumed)*:
The chart is text. Nothing checks how GitHub or another viewer lays it out or colours it. → [`mermaid.ts:253-275`](https://github.com/githubnext/pdd-kit/blob/34953601a615c10a1c3400c93c5631fc0905529b/packages/core/src/progress/mermaid.ts#L253-L275)

</details>
