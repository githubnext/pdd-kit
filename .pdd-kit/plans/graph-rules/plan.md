# Shared progress facts Specification

| Author(s) | Tags |
| --- | --- |
| Disa Mhembere | `progress`, `LemmaScript`, `moves back`, `checklist`, `graph` |

# Summary

- **What it does:** Works out the facts the checklist and every drawing show for a plan: each milestone's status, its moves back, and how often it was redone, repaired and tried. It also builds the groups and items both views draw, chooses the plan to show, and lists every move back for the Mermaid chart. LemmaScript checked each rule for every history.
- **Entrypoints:**
  - `milestoneStatus`: Gives the status that the checklist and the graph show for one milestone of a plan.
  - `isJump`: Says whether one entry of a plan's history moved the plan back to an earlier milestone.
  - `redoneCount`: Counts how many times a milestone was redone, for its "redone ×N" note.
  - `leftCount`: Counts the moves back out of a milestone, which decides whether the milestone shows any move-back rows.
  - `foldStart`: Gives the first entry whose move back out of a milestone is shown, so that older moves fold into one "+N earlier" row.
  - `repairCount`: Counts the repairs that the current round of proving made, for the "N repairs" note.
  - `lastTry`: Gives how many tries a finished review or security loop took, for its "N tries" note.
  - `/pdd-status`, `/pdd-graph`, `show`, `watch` → `progressGroupsOf`: Builds the groups and items that the checklist and every drawing show: the setup, then the inline check or the focused plan's Plan, Prove and Ship, each milestone with its fold and moves back.
  - `/pdd-status`, `/pdd-graph`, `show`, `watch` → `focusIndex`: Chooses the plan the person is most likely looking at, among the record's plans.
  - `show --format mermaid` → `allMoves`: Lists every move back the plan's history records, none folded, for the Mermaid chart.

# Entrypoints

## 1. [`milestoneStatus`](https://github.com/githubnext/pdd-kit/blob/8c58974a1f6ee5e755383d09bcb7b2e5f66190c9/packages/core/src/progress/graph-rules.ts#L20-L30)

- **Description:** Gives the status that the checklist and the graph show for one milestone of a plan.

### Formal Spec

<details>
<summary>Formal spec</summary>

[`graph-rules.ts:20-25`](https://github.com/githubnext/pdd-kit/blob/8c58974a1f6ee5e755383d09bcb7b2e5f66190c9/packages/core/src/progress/graph-rules.ts#L20-L25)

```typescript
export function milestoneStatus(index: number, at: number, finished: boolean, stopped: boolean): MilestoneStatus {
  // Every milestone before the plan's is done, every one after it is to do, and the plan's own is done, stopped or now
  //@ ensures \result === "done" <==> (index < at || (index === at && finished))
  //@ ensures \result === "to-do" <==> index > at
  //@ ensures \result === "stopped" <==> (index === at && !finished && stopped)
  //@ ensures \result === "now" <==> (index === at && !finished && !stopped)
```

</details>

### Invariants

<details>
<summary>Every milestone before the plan's is done, every one after it is to do, and the plan's own is done, stopped or now</summary>

```mermaid
flowchart LR
    ask["milestone index, plan on milestone at"] --> before{"index before at?"}
    before -- yes --> done1["done"]
    before -- no --> after{"index after at?"}
    after -- yes --> todo["to-do"]
    after -- no --> fin{"the plan's step finishes it?"}
    fin -- yes --> done2["done"]
    fin -- no --> stop{"the step is blocked or failed?"}
    stop -- yes --> stopped["stopped"]
    stop -- no --> now["now"]
```

**Caption:** The status of one milestone, decided from left to right. A finished milestone is done even when its step also stopped.

**Formal spec**

[`graph-rules.ts:20-25`](https://github.com/githubnext/pdd-kit/blob/8c58974a1f6ee5e755383d09bcb7b2e5f66190c9/packages/core/src/progress/graph-rules.ts#L20-L25)

```typescript
export function milestoneStatus(index: number, at: number, finished: boolean, stopped: boolean): MilestoneStatus {
  // Every milestone before the plan's is done, every one after it is to do, and the plan's own is done, stopped or now
  //@ ensures \result === "done" <==> (index < at || (index === at && finished))
  //@ ensures \result === "to-do" <==> index > at
  //@ ensures \result === "stopped" <==> (index === at && !finished && stopped)
  //@ ensures \result === "now" <==> (index === at && !finished && !stopped)
```

**Tests**

<details>
<summary>Scenario: the first milestone is to do before the plan records a step</summary>

```gherkin
@test @proved @spotUnstartedMilestone
Scenario: the first milestone is to do before the plan records a step
  Given a plan with no recorded step, so at is -1
  When  milestoneStatus asks for milestone 0, not finished and not stopped
  Then  it returns "to-do"
```

</details>

<details>
<summary>Scenario: a finished milestone is done even when its step stopped</summary>

```gherkin
@test @proved @spotFinishedBeatsStopped
Scenario: a finished milestone is done even when its step stopped
  Given the plan is on milestone 5
  When  milestoneStatus asks for milestone 5, finished and stopped
  Then  it returns "done"
```

</details>

<details>
<summary>Scenario: an unfinished milestone whose step stopped is stopped</summary>

```gherkin
@test @proved @spotStoppedMilestone
Scenario: an unfinished milestone whose step stopped is stopped
  Given the plan is on milestone 6
  When  milestoneStatus asks for milestone 6, not finished and stopped
  Then  it returns "stopped"
```

</details>

<details>
<summary>Scenario: an unfinished milestone that has not stopped is now</summary>

```gherkin
@test @proved @spotCurrentMilestone
Scenario: an unfinished milestone that has not stopped is now
  Given the plan is on milestone 3
  When  milestoneStatus asks for milestone 3, not finished and not stopped
  Then  it returns "now"
```

</details>

<details>
<summary>Scenario: a finished milestone can't show as stopped</summary>

```gherkin
@test @refuted @refuteFinishedBeatsStopped
Scenario: a finished milestone can't show as stopped
  Given the plan is on milestone 5
  When  a test claims milestoneStatus returns "stopped" for milestone 5, finished and stopped
  Then  LemmaScript refuses that claim
```

</details>

</details>

## 2. [`isJump`](https://github.com/githubnext/pdd-kit/blob/8c58974a1f6ee5e755383d09bcb7b2e5f66190c9/packages/core/src/progress/graph-rules.ts#L36-L42)

- **Description:** Says whether one entry of a plan's history moved the plan back to an earlier milestone.

### Formal Spec

<details>
<summary>Formal spec</summary>

[`graph-rules.ts:36-40`](https://github.com/githubnext/pdd-kit/blob/8c58974a1f6ee5e755383d09bcb7b2e5f66190c9/packages/core/src/progress/graph-rules.ts#L36-L40)

```typescript
//@ pure
export function isJump(ms: number[], legal: boolean[], k: number): boolean {
  //@ type k nat
  // Note: the rule itself, so the counts' proofs and their callers can rely on it.
  //@ ensures \result <==> (k >= 1 && k < ms.length && k < legal.length && legal[k] === true && ms[k] < ms[k - 1])
```

</details>

## 3. [`redoneCount`](https://github.com/githubnext/pdd-kit/blob/8c58974a1f6ee5e755383d09bcb7b2e5f66190c9/packages/core/src/progress/graph-rules.ts#L63-L78)

- **Description:** Counts how many times a milestone was redone, for its "redone ×N" note.

### Formal Spec

<details>
<summary>Formal spec</summary>

[`graph-rules.ts:63-67`](https://github.com/githubnext/pdd-kit/blob/8c58974a1f6ee5e755383d09bcb7b2e5f66190c9/packages/core/src/progress/graph-rules.ts#L63-L67)

```typescript
export function redoneCount(ms: number[], legal: boolean[], m: number): number {
  //@ requires legal.length === ms.length
  //@ type k nat
  // A milestone counts once as redone for each move back into it that the history records
  //@ ensures \result === jumpsInto(ms, legal, m, ms.length)
```

</details>

### Invariants

<details>
<summary>A milestone counts once as redone for each move back into it that the history records</summary>

```mermaid
flowchart LR
    e0["0: intent"] --> e1["1: contracts"] --> e2["2: reviewers"]
    e2 -- "move back" --> e3["3: contracts, redone 1"]
    e3 --> e4["4: reviewers"]
    e4 -- "move back" --> e5["5: contracts, redone 2"]
    e5 -- "move back out of contracts" --> e6["6: intent"]
```

**Caption:** The history 0, 1, 2, 1, 2, 1, 0 moves back into the contracts twice, so the contracts were redone twice. The move from the contracts back to the intent doesn't count for the contracts.

**Formal spec**

[`graph-rules.ts:63-67`](https://github.com/githubnext/pdd-kit/blob/8c58974a1f6ee5e755383d09bcb7b2e5f66190c9/packages/core/src/progress/graph-rules.ts#L63-L67)

```typescript
export function redoneCount(ms: number[], legal: boolean[], m: number): number {
  //@ requires legal.length === ms.length
  //@ type k nat
  // A milestone counts once as redone for each move back into it that the history records
  //@ ensures \result === jumpsInto(ms, legal, m, ms.length)
```

[`graph-rules.ts:36-40`](https://github.com/githubnext/pdd-kit/blob/8c58974a1f6ee5e755383d09bcb7b2e5f66190c9/packages/core/src/progress/graph-rules.ts#L36-L40)

```typescript
//@ pure
export function isJump(ms: number[], legal: boolean[], k: number): boolean {
  //@ type k nat
  // Note: the rule itself, so the counts' proofs and their callers can rely on it.
  //@ ensures \result <==> (k >= 1 && k < ms.length && k < legal.length && legal[k] === true && ms[k] < ms[k - 1])
```

[`graph-rules.ts:45-51`](https://github.com/githubnext/pdd-kit/blob/8c58974a1f6ee5e755383d09bcb7b2e5f66190c9/packages/core/src/progress/graph-rules.ts#L45-L51)

```typescript
//@ pure
export function jumpsInto(ms: number[], legal: boolean[], m: number, n: number): number {
  //@ type n nat
  //@ decreases n
  if (n <= 0 || n > ms.length) return 0;
  return jumpsInto(ms, legal, m, n - 1) + (isJump(ms, legal, n - 1) && ms[n - 1]! === m ? 1 : 0);
}
```

**Tests**

<details>
<summary>Scenario: the first entry is never a move back into its milestone</summary>

```gherkin
@test @proved @spotFirstEntryNotRedone
Scenario: the first entry is never a move back into its milestone
  Given a history of one entry, on milestone 2
  When  redoneCount counts milestone 2
  Then  it returns 0
```

</details>

<details>
<summary>Scenario: staying on a milestone doesn't redo it</summary>

```gherkin
@test @proved @spotEqualMilestonesNotRedone
Scenario: staying on a milestone doesn't redo it
  Given the history 0, 1, 1
  When  redoneCount counts milestone 1
  Then  it returns 0
```

</details>

<details>
<summary>Scenario: two moves back into the contracts redo them twice</summary>

```gherkin
@test @proved @spotJumpsLandingOnMilestone
Scenario: two moves back into the contracts redo them twice
  Given the history 0, 1, 2, 1, 2, 1, 0, every move allowed
  When  redoneCount counts milestone 1
  Then  it returns 2
```

</details>

<details>
<summary>Scenario: a move back that the record's rules refuse redoes nothing</summary>

```gherkin
@test @proved @spotRefusedMoveNotRedone
Scenario: a move back that the record's rules refuse redoes nothing
  Given the history 0, 1, 2, 3, 4, 5, 6, 5
  And   the last move, from a passing proof back to writing the code, is refused
  When  redoneCount counts milestone 5
  Then  it returns 0
```

</details>

<details>
<summary>Scenario: the same move back redoes the milestone once the rules allow it</summary>

```gherkin
@test @proved @spotAllowedMoveRedone
Scenario: the same move back redoes the milestone once the rules allow it
  Given the history 0, 1, 2, 3, 4, 5, 6, 5
  And   the last move, from security testing back to writing the code, is allowed
  When  redoneCount counts milestone 5
  Then  it returns 1
```

</details>

<details>
<summary>Scenario: a move back out of the contracts doesn't count as redoing them</summary>

```gherkin
@test @refuted @refuteJumpsLandingOnMilestone
Scenario: a move back out of the contracts doesn't count as redoing them
  Given the history 0, 1, 2, 1, 2, 1, 0, every move allowed
  When  a test claims redoneCount returns 1 for milestone 1
  Then  LemmaScript refuses that claim
```

</details>

<details>
<summary>Scenario: a refused move back can't count as a redo</summary>

```gherkin
@test @refuted @refuteRefusedMoveNotRedone
Scenario: a refused move back can't count as a redo
  Given the history 0, 1, 2, 3, 4, 5, 6, 5, its last move refused
  When  a test claims redoneCount returns 1 for milestone 5
  Then  LemmaScript refuses that claim
```

</details>

</details>

## 4. [`leftCount`](https://github.com/githubnext/pdd-kit/blob/8c58974a1f6ee5e755383d09bcb7b2e5f66190c9/packages/core/src/progress/graph-rules.ts#L81-L96)

- **Description:** Counts the moves back out of a milestone, which decides whether the milestone shows any move-back rows.

### Formal Spec

<details>
<summary>Formal spec</summary>

[`graph-rules.ts:81-85`](https://github.com/githubnext/pdd-kit/blob/8c58974a1f6ee5e755383d09bcb7b2e5f66190c9/packages/core/src/progress/graph-rules.ts#L81-L85)

```typescript
export function leftCount(ms: number[], legal: boolean[], m: number): number {
  //@ requires legal.length === ms.length
  //@ type k nat
  // Note: a call is the count itself, which foldStart's proof uses.
  //@ ensures \result === jumpsOutOf(ms, legal, m, ms.length)
```

</details>

## 5. [`foldStart`](https://github.com/githubnext/pdd-kit/blob/8c58974a1f6ee5e755383d09bcb7b2e5f66190c9/packages/core/src/progress/graph-rules.ts#L102-L136)

- **Description:** Gives the first entry whose move back out of a milestone is shown, so that older moves fold into one "+N earlier" row.

### Formal Spec

<details>
<summary>Formal spec</summary>

[`graph-rules.ts:102-111`](https://github.com/githubnext/pdd-kit/blob/8c58974a1f6ee5e755383d09bcb7b2e5f66190c9/packages/core/src/progress/graph-rules.ts#L102-L111)

```typescript
export function foldStart(ms: number[], legal: boolean[], m: number): number {
  //@ requires legal.length === ms.length
  //@ type k nat
  //@ type start nat
  //@ type \result nat
  // A milestone shows its three most recent moves back and folds every older one
  //@ ensures \result <= ms.length
  //@ ensures jumpsOutOf(ms, legal, m, ms.length) - jumpsOutOf(ms, legal, m, \result) === (jumpsOutOf(ms, legal, m, ms.length) < shownJumps ? jumpsOutOf(ms, legal, m, ms.length) : shownJumps)
  //@ ensures jumpsOutOf(ms, legal, m, ms.length) <= shownJumps ==> \result === 0
  //@ ensures jumpsOutOf(ms, legal, m, ms.length) > shownJumps ==> (\result >= 1 && \result < ms.length && isJump(ms, legal, \result) && ms[\result - 1] === m)
```

</details>

### Invariants

<details>
<summary>A milestone shows its three most recent moves back and folds every older one</summary>

```mermaid
flowchart LR
    subgraph Folded["folded: +1 earlier"]
        j2["entry 2: reviewers to contracts"]
    end
    subgraph Shown["shown"]
        j4["entry 4: reviewers to contracts"]
        j6["entry 6: reviewers to contracts"]
        j9["entry 9: reviewers to contracts"]
    end
    j2 --> j4 --> j6 --> j9
```

**Caption:** The history 0, 2, 1, 2, 1, 2, 1, 0, 2, 1 moves back out of the reviewers four times. foldStart returns 4, so the three moves from entry 4 on are shown and the move at entry 2 folds.

**Formal spec**

[`graph-rules.ts:102-111`](https://github.com/githubnext/pdd-kit/blob/8c58974a1f6ee5e755383d09bcb7b2e5f66190c9/packages/core/src/progress/graph-rules.ts#L102-L111)

```typescript
export function foldStart(ms: number[], legal: boolean[], m: number): number {
  //@ requires legal.length === ms.length
  //@ type k nat
  //@ type start nat
  //@ type \result nat
  // A milestone shows its three most recent moves back and folds every older one
  //@ ensures \result <= ms.length
  //@ ensures jumpsOutOf(ms, legal, m, ms.length) - jumpsOutOf(ms, legal, m, \result) === (jumpsOutOf(ms, legal, m, ms.length) < shownJumps ? jumpsOutOf(ms, legal, m, ms.length) : shownJumps)
  //@ ensures jumpsOutOf(ms, legal, m, ms.length) <= shownJumps ==> \result === 0
  //@ ensures jumpsOutOf(ms, legal, m, ms.length) > shownJumps ==> (\result >= 1 && \result < ms.length && isJump(ms, legal, \result) && ms[\result - 1] === m)
```

[`graph-rules.ts:81-85`](https://github.com/githubnext/pdd-kit/blob/8c58974a1f6ee5e755383d09bcb7b2e5f66190c9/packages/core/src/progress/graph-rules.ts#L81-L85)

```typescript
export function leftCount(ms: number[], legal: boolean[], m: number): number {
  //@ requires legal.length === ms.length
  //@ type k nat
  // Note: a call is the count itself, which foldStart's proof uses.
  //@ ensures \result === jumpsOutOf(ms, legal, m, ms.length)
```

[`graph-rules.ts:36-40`](https://github.com/githubnext/pdd-kit/blob/8c58974a1f6ee5e755383d09bcb7b2e5f66190c9/packages/core/src/progress/graph-rules.ts#L36-L40)

```typescript
//@ pure
export function isJump(ms: number[], legal: boolean[], k: number): boolean {
  //@ type k nat
  // Note: the rule itself, so the counts' proofs and their callers can rely on it.
  //@ ensures \result <==> (k >= 1 && k < ms.length && k < legal.length && legal[k] === true && ms[k] < ms[k - 1])
```

[`graph-rules.ts:54-60`](https://github.com/githubnext/pdd-kit/blob/8c58974a1f6ee5e755383d09bcb7b2e5f66190c9/packages/core/src/progress/graph-rules.ts#L54-L60)

```typescript
//@ pure
export function jumpsOutOf(ms: number[], legal: boolean[], m: number, n: number): number {
  //@ type n nat
  //@ decreases n
  if (n <= 0 || n > ms.length) return 0;
  return jumpsOutOf(ms, legal, m, n - 1) + (n >= 2 && isJump(ms, legal, n - 1) && ms[n - 2]! === m ? 1 : 0);
}
```

[`graph-rules.ts:14`](https://github.com/githubnext/pdd-kit/blob/8c58974a1f6ee5e755383d09bcb7b2e5f66190c9/packages/core/src/progress/graph-rules.ts#L14)

```typescript
export const shownJumps = 3;
```

**Tests**

<details>
<summary>Scenario: a history of one entry has no move back out of its milestone</summary>

```gherkin
@test @proved @spotSingleEntryNotLeft
Scenario: a history of one entry has no move back out of its milestone
  Given a history of one entry, on milestone 2
  When  leftCount counts milestone 2
  Then  it returns 0
```

</details>

<details>
<summary>Scenario: staying on a milestone is no move back out of it</summary>

```gherkin
@test @proved @spotEqualMilestonesNotLeft
Scenario: staying on a milestone is no move back out of it
  Given the history 0, 1, 1
  When  leftCount counts milestone 1
  Then  it returns 0
```

</details>

<details>
<summary>Scenario: the contracts have one move back out, from the contracts to the intent</summary>

```gherkin
@test @proved @spotJumpsLeavingMilestone
Scenario: the contracts have one move back out, from the contracts to the intent
  Given the history 0, 1, 2, 1, 2, 1, 0, every move allowed
  When  leftCount counts milestone 1
  Then  it returns 1
```

</details>

<details>
<summary>Scenario: exactly three moves back out of the reviewers fold nothing</summary>

```gherkin
@test @proved @spotThreeJumpsDoNotFold
Scenario: exactly three moves back out of the reviewers fold nothing
  Given the history 0, 1, 2, 1, 2, 1, 2, 1, every move allowed
  When  foldStart asks where milestone 2's shown moves start
  Then  it returns 0
```

</details>

<details>
<summary>Scenario: with four moves back out of the reviewers, the shown moves start at the third most recent</summary>

```gherkin
@test @proved @spotFourJumpsFoldToThirdMostRecent
Scenario: with four moves back out of the reviewers, the shown moves start at the third most recent
  Given the history 0, 2, 1, 2, 1, 2, 1, 0, 2, 1, every move allowed
  When  foldStart asks where milestone 2's shown moves start
  Then  it returns 4, the entry of the third most recent move back
```

</details>

<details>
<summary>Scenario: moves back into the contracts don't count as moves back out of them</summary>

```gherkin
@test @refuted @refuteJumpsLeavingMilestone
Scenario: moves back into the contracts don't count as moves back out of them
  Given the history 0, 1, 2, 1, 2, 1, 0, every move allowed
  When  a test claims leftCount returns 2 for milestone 1
  Then  LemmaScript refuses that claim
```

</details>

<details>
<summary>Scenario: the shown moves can't start at the entry before the move back</summary>

```gherkin
@test @refuted @refuteFourJumpsFoldToThirdMostRecent
Scenario: the shown moves can't start at the entry before the move back
  Given the history 0, 2, 1, 2, 1, 2, 1, 0, 2, 1, every move allowed
  When  a test claims foldStart returns 3 for milestone 2
  Then  LemmaScript refuses that claim
```

</details>

<details>
<summary>Scenario: a move back's row keeps a key of its own when a reload replaces its entry</summary>

```gherkin
@unit @passed
Scenario: a move back's row keeps a key of its own when a reload replaces its entry
  Given a history whose move back to the contracts is recorded at 12:04
  And   the same history with that move back recorded at 12:06 in its place
  When  progressGroups builds the move-back rows of each
  Then  the two rows have different keys
  And   the same history built twice gives the same key
  And   a move replaced by another at the same place and time gets another key
  And   an entry added earlier leaves a move's key as it was
```

</details>

<details>
<summary>Scenario: a move back's key names its steps, so no other move or recorded time takes it</summary>

```gherkin
@unit @passed
Scenario: a move back's key names its steps, so no other move or recorded time takes it
  Given a move back from the reviewers to plan.spec at 12:04
  And   the same history with a move back to plan.check at 12:04 in its place
  When  progressGroups builds the move-back rows of each
  Then  the two moves have different keys
  And   adding the other move earlier at the same time leaves the first move's key
  And   a move recorded at the time "older:fold:stamp" still has a key that starts with jump:
```

</details>

</details>

## 6. [`repairCount`](https://github.com/githubnext/pdd-kit/blob/8c58974a1f6ee5e755383d09bcb7b2e5f66190c9/packages/core/src/progress/graph-rules.ts#L171-L197)

- **Description:** Counts the repairs that the current round of proving made, for the "N repairs" note.

### Formal Spec

<details>
<summary>Formal spec</summary>

[`graph-rules.ts:171-177`](https://github.com/githubnext/pdd-kit/blob/8c58974a1f6ee5e755383d09bcb7b2e5f66190c9/packages/core/src/progress/graph-rules.ts#L171-L177)

```typescript
export function repairCount(ms: number[], repairs: boolean[]): number {
  //@ requires repairs.length === ms.length
  //@ type i nat
  //@ type start nat
  //@ type k nat
  // The repair count covers only the repairs since the plan last went back into planning
  //@ ensures \result === repairsBetween(repairs, roundStart(ms, ms.length), ms.length)
```

</details>

### Invariants

<details>
<summary>The repair count covers only the repairs since the plan last went back into planning</summary>

```mermaid
flowchart LR
    subgraph Earlier["earlier rounds: not counted"]
        r2["entry 2: repair"]
        p3["entry 3: contracts"]
        r6["entry 6: repair"]
        p7["entry 7: you approve"]
    end
    subgraph Current["current round: counted"]
        r10["entry 10: repair"]
    end
    r2 --> p3 --> r6 --> p7 --> r10
```

**Caption:** The last entry in planning is entry 7, so only the repair at entry 10 counts, and repairCount returns 1.

**Formal spec**

[`graph-rules.ts:171-177`](https://github.com/githubnext/pdd-kit/blob/8c58974a1f6ee5e755383d09bcb7b2e5f66190c9/packages/core/src/progress/graph-rules.ts#L171-L177)

```typescript
export function repairCount(ms: number[], repairs: boolean[]): number {
  //@ requires repairs.length === ms.length
  //@ type i nat
  //@ type start nat
  //@ type k nat
  // The repair count covers only the repairs since the plan last went back into planning
  //@ ensures \result === repairsBetween(repairs, roundStart(ms, ms.length), ms.length)
```

[`graph-rules.ts:142-155`](https://github.com/githubnext/pdd-kit/blob/8c58974a1f6ee5e755383d09bcb7b2e5f66190c9/packages/core/src/progress/graph-rules.ts#L142-L155)

```typescript
//@ pure
export function roundStart(ms: number[], n: number): number {
  //@ type n nat
  //@ type \result nat
  //@ decreases n
  // Note: the round starts right after the last entry in planning among the first n entries, or at 0 when none is.
  //@ ensures \result <= n && \result <= ms.length
  //@ ensures \result >= 1 ==> ms[\result - 1] < 5
  //@ ensures forall(k: nat, (n <= ms.length && \result <= k && k < n && k < ms.length) ==> ms[k] >= 5)
  //@ ensures (n <= 0 || n > ms.length) ==> \result === 0
  if (n <= 0 || n > ms.length) return 0;
  if (ms[n - 1]! < 5) return n;
  return roundStart(ms, n - 1);
}
```

[`graph-rules.ts:158-165`](https://github.com/githubnext/pdd-kit/blob/8c58974a1f6ee5e755383d09bcb7b2e5f66190c9/packages/core/src/progress/graph-rules.ts#L158-L165)

```typescript
//@ pure
export function repairsBetween(repairs: boolean[], from: number, n: number): number {
  //@ type from nat
  //@ type n nat
  //@ decreases n
  if (n <= 0 || n > repairs.length || n <= from) return 0;
  return repairsBetween(repairs, from, n - 1) + (repairs[n - 1]! ? 1 : 0);
}
```

**Tests**

<details>
<summary>Scenario: repairs made before the last entry in planning don't count</summary>

```gherkin
@test @proved @spotRepairsAfterLastPlanningEntry
Scenario: repairs made before the last entry in planning don't count
  Given the history 5, 6, 6, 1, 5, 6, 6, 4, 5, 6, 6
  And   repairs at entries 2, 6 and 10
  When  repairCount counts the current round's repairs
  Then  it returns 1
```

</details>

<details>
<summary>Scenario: with no entry in planning, every repair counts, the first entry's too</summary>

```gherkin
@test @proved @spotRepairsWithoutPlanning
Scenario: with no entry in planning, every repair counts, the first entry's too
  Given the history 6, 6, 6, 7
  And   repairs at entries 0 and 2
  When  repairCount counts the current round's repairs
  Then  it returns 2
```

</details>

<details>
<summary>Scenario: writing the code and its proof isn't planning, so a repair before it still counts</summary>

```gherkin
@test @proved @spotCodeEntryIsNotPlanning
Scenario: writing the code and its proof isn't planning, so a repair before it still counts
  Given the history 6, 5, 6
  And   repairs at entries 0 and 2
  When  repairCount counts the current round's repairs
  Then  it returns 2
```

</details>

<details>
<summary>Scenario: the count can't start after the first entry in planning</summary>

```gherkin
@test @refuted @refuteRepairsAfterLastPlanningEntry
Scenario: the count can't start after the first entry in planning
  Given the history 5, 6, 6, 1, 5, 6, 6, 4, 5, 6, 6, with repairs at entries 2, 6 and 10
  When  a test claims repairCount returns 2
  Then  LemmaScript refuses that claim
```

</details>

</details>

## 7. [`lastTry`](https://github.com/githubnext/pdd-kit/blob/8c58974a1f6ee5e755383d09bcb7b2e5f66190c9/packages/core/src/progress/graph-rules.ts#L213-L228)

- **Description:** Gives how many tries a finished review or security loop took, for its "N tries" note.

### Formal Spec

<details>
<summary>Formal spec</summary>

[`graph-rules.ts:213-217`](https://github.com/githubnext/pdd-kit/blob/8c58974a1f6ee5e755383d09bcb7b2e5f66190c9/packages/core/src/progress/graph-rules.ts#L213-L217)

```typescript
export function lastTry(flags: boolean[], tries: number[]): number {
  //@ requires tries.length === flags.length
  //@ type k nat
  // A finished loop took as many tries as its last recorded step's try
  //@ ensures \result === lastTryIn(flags, tries, flags.length)
```

</details>

### Invariants

<details>
<summary>A finished loop took as many tries as its last recorded step's try</summary>

```mermaid
flowchart LR
    subgraph First["first round"]
        t1["try 1"] --> t2["try 2"] --> t3["try 3"]
    end
    subgraph Last["round that started over"]
        u1["try 1"] --> u2["try 2"]
    end
    First --> Last --> result["2 tries"]
```

**Caption:** A loop recorded tries 1, 2 and 3, then started over at 1 and finished at 2. lastTry returns 2, the last round's count, not the longest round's 3.

**Formal spec**

[`graph-rules.ts:213-217`](https://github.com/githubnext/pdd-kit/blob/8c58974a1f6ee5e755383d09bcb7b2e5f66190c9/packages/core/src/progress/graph-rules.ts#L213-L217)

```typescript
export function lastTry(flags: boolean[], tries: number[]): number {
  //@ requires tries.length === flags.length
  //@ type k nat
  // A finished loop took as many tries as its last recorded step's try
  //@ ensures \result === lastTryIn(flags, tries, flags.length)
```

[`graph-rules.ts:200-207`](https://github.com/githubnext/pdd-kit/blob/8c58974a1f6ee5e755383d09bcb7b2e5f66190c9/packages/core/src/progress/graph-rules.ts#L200-L207)

```typescript
//@ pure
export function lastTryIn(flags: boolean[], tries: number[], n: number): number {
  //@ type n nat
  //@ decreases n
  if (n <= 0 || n > flags.length || n > tries.length) return 0;
  if (flags[n - 1]!) return tries[n - 1]!;
  return lastTryIn(flags, tries, n - 1);
}
```

**Tests**

<details>
<summary>Scenario: a loop that started over at try 1 took as many tries as its last round</summary>

```gherkin
@test @proved @spotTriesAfterRestart
Scenario: a loop that started over at try 1 took as many tries as its last round
  Given the loop's steps are entries 1, 2, 3, 5 and 6 of seven
  And   their tries are 1, 2, 3, then 1, 2
  When  lastTry reads the loop
  Then  it returns 2
```

</details>

<details>
<summary>Scenario: a loop with no recorded step took no tries</summary>

```gherkin
@test @proved @spotNoTries
Scenario: a loop with no recorded step took no tries
  Given two entries, neither of them a step of the loop
  When  lastTry reads the loop
  Then  it returns 0
```

</details>

<details>
<summary>Scenario: a loop that started over can't report its longest round</summary>

```gherkin
@test @refuted @refuteTriesAfterRestart
Scenario: a loop that started over can't report its longest round
  Given the loop's tries are 1, 2, 3, then 1, 2
  When  a test claims lastTry returns 3
  Then  LemmaScript refuses that claim
```

</details>

<details>
<summary>Scenario: the checklist shows a finished review's last round, even one try after a restart</summary>

```gherkin
@unit @passed
Scenario: the checklist shows a finished review's last round, even one try after a restart
  Given a plan on plan.write whose reviews were tries 1, 2 and 3, then try 1 after a move back to the contracts
  When  progressGroups builds the reviewers' item
  Then  its tries note reads "1 try"
  And   a review of tries 1 and 2 reads "2 tries"
  And   a single review at try 1 has no tries note
```

</details>

<details>
<summary>Scenario: the checklist shows a finished review recorded once at a later try</summary>

```gherkin
@unit @passed
Scenario: the checklist shows a finished review recorded once at a later try
  Given a plan on plan.write whose only review is at try 4
  When  progressGroups builds the reviewers' item
  Then  its tries note reads "4 tries"
```

</details>

</details>

## 8. `/pdd-status`, `/pdd-graph`, `show`, `watch` → [`progressGroupsOf`](https://github.com/githubnext/pdd-kit/blob/11be7da57c1316e890deb8184ed942e78885917a/packages/core/src/progress/graph-rules.ts#L942-L969)

- **Description:** Builds the groups and items that the checklist and every drawing show: the setup, then the inline check or the focused plan's Plan, Prove and Ship, each milestone with its fold and moves back.

### Formal Spec

<details>
<summary>Formal spec</summary>

[`graph-rules.ts:942-969`](https://github.com/githubnext/pdd-kit/blob/11be7da57c1316e890deb8184ed942e78885917a/packages/core/src/progress/graph-rules.ts#L942-L969)

```typescript
export function progressGroupsOf(titles: string[], setupSteps: string[], backends: string[], quickShown: boolean, quickLabel: string, focus: number,
  slug: string, step: string, at: number, finished: boolean, reviewTries: number, attackTries: number,
  ms: number[], legal: boolean[], reviews: boolean[], attacks: boolean[], repairs: boolean[], tries: number[], steps: string[], ats: string[], origin: number[],
  expanded: string[]): ItemGroups {
  //@ requires setupSteps.length === titles.length && backends.length === titles.length
  //@ requires legal.length === ms.length && reviews.length === ms.length && attacks.length === ms.length && repairs.length === ms.length && tries.length === ms.length
  //@ requires steps.length === ms.length && ats.length === ms.length && origin.length === ms.length
  //@ type s nat
  //@ type p nat
  // The groups are Set up when there is setup, then the inline check, or Plan, Prove and Ship when a plan is focused, and nothing more
  //@ ensures \result.groups.length === (titles.length > 0 ? 1 : 0) + (quickShown ? 1 : (focus >= 0 ? 3 : 0))
  //@ ensures titles.length > 0 ==> isGroup(groupAt(\result.groups, 0), "Set up", false, \result.items.slice(0, titles.length), 0)
  //@ ensures quickShown ==> isGroup(groupAt(\result.groups, titles.length > 0 ? 1 : 0), "Quick check", false, \result.items.slice(titles.length, titles.length + 1), titles.length)
  //@ ensures !quickShown && focus >= 0 ==> isGroup(groupAt(\result.groups, titles.length > 0 ? 1 : 0), "Plan", true, \result.items.slice(titles.length, titles.length + itemsBetween(ms, legal, slug, expanded, 0, 5)), titles.length)
  //@ ensures !quickShown && focus >= 0 ==> isGroup(groupAt(\result.groups, titles.length > 0 ? 2 : 1), "Prove", true, \result.items.slice(titles.length + itemsBetween(ms, legal, slug, expanded, 0, 5), titles.length + itemsBetween(ms, legal, slug, expanded, 0, 5) + itemsBetween(ms, legal, slug, expanded, 5, 7)), titles.length + itemsBetween(ms, legal, slug, expanded, 0, 5))
  //@ ensures !quickShown && focus >= 0 ==> isGroup(groupAt(\result.groups, titles.length > 0 ? 3 : 2), "Ship", true, \result.items.slice(titles.length + itemsBetween(ms, legal, slug, expanded, 0, 5) + itemsBetween(ms, legal, slug, expanded, 5, 7), titles.length + itemsBetween(ms, legal, slug, expanded, 0, 5) + itemsBetween(ms, legal, slug, expanded, 5, 7) + itemsBetween(ms, legal, slug, expanded, 7, 8)), titles.length + itemsBetween(ms, legal, slug, expanded, 0, 5) + itemsBetween(ms, legal, slug, expanded, 5, 7))
  // Note: the items are the setup's, then the inline check's or the plan's, and nothing more.
  //@ ensures \result.items.length === titles.length + (quickShown ? 1 : (focus >= 0 ? itemsBetween(ms, legal, slug, expanded, 0, 8) : 0))
  //@ ensures forall(s: nat, s < titles.length ==> isSetupItem(itemAt(\result.items, s), titles[s], setupSteps[s], backends[s], s))
  //@ ensures quickShown ==> isQuickItem(itemAt(\result.items, titles.length), quickLabel)
  // Every milestone before the plan's is done, every one after it is to do, and the plan's own is done, stopped or now
  //@ ensures forall(i: nat, (!quickShown && focus >= 0 && i < 8) ==> isMilestoneItem(itemAt(\result.items, titles.length + itemsBetween(ms, legal, slug, expanded, 0, i)), slug, i, step, at, finished, reviewTries, attackTries, ms, legal, steps, reviews, attacks, repairs, tries))
  // Note: each milestone's recorded steps, each entry at it in order.
  //@ ensures forall(i: nat, forall(k: nat, (!quickShown && focus >= 0 && i < 8 && k < ms.length && ms[k] === i) ==> holdsEntry(itemAt(\result.items, titles.length + itemsBetween(ms, legal, slug, expanded, 0, i)), atMilestone(ms, i, k), origin, k)))
  // A milestone shows its three most recent moves back and folds every older one
  //@ ensures forall(i: nat, (!quickShown && focus >= 0 && i < 8 && foldedMoves(ms, legal, i) > 0) ==> isFoldItem(itemAt(\result.items, titles.length + itemsBetween(ms, legal, slug, expanded, 0, i) + 1), slug, i, expanded.includes(foldKey(slug, i)), foldedMoves(ms, legal, i)))
  //@ ensures forall(i: nat, forall(k: nat, (!quickShown && focus >= 0 && i < 8 && k >= 1 && k < ms.length && isJump(ms, legal, k) && ms[k - 1] === i && jumpsOutOf(ms, legal, i, k) < foldedMoves(ms, legal, i)) ==> holdsEntry(itemAt(\result.items, titles.length + itemsBetween(ms, legal, slug, expanded, 0, i) + 1), jumpsOutOf(ms, legal, i, k), origin, k)))
  //@ ensures forall(i: nat, forall(k: nat, (!quickShown && focus >= 0 && i < 8 && k >= 1 && k < ms.length && isJump(ms, legal, k) && ms[k - 1] === i && (expanded.includes(foldKey(slug, i)) || jumpsOutOf(ms, legal, i, k) >= foldedMoves(ms, legal, i))) ==> isMoveItem(itemAt(\result.items, titles.length + itemsBetween(ms, legal, slug, expanded, 0, i) + 1 + (foldedMoves(ms, legal, i) > 0 ? 1 : 0) + jumpsOutOf(ms, legal, i, k) - (expanded.includes(foldKey(slug, i)) ? 0 : foldedMoves(ms, legal, i))), slug, i, k, ms, legal, steps, ats, origin)))
```

</details>

### Invariants

<details>
<summary>The groups are Set up when there is setup, then the inline check, or Plan, Prove and Ship when a plan is focused, and nothing more</summary>

```mermaid
flowchart LR
  rec["the record"] --> setup{"any setup?"}
  setup -- yes --> su["Set up"]
  setup -- no --> q
  su --> q{"inline check active?"}
  q -- yes --> qc["Quick check, and no plan"]
  q -- no --> f{"a plan focused?"}
  f -- yes --> pps["Plan, Prove, Ship"]
  f -- no --> none["nothing more"]
```

**Caption:** The groups in the order the checklist lists them. The inline check replaces the plan's three stages while it is active. A group counts its steps and leaves out its moves back and folds.

**Formal spec**

[`graph-rules.ts:942-969`](https://github.com/githubnext/pdd-kit/blob/11be7da57c1316e890deb8184ed942e78885917a/packages/core/src/progress/graph-rules.ts#L942-L969)

```typescript
export function progressGroupsOf(titles: string[], setupSteps: string[], backends: string[], quickShown: boolean, quickLabel: string, focus: number,
  slug: string, step: string, at: number, finished: boolean, reviewTries: number, attackTries: number,
  ms: number[], legal: boolean[], reviews: boolean[], attacks: boolean[], repairs: boolean[], tries: number[], steps: string[], ats: string[], origin: number[],
  expanded: string[]): ItemGroups {
  //@ requires setupSteps.length === titles.length && backends.length === titles.length
  //@ requires legal.length === ms.length && reviews.length === ms.length && attacks.length === ms.length && repairs.length === ms.length && tries.length === ms.length
  //@ requires steps.length === ms.length && ats.length === ms.length && origin.length === ms.length
  //@ type s nat
  //@ type p nat
  // The groups are Set up when there is setup, then the inline check, or Plan, Prove and Ship when a plan is focused, and nothing more
  //@ ensures \result.groups.length === (titles.length > 0 ? 1 : 0) + (quickShown ? 1 : (focus >= 0 ? 3 : 0))
  //@ ensures titles.length > 0 ==> isGroup(groupAt(\result.groups, 0), "Set up", false, \result.items.slice(0, titles.length), 0)
  //@ ensures quickShown ==> isGroup(groupAt(\result.groups, titles.length > 0 ? 1 : 0), "Quick check", false, \result.items.slice(titles.length, titles.length + 1), titles.length)
  //@ ensures !quickShown && focus >= 0 ==> isGroup(groupAt(\result.groups, titles.length > 0 ? 1 : 0), "Plan", true, \result.items.slice(titles.length, titles.length + itemsBetween(ms, legal, slug, expanded, 0, 5)), titles.length)
  //@ ensures !quickShown && focus >= 0 ==> isGroup(groupAt(\result.groups, titles.length > 0 ? 2 : 1), "Prove", true, \result.items.slice(titles.length + itemsBetween(ms, legal, slug, expanded, 0, 5), titles.length + itemsBetween(ms, legal, slug, expanded, 0, 5) + itemsBetween(ms, legal, slug, expanded, 5, 7)), titles.length + itemsBetween(ms, legal, slug, expanded, 0, 5))
  //@ ensures !quickShown && focus >= 0 ==> isGroup(groupAt(\result.groups, titles.length > 0 ? 3 : 2), "Ship", true, \result.items.slice(titles.length + itemsBetween(ms, legal, slug, expanded, 0, 5) + itemsBetween(ms, legal, slug, expanded, 5, 7), titles.length + itemsBetween(ms, legal, slug, expanded, 0, 5) + itemsBetween(ms, legal, slug, expanded, 5, 7) + itemsBetween(ms, legal, slug, expanded, 7, 8)), titles.length + itemsBetween(ms, legal, slug, expanded, 0, 5) + itemsBetween(ms, legal, slug, expanded, 5, 7))
  // Note: the items are the setup's, then the inline check's or the plan's, and nothing more.
  //@ ensures \result.items.length === titles.length + (quickShown ? 1 : (focus >= 0 ? itemsBetween(ms, legal, slug, expanded, 0, 8) : 0))
  //@ ensures forall(s: nat, s < titles.length ==> isSetupItem(itemAt(\result.items, s), titles[s], setupSteps[s], backends[s], s))
  //@ ensures quickShown ==> isQuickItem(itemAt(\result.items, titles.length), quickLabel)
  //@ ensures forall(i: nat, (!quickShown && focus >= 0 && i < 8) ==> isMilestoneItem(itemAt(\result.items, titles.length + itemsBetween(ms, legal, slug, expanded, 0, i)), slug, i, step, at, finished, reviewTries, attackTries, ms, legal, steps, reviews, attacks, repairs, tries))
  // Note: each milestone's recorded steps, each entry at it in order.
  //@ ensures forall(i: nat, forall(k: nat, (!quickShown && focus >= 0 && i < 8 && k < ms.length && ms[k] === i) ==> holdsEntry(itemAt(\result.items, titles.length + itemsBetween(ms, legal, slug, expanded, 0, i)), atMilestone(ms, i, k), origin, k)))
  //@ ensures forall(i: nat, (!quickShown && focus >= 0 && i < 8 && foldedMoves(ms, legal, i) > 0) ==> isFoldItem(itemAt(\result.items, titles.length + itemsBetween(ms, legal, slug, expanded, 0, i) + 1), slug, i, expanded.includes(foldKey(slug, i)), foldedMoves(ms, legal, i)))
  //@ ensures forall(i: nat, forall(k: nat, (!quickShown && focus >= 0 && i < 8 && k >= 1 && k < ms.length && isJump(ms, legal, k) && ms[k - 1] === i && jumpsOutOf(ms, legal, i, k) < foldedMoves(ms, legal, i)) ==> holdsEntry(itemAt(\result.items, titles.length + itemsBetween(ms, legal, slug, expanded, 0, i) + 1), jumpsOutOf(ms, legal, i, k), origin, k)))
  //@ ensures forall(i: nat, forall(k: nat, (!quickShown && focus >= 0 && i < 8 && k >= 1 && k < ms.length && isJump(ms, legal, k) && ms[k - 1] === i && (expanded.includes(foldKey(slug, i)) || jumpsOutOf(ms, legal, i, k) >= foldedMoves(ms, legal, i))) ==> isMoveItem(itemAt(\result.items, titles.length + itemsBetween(ms, legal, slug, expanded, 0, i) + 1 + (foldedMoves(ms, legal, i) > 0 ? 1 : 0) + jumpsOutOf(ms, legal, i, k) - (expanded.includes(foldKey(slug, i)) ? 0 : foldedMoves(ms, legal, i))), slug, i, k, ms, legal, steps, ats, origin)))
```

[`graph-rules.ts:821-826`](https://github.com/githubnext/pdd-kit/blob/11be7da57c1316e890deb8184ed942e78885917a/packages/core/src/progress/graph-rules.ts#L821-L826)

```typescript
export function groupOf(label: string, part: GroupItem[], first: number, counted: boolean): ItemGroup {
  //@ type n nat
  // Note: the group's status and counts, over its steps.
  //@ ensures \result.label === label && \result.counted === counted && \result.first === first && \result.count === part.length
  //@ ensures \result.status === groupStatus(part, 0, part.length)
  //@ ensures \result.done === statusFrom(part, "done", 0, part.length) && \result.total === stepsFrom(part, 0, part.length)
```

[`graph-rules.ts:803-805`](https://github.com/githubnext/pdd-kit/blob/11be7da57c1316e890deb8184ed942e78885917a/packages/core/src/progress/graph-rules.ts#L803-L805)

```typescript
export function setupItem(title: string, step: string, backend: string, place: number): GroupItem {
  // Note: the item isSetupItem describes.
  //@ ensures isSetupItem(\result, title, step, backend, place)
```

**Tests**

<details>
<summary>Scenario: with no focused plan, the only group is the setup</summary>

```gherkin
@test @proved @spotNoPlanNoPlanGroups
Scenario: with no focused plan, the only group is the setup
  Given Verus set up and no focused plan
  When  progressGroupsOf builds the groups
  Then  it returns 1 group
```

</details>

<details>
<summary>Scenario: a record with no focused plan never draws the plan's stages</summary>

```gherkin
@test @refuted @refuteNoPlanNoPlanGroups
Scenario: a record with no focused plan never draws the plan's stages
  Given Verus set up and no focused plan
  When  a test claims progressGroupsOf returns 4 groups
  Then  LemmaScript refuses that claim
```

</details>

<details>
<summary>Scenario: a focused plan adds Plan, Prove and Ship after the setup</summary>

```gherkin
@test @proved @spotPlanAddsItsStages
Scenario: a focused plan adds Plan, Prove and Ship after the setup
  Given Verus set up
  And   the plan refunds focused, with no recorded step
  When  progressGroupsOf builds the groups
  Then  it returns 4 groups
```

</details>

<details>
<summary>Scenario: the plan's stages never replace the setup</summary>

```gherkin
@test @refuted @refutePlanAddsItsStages
Scenario: the plan's stages never replace the setup
  Given Verus set up
  And   the plan refunds focused, with no recorded step
  When  a test claims progressGroupsOf returns 3 groups
  Then  LemmaScript refuses that claim
```

</details>

<details>
<summary>Scenario: the active inline check replaces the plan, even with a plan focused</summary>

```gherkin
@test @proved @spotQuickCheckShown
Scenario: the active inline check replaces the plan, even with a plan focused
  Given Verus set up
  And   the inline check Checking active
  And   the plan refunds focused
  When  progressGroupsOf builds the groups
  Then  it returns 2 groups: Set up and Quick check
```

</details>

<details>
<summary>Scenario: the active inline check never draws the plan too</summary>

```gherkin
@test @refuted @refuteQuickCheckShown
Scenario: the active inline check never draws the plan too
  Given Verus set up
  And   the inline check Checking active
  And   the plan refunds focused
  When  a test claims progressGroupsOf returns 4 groups
  Then  LemmaScript refuses that claim
```

</details>

<details>
<summary>Scenario: a backend still installing says so after its name</summary>

```gherkin
@test @proved @spotSetupInstalling
Scenario: a backend still installing says so after its name
  Given the setup entry for verus at setup.install, titled Verus
  When  setupItem builds its item
  Then  the item's label is "Verus: installing it"
```

</details>

<details>
<summary>Scenario: a setup still installing never reads as set up</summary>

```gherkin
@test @refuted @refuteSetupInstalling
Scenario: a setup still installing never reads as set up
  Given the setup entry for verus at setup.install, titled Verus
  When  a test claims the label is "Verus is set up"
  Then  LemmaScript refuses that claim
```

</details>

<details>
<summary>Scenario: a group with a stopped step is stopped, whatever its other steps</summary>

```gherkin
@test @proved @spotStoppedGroup
Scenario: a group with a stopped step is stopped, whatever its other steps
  Given the Prove items: code+proof done, a move back done, security testing stopped on blocked
  When  groupOf builds the group
  Then  its status is "stopped"
```

</details>

<details>
<summary>Scenario: a done step never hides a stopped one</summary>

```gherkin
@test @refuted @refuteStoppedGroup
Scenario: a done step never hides a stopped one
  Given the Prove items: code+proof done, a move back done, security testing stopped on blocked
  When  a test claims the status is "now"
  Then  LemmaScript refuses that claim
```

</details>

<details>
<summary>Scenario: a group counts its steps and not its moves back</summary>

```gherkin
@test @proved @spotGroupCountsSteps
Scenario: a group counts its steps and not its moves back
  Given the Prove items: code+proof done, a move back done, security testing stopped
  When  groupOf builds the group
  Then  its total is 2
```

</details>

<details>
<summary>Scenario: a move back never counts as a step</summary>

```gherkin
@test @refuted @refuteGroupCountsSteps
Scenario: a move back never counts as a step
  Given the Prove items: code+proof done, a move back done, security testing stopped
  When  a test claims the total is 3
  Then  LemmaScript refuses that claim
```

</details>

<details>
<summary>Scenario: a stage holding a fold counts its steps alone</summary>

```gherkin
@test @proved @spotFoldNotCounted
Scenario: a stage holding a fold counts its steps alone
  Given the Prove items: code+proof to do, a fold of 1, a move back, security testing to do
  When  groupOf builds the group
  Then  its total is 2
```

</details>

<details>
<summary>Scenario: a fold never counts as a step</summary>

```gherkin
@test @refuted @refuteFoldNotCounted
Scenario: a fold never counts as a step
  Given the Prove items: code+proof to do, a fold of 1, a move back, security testing to do
  When  a test claims the total is 3
  Then  LemmaScript refuses that claim
```

</details>

</details>

<details>
<summary>Every milestone before the plan's is done, every one after it is to do, and the plan's own is done, stopped or now</summary>

```mermaid
flowchart LR
  hist["the plan's history"] --> item["milestone item"]
  item --> st["status: done, now, to do or stopped"]
  item --> tr["tries: try N of M while the loop runs, N tries once it is done"]
  item --> rp["repairs of the current round"]
  item --> sp["stop: blocked or failed"]
```

**Caption:** Each milestone's item carries its status and the counts the checklist shows. A loop's tries count only the current round: the reviewers' round restarts when the plan goes from proving or approval back into planning by an allowed move.

**Formal spec**

[`graph-rules.ts:942-969`](https://github.com/githubnext/pdd-kit/blob/11be7da57c1316e890deb8184ed942e78885917a/packages/core/src/progress/graph-rules.ts#L942-L969)

```typescript
export function progressGroupsOf(titles: string[], setupSteps: string[], backends: string[], quickShown: boolean, quickLabel: string, focus: number,
  slug: string, step: string, at: number, finished: boolean, reviewTries: number, attackTries: number,
  ms: number[], legal: boolean[], reviews: boolean[], attacks: boolean[], repairs: boolean[], tries: number[], steps: string[], ats: string[], origin: number[],
  expanded: string[]): ItemGroups {
  //@ requires setupSteps.length === titles.length && backends.length === titles.length
  //@ requires legal.length === ms.length && reviews.length === ms.length && attacks.length === ms.length && repairs.length === ms.length && tries.length === ms.length
  //@ requires steps.length === ms.length && ats.length === ms.length && origin.length === ms.length
  //@ type s nat
  //@ type p nat
  //@ ensures \result.groups.length === (titles.length > 0 ? 1 : 0) + (quickShown ? 1 : (focus >= 0 ? 3 : 0))
  //@ ensures titles.length > 0 ==> isGroup(groupAt(\result.groups, 0), "Set up", false, \result.items.slice(0, titles.length), 0)
  //@ ensures quickShown ==> isGroup(groupAt(\result.groups, titles.length > 0 ? 1 : 0), "Quick check", false, \result.items.slice(titles.length, titles.length + 1), titles.length)
  //@ ensures !quickShown && focus >= 0 ==> isGroup(groupAt(\result.groups, titles.length > 0 ? 1 : 0), "Plan", true, \result.items.slice(titles.length, titles.length + itemsBetween(ms, legal, slug, expanded, 0, 5)), titles.length)
  //@ ensures !quickShown && focus >= 0 ==> isGroup(groupAt(\result.groups, titles.length > 0 ? 2 : 1), "Prove", true, \result.items.slice(titles.length + itemsBetween(ms, legal, slug, expanded, 0, 5), titles.length + itemsBetween(ms, legal, slug, expanded, 0, 5) + itemsBetween(ms, legal, slug, expanded, 5, 7)), titles.length + itemsBetween(ms, legal, slug, expanded, 0, 5))
  //@ ensures !quickShown && focus >= 0 ==> isGroup(groupAt(\result.groups, titles.length > 0 ? 3 : 2), "Ship", true, \result.items.slice(titles.length + itemsBetween(ms, legal, slug, expanded, 0, 5) + itemsBetween(ms, legal, slug, expanded, 5, 7), titles.length + itemsBetween(ms, legal, slug, expanded, 0, 5) + itemsBetween(ms, legal, slug, expanded, 5, 7) + itemsBetween(ms, legal, slug, expanded, 7, 8)), titles.length + itemsBetween(ms, legal, slug, expanded, 0, 5) + itemsBetween(ms, legal, slug, expanded, 5, 7))
  // Note: the items are the setup's, then the inline check's or the plan's, and nothing more.
  //@ ensures \result.items.length === titles.length + (quickShown ? 1 : (focus >= 0 ? itemsBetween(ms, legal, slug, expanded, 0, 8) : 0))
  //@ ensures forall(s: nat, s < titles.length ==> isSetupItem(itemAt(\result.items, s), titles[s], setupSteps[s], backends[s], s))
  //@ ensures quickShown ==> isQuickItem(itemAt(\result.items, titles.length), quickLabel)
  // Every milestone before the plan's is done, every one after it is to do, and the plan's own is done, stopped or now
  //@ ensures forall(i: nat, (!quickShown && focus >= 0 && i < 8) ==> isMilestoneItem(itemAt(\result.items, titles.length + itemsBetween(ms, legal, slug, expanded, 0, i)), slug, i, step, at, finished, reviewTries, attackTries, ms, legal, steps, reviews, attacks, repairs, tries))
  // Note: each milestone's recorded steps, each entry at it in order.
  //@ ensures forall(i: nat, forall(k: nat, (!quickShown && focus >= 0 && i < 8 && k < ms.length && ms[k] === i) ==> holdsEntry(itemAt(\result.items, titles.length + itemsBetween(ms, legal, slug, expanded, 0, i)), atMilestone(ms, i, k), origin, k)))
  //@ ensures forall(i: nat, (!quickShown && focus >= 0 && i < 8 && foldedMoves(ms, legal, i) > 0) ==> isFoldItem(itemAt(\result.items, titles.length + itemsBetween(ms, legal, slug, expanded, 0, i) + 1), slug, i, expanded.includes(foldKey(slug, i)), foldedMoves(ms, legal, i)))
  //@ ensures forall(i: nat, forall(k: nat, (!quickShown && focus >= 0 && i < 8 && k >= 1 && k < ms.length && isJump(ms, legal, k) && ms[k - 1] === i && jumpsOutOf(ms, legal, i, k) < foldedMoves(ms, legal, i)) ==> holdsEntry(itemAt(\result.items, titles.length + itemsBetween(ms, legal, slug, expanded, 0, i) + 1), jumpsOutOf(ms, legal, i, k), origin, k)))
  //@ ensures forall(i: nat, forall(k: nat, (!quickShown && focus >= 0 && i < 8 && k >= 1 && k < ms.length && isJump(ms, legal, k) && ms[k - 1] === i && (expanded.includes(foldKey(slug, i)) || jumpsOutOf(ms, legal, i, k) >= foldedMoves(ms, legal, i))) ==> isMoveItem(itemAt(\result.items, titles.length + itemsBetween(ms, legal, slug, expanded, 0, i) + 1 + (foldedMoves(ms, legal, i) > 0 ? 1 : 0) + jumpsOutOf(ms, legal, i, k) - (expanded.includes(foldKey(slug, i)) ? 0 : foldedMoves(ms, legal, i))), slug, i, k, ms, legal, steps, ats, origin)))
```

[`graph-rules.ts:618-625`](https://github.com/githubnext/pdd-kit/blob/11be7da57c1316e890deb8184ed942e78885917a/packages/core/src/progress/graph-rules.ts#L618-L625)

```typescript
export function milestoneItem(slug: string, index: number, step: string, at: number, finished: boolean, reviewTries: number, attackTries: number,
  ms: number[], legal: boolean[], steps: string[], reviews: boolean[], attacks: boolean[], repairs: boolean[], tries: number[], origin: number[]): GroupItem {
  //@ requires legal.length === ms.length && reviews.length === ms.length && attacks.length === ms.length && repairs.length === ms.length && tries.length === ms.length && origin.length === ms.length && steps.length === ms.length
  // Every milestone before the plan's is done, every one after it is to do, and the plan's own is done, stopped or now
  //@ ensures isMilestoneItem(\result, slug, index, step, at, finished, reviewTries, attackTries, ms, legal, steps, reviews, attacks, repairs, tries)
  // Note: the milestone's recorded steps, each entry at it in order.
  //@ ensures forall(k: nat, k < ms.length && ms[k] === index ==> holdsEntry(\result, atMilestone(ms, index, k), origin, k))
  //@ type from nat
```

**Tests**

<details>
<summary>Scenario: the reviewers on their second try say which try of five it is</summary>

```gherkin
@test @proved @spotReviewersOnTheirTry
Scenario: the reviewers on their second try say which try of five it is
  Given the history plan.intent, plan.spec, plan.review, with the plan on the reviewers at try 2
  When  milestoneItem builds the reviewers' item
  Then  its tries read "try 2 of 5"
```

</details>

<details>
<summary>Scenario: the reviewers' try never counts security testing's</summary>

```gherkin
@test @refuted @refuteReviewersOnTheirTry
Scenario: the reviewers' try never counts security testing's
  Given the history plan.intent, plan.spec, plan.review, with the plan on the reviewers at try 2
  When  a test claims the tries read "try 0 of 10"
  Then  LemmaScript refuses that claim
```

</details>

<details>
<summary>Scenario: once the plan is written, the reviewers' loop shows the tries it took</summary>

```gherkin
@test @proved @spotFinishedLoopTries
Scenario: once the plan is written, the reviewers' loop shows the tries it took
  Given the history plan.spec, plan.review, plan.review, plan.write, with the reviewers at tries 1 and 2
  When  milestoneItem builds the reviewers' item
  Then  its tries read "2 tries"
```

</details>

<details>
<summary>Scenario: a finished loop never shows its first try alone</summary>

```gherkin
@test @refuted @refuteFinishedLoopTries
Scenario: a finished loop never shows its first try alone
  Given the history plan.spec, plan.review, plan.review, plan.write, with the reviewers at tries 1 and 2
  When  a test claims the tries read "1 try"
  Then  LemmaScript refuses that claim
```

</details>

<details>
<summary>Scenario: a loop sent back into planning and proved without a new attack shows no old tries</summary>

```gherkin
@test @proved @spotNoStaleAttacks
Scenario: a loop sent back into planning and proved without a new attack shows no old tries
  Given security testing at tries 1 and 2, then planning again from the contracts to approval, then code+proof and proved
  When  milestoneItem builds security testing's item
  Then  its tries read ""
```

</details>

<details>
<summary>Scenario: the old round's attacks are never counted</summary>

```gherkin
@test @refuted @refuteNoStaleAttacks
Scenario: the old round's attacks are never counted
  Given security testing at tries 1 and 2, then planning again, then proved
  When  a test claims the tries read "2 tries"
  Then  LemmaScript refuses that claim
```

</details>

<details>
<summary>Scenario: after security testing sends the plan back, the reviewers count their new round only</summary>

```gherkin
@test @proved @spotReviewersNewRound
Scenario: after security testing sends the plan back, the reviewers count their new round only
  Given two rounds of planning and proving, the second with one clean review
  When  milestoneItem builds the reviewers' item
  Then  its tries read ""
```

</details>

<details>
<summary>Scenario: the reviewers never count every round</summary>

```gherkin
@test @refuted @refuteReviewersNewRound
Scenario: the reviewers never count every round
  Given two rounds of planning and proving, the second with one clean review
  When  a test claims the tries read "1 try"
  Then  LemmaScript refuses that claim
```

</details>

<details>
<summary>Scenario: only the reviewers' milestone says which review try the plan is on</summary>

```gherkin
@test @proved @spotReviewTryOnItsMilestone
Scenario: only the reviewers' milestone says which review try the plan is on
  Given the history plan.intent and the step plan.review at review try 3
  When  milestoneItem builds intent's item
  Then  its tries read ""
```

</details>

<details>
<summary>Scenario: another milestone never shows the review try</summary>

```gherkin
@test @refuted @refuteReviewTryOnItsMilestone
Scenario: another milestone never shows the review try
  Given the history plan.intent and the step plan.review at review try 3
  When  a test claims the tries read "try 3 of 5"
  Then  LemmaScript refuses that claim
```

</details>

<details>
<summary>Scenario: security testing under way shows the repairs of its current round</summary>

```gherkin
@test @proved @spotRoundRepairs
Scenario: security testing under way shows the repairs of its current round
  Given approval, code+proof, an attack, a repair, an attack at try 2
  When  milestoneItem builds security testing's item
  Then  its repairs are 1
```

</details>

<details>
<summary>Scenario: repairs are never dropped while testing runs</summary>

```gherkin
@test @refuted @refuteRoundRepairs
Scenario: repairs are never dropped while testing runs
  Given approval, code+proof, an attack, a repair, an attack at try 2
  When  a test claims the repairs are 0
  Then  LemmaScript refuses that claim
```

</details>

<details>
<summary>Scenario: blocked security testing is stopped on the blocked step</summary>

```gherkin
@test @proved @spotStoppedOnBlocked
Scenario: blocked security testing is stopped on the blocked step
  Given code+proof, then blocked on security testing
  When  milestoneItem builds security testing's item
  Then  its stop is "blocked"
```

</details>

<details>
<summary>Scenario: the blocked stop is never left out</summary>

```gherkin
@test @refuted @refuteStoppedOnBlocked
Scenario: the blocked stop is never left out
  Given code+proof, then blocked on security testing
  When  a test claims the stop is ""
  Then  LemmaScript refuses that claim
```

</details>

<details>
<summary>Scenario: back into planning right after approval, the reviewers start a new round</summary>

```gherkin
@test @proved @spotApprovedBackToContracts
Scenario: back into planning right after approval, the reviewers start a new round
  Given a review round of two tries, approval, then the contracts, one clean review and plan.write
  When  milestoneItem builds the reviewers' item
  Then  its tries read ""
```

</details>

<details>
<summary>Scenario: reviews are never counted across approval</summary>

```gherkin
@test @refuted @refuteApprovedBackToContracts
Scenario: reviews are never counted across approval
  Given a review round of two tries, approval, then the contracts, one clean review and plan.write
  When  a test claims the tries read "1 try"
  Then  LemmaScript refuses that claim
```

</details>

<details>
<summary>Scenario: back into planning after approval with no review yet, the old round shows nothing</summary>

```gherkin
@test @proved @spotApprovedBackNoReview
Scenario: back into planning after approval with no review yet, the old round shows nothing
  Given a review round of two tries, approval, then the contracts and plan.write with no review
  When  milestoneItem builds the reviewers' item
  Then  its tries read ""
```

</details>

<details>
<summary>Scenario: the old review round is never shown after approval</summary>

```gherkin
@test @refuted @refuteApprovedBackNoReview
Scenario: the old review round is never shown after approval
  Given a review round of two tries, approval, then the contracts and plan.write with no review
  When  a test claims the tries read "2 tries"
  Then  LemmaScript refuses that claim
```

</details>

<details>
<summary>Scenario: from approval on into proving, the reviewers' round goes on</summary>

```gherkin
@test @proved @spotApprovedOnIntoProving
Scenario: from approval on into proving, the reviewers' round goes on
  Given the reviewers at tries 1 and 2, plan.write, plan.ready, approval, code+proof and an attack
  When  milestoneItem builds the reviewers' item
  Then  its tries read "2 tries"
```

</details>

<details>
<summary>Scenario: going on from approval into proving never restarts the reviews</summary>

```gherkin
@test @refuted @refuteApprovedOnIntoProving
Scenario: going on from approval into proving never restarts the reviews
  Given the reviewers at tries 1 and 2, approval, code+proof and an attack
  When  a test claims the tries read ""
  Then  LemmaScript refuses that claim
```

</details>

<details>
<summary>Scenario: a refused move back to approval starts no round for the reviewers</summary>

```gherkin
@test @proved @spotRefusedReentryKeepsReviews
Scenario: a refused move back to approval starts no round for the reviewers
  Given the history of the reviewers at tries 1 and 2, approval, security testing at tries 1 and 2 with one repair between them, a refused move from security testing back to approval, then code+proof and proved
  When  milestoneItem builds the reviewers' item
  Then  its tries read "2 tries"
```

</details>

<details>
<summary>Scenario: a refused move never restarts the reviews</summary>

```gherkin
@test @refuted @refuteRefusedReentryKeepsReviews
Scenario: a refused move never restarts the reviews
  Given the history of the reviewers at tries 1 and 2, approval, security testing at tries 1 and 2 with one repair between them, a refused move from security testing back to approval, then code+proof and proved
  When  a test claims the reviewers' tries read ""
  Then  LemmaScript refuses that claim
```

</details>

<details>
<summary>Scenario: the same refused move leaves security testing its two tries</summary>

```gherkin
@test @proved @spotRefusedReentryKeepsAttacks
Scenario: the same refused move leaves security testing its two tries
  Given the history of the reviewers at tries 1 and 2, approval, security testing at tries 1 and 2 with one repair between them, a refused move from security testing back to approval, then code+proof and proved
  When  milestoneItem builds security testing's item
  Then  its tries read "2 tries"
```

</details>

<details>
<summary>Scenario: a refused move never restarts security testing</summary>

```gherkin
@test @refuted @refuteRefusedReentryKeepsAttacks
Scenario: a refused move never restarts security testing
  Given the history of the reviewers at tries 1 and 2, approval, security testing at tries 1 and 2 with one repair between them, a refused move from security testing back to approval, then code+proof and proved
  When  a test claims security testing's tries read ""
  Then  LemmaScript refuses that claim
```

</details>

<details>
<summary>Scenario: the same refused move leaves security testing its repair</summary>

```gherkin
@test @proved @spotRefusedReentryKeepsRepairs
Scenario: the same refused move leaves security testing its repair
  Given the history of the reviewers at tries 1 and 2, approval, security testing at tries 1 and 2 with one repair between them, a refused move from security testing back to approval, then code+proof and proved
  When  milestoneItem builds security testing's item
  Then  its repairs are 1
```

</details>

<details>
<summary>Scenario: a refused move never drops the repairs</summary>

```gherkin
@test @refuted @refuteRefusedReentryKeepsRepairs
Scenario: a refused move never drops the repairs
  Given the history of the reviewers at tries 1 and 2, approval, security testing at tries 1 and 2 with one repair between them, a refused move from security testing back to approval, then code+proof and proved
  When  a test claims the repairs are 0
  Then  LemmaScript refuses that claim
```

</details>

</details>

<details>
<summary>A milestone shows its three most recent moves back and folds every older one</summary>

```mermaid
flowchart TB
  ms["reviewers: 5 moves back"] --> shut{"fold open?"}
  shut -- no --> a["+2 earlier, then the 3 most recent moves"]
  shut -- yes --> b["fold the 2 earlier, then all 5 moves"]
```

**Caption:** A milestone with more than three moves back out of it shows one fold item first. Shut, the fold holds the older moves; open, every move shows. Each move's key names its plan, milestone, steps, time and count, and each fold's key its plan and milestone.

**Formal spec**

[`graph-rules.ts:942-969`](https://github.com/githubnext/pdd-kit/blob/11be7da57c1316e890deb8184ed942e78885917a/packages/core/src/progress/graph-rules.ts#L942-L969)

```typescript
export function progressGroupsOf(titles: string[], setupSteps: string[], backends: string[], quickShown: boolean, quickLabel: string, focus: number,
  slug: string, step: string, at: number, finished: boolean, reviewTries: number, attackTries: number,
  ms: number[], legal: boolean[], reviews: boolean[], attacks: boolean[], repairs: boolean[], tries: number[], steps: string[], ats: string[], origin: number[],
  expanded: string[]): ItemGroups {
  //@ requires setupSteps.length === titles.length && backends.length === titles.length
  //@ requires legal.length === ms.length && reviews.length === ms.length && attacks.length === ms.length && repairs.length === ms.length && tries.length === ms.length
  //@ requires steps.length === ms.length && ats.length === ms.length && origin.length === ms.length
  //@ type s nat
  //@ type p nat
  //@ ensures \result.groups.length === (titles.length > 0 ? 1 : 0) + (quickShown ? 1 : (focus >= 0 ? 3 : 0))
  //@ ensures titles.length > 0 ==> isGroup(groupAt(\result.groups, 0), "Set up", false, \result.items.slice(0, titles.length), 0)
  //@ ensures quickShown ==> isGroup(groupAt(\result.groups, titles.length > 0 ? 1 : 0), "Quick check", false, \result.items.slice(titles.length, titles.length + 1), titles.length)
  //@ ensures !quickShown && focus >= 0 ==> isGroup(groupAt(\result.groups, titles.length > 0 ? 1 : 0), "Plan", true, \result.items.slice(titles.length, titles.length + itemsBetween(ms, legal, slug, expanded, 0, 5)), titles.length)
  //@ ensures !quickShown && focus >= 0 ==> isGroup(groupAt(\result.groups, titles.length > 0 ? 2 : 1), "Prove", true, \result.items.slice(titles.length + itemsBetween(ms, legal, slug, expanded, 0, 5), titles.length + itemsBetween(ms, legal, slug, expanded, 0, 5) + itemsBetween(ms, legal, slug, expanded, 5, 7)), titles.length + itemsBetween(ms, legal, slug, expanded, 0, 5))
  //@ ensures !quickShown && focus >= 0 ==> isGroup(groupAt(\result.groups, titles.length > 0 ? 3 : 2), "Ship", true, \result.items.slice(titles.length + itemsBetween(ms, legal, slug, expanded, 0, 5) + itemsBetween(ms, legal, slug, expanded, 5, 7), titles.length + itemsBetween(ms, legal, slug, expanded, 0, 5) + itemsBetween(ms, legal, slug, expanded, 5, 7) + itemsBetween(ms, legal, slug, expanded, 7, 8)), titles.length + itemsBetween(ms, legal, slug, expanded, 0, 5) + itemsBetween(ms, legal, slug, expanded, 5, 7))
  // Note: the items are the setup's, then the inline check's or the plan's, and nothing more.
  //@ ensures \result.items.length === titles.length + (quickShown ? 1 : (focus >= 0 ? itemsBetween(ms, legal, slug, expanded, 0, 8) : 0))
  //@ ensures forall(s: nat, s < titles.length ==> isSetupItem(itemAt(\result.items, s), titles[s], setupSteps[s], backends[s], s))
  //@ ensures quickShown ==> isQuickItem(itemAt(\result.items, titles.length), quickLabel)
  //@ ensures forall(i: nat, (!quickShown && focus >= 0 && i < 8) ==> isMilestoneItem(itemAt(\result.items, titles.length + itemsBetween(ms, legal, slug, expanded, 0, i)), slug, i, step, at, finished, reviewTries, attackTries, ms, legal, steps, reviews, attacks, repairs, tries))
  // Note: each milestone's recorded steps, each entry at it in order.
  //@ ensures forall(i: nat, forall(k: nat, (!quickShown && focus >= 0 && i < 8 && k < ms.length && ms[k] === i) ==> holdsEntry(itemAt(\result.items, titles.length + itemsBetween(ms, legal, slug, expanded, 0, i)), atMilestone(ms, i, k), origin, k)))
  // A milestone shows its three most recent moves back and folds every older one
  //@ ensures forall(i: nat, (!quickShown && focus >= 0 && i < 8 && foldedMoves(ms, legal, i) > 0) ==> isFoldItem(itemAt(\result.items, titles.length + itemsBetween(ms, legal, slug, expanded, 0, i) + 1), slug, i, expanded.includes(foldKey(slug, i)), foldedMoves(ms, legal, i)))
  //@ ensures forall(i: nat, forall(k: nat, (!quickShown && focus >= 0 && i < 8 && k >= 1 && k < ms.length && isJump(ms, legal, k) && ms[k - 1] === i && jumpsOutOf(ms, legal, i, k) < foldedMoves(ms, legal, i)) ==> holdsEntry(itemAt(\result.items, titles.length + itemsBetween(ms, legal, slug, expanded, 0, i) + 1), jumpsOutOf(ms, legal, i, k), origin, k)))
  //@ ensures forall(i: nat, forall(k: nat, (!quickShown && focus >= 0 && i < 8 && k >= 1 && k < ms.length && isJump(ms, legal, k) && ms[k - 1] === i && (expanded.includes(foldKey(slug, i)) || jumpsOutOf(ms, legal, i, k) >= foldedMoves(ms, legal, i))) ==> isMoveItem(itemAt(\result.items, titles.length + itemsBetween(ms, legal, slug, expanded, 0, i) + 1 + (foldedMoves(ms, legal, i) > 0 ? 1 : 0) + jumpsOutOf(ms, legal, i, k) - (expanded.includes(foldKey(slug, i)) ? 0 : foldedMoves(ms, legal, i))), slug, i, k, ms, legal, steps, ats, origin)))
```

[`graph-rules.ts:669-677`](https://github.com/githubnext/pdd-kit/blob/11be7da57c1316e890deb8184ed942e78885917a/packages/core/src/progress/graph-rules.ts#L669-L677)

```typescript
export function moveItems(slug: string, m: number, open: boolean, ms: number[], legal: boolean[], steps: string[], ats: string[], origin: number[]): GroupItem[] {
  //@ requires legal.length === ms.length && steps.length === ms.length && ats.length === ms.length && origin.length === ms.length
  //@ type k nat
  //@ type j nat
  // A milestone shows its three most recent moves back and folds every older one
  //@ ensures \result.length === (foldedMoves(ms, legal, m) > 0 ? 1 : 0) + shownMoves(ms, legal, m, open)
  //@ ensures foldedMoves(ms, legal, m) > 0 ==> isFoldItem(itemAt(\result, 0), slug, m, open, foldedMoves(ms, legal, m))
  //@ ensures forall(k: nat, (k >= 1 && k < ms.length && isJump(ms, legal, k) && ms[k - 1] === m && jumpsOutOf(ms, legal, m, k) < foldedMoves(ms, legal, m)) ==> holdsEntry(itemAt(\result, 0), jumpsOutOf(ms, legal, m, k), origin, k))
  //@ ensures forall(k: nat, (k >= 1 && k < ms.length && isJump(ms, legal, k) && ms[k - 1] === m && (open || jumpsOutOf(ms, legal, m, k) >= foldedMoves(ms, legal, m))) ==> isMoveItem(itemAt(\result, (foldedMoves(ms, legal, m) > 0 ? 1 : 0) + jumpsOutOf(ms, legal, m, k) - (open ? 0 : foldedMoves(ms, legal, m))), slug, m, k, ms, legal, steps, ats, origin))
```

**Tests**

<details>
<summary>Scenario: five moves back with the fold shut fold the two oldest into one item</summary>

```gherkin
@test @proved @spotFoldShut
Scenario: five moves back with the fold shut fold the two oldest into one item
  Given the reviewers' five moves back to the contracts, at times b, d, f, h and j, eleven entries in all
  When  moveItems builds the reviewers' moves with the fold shut
  Then  the first item reads "2 earlier moves back"
```

</details>

<details>
<summary>Scenario: a shut fold never counts every move</summary>

```gherkin
@test @refuted @refuteFoldShut
Scenario: a shut fold never counts every move
  Given the reviewers' five moves back to the contracts, at times b, d, f, h and j, eleven entries in all
  When  a test claims the first item reads "5 earlier moves back"
  Then  LemmaScript refuses that claim
```

</details>

<details>
<summary>Scenario: with the fold shut, the fold and the three most recent moves show</summary>

```gherkin
@test @proved @spotFoldShutShowsThree
Scenario: with the fold shut, the fold and the three most recent moves show
  Given the reviewers' five moves back to the contracts, at times b, d, f, h and j, eleven entries in all
  When  moveItems builds the reviewers' moves with the fold shut
  Then  it returns 4 items
```

</details>

<details>
<summary>Scenario: a shut fold never shows every move</summary>

```gherkin
@test @refuted @refuteFoldShutShowsThree
Scenario: a shut fold never shows every move
  Given the reviewers' five moves back to the contracts, at times b, d, f, h and j, eleven entries in all
  When  a test claims it returns 6 items
  Then  LemmaScript refuses that claim
```

</details>

<details>
<summary>Scenario: an open fold says it folds them again</summary>

```gherkin
@test @proved @spotFoldOpen
Scenario: an open fold says it folds them again
  Given the reviewers' five moves back to the contracts, at times b, d, f, h and j, eleven entries in all
  When  moveItems builds the reviewers' moves with the fold open
  Then  the first item reads "fold the 2 earlier moves back"
```

</details>

<details>
<summary>Scenario: an open fold never reads as a shut one</summary>

```gherkin
@test @refuted @refuteFoldOpen
Scenario: an open fold never reads as a shut one
  Given the reviewers' five moves back to the contracts, at times b, d, f, h and j, eleven entries in all
  When  a test claims the first item reads "2 earlier moves back"
  Then  LemmaScript refuses that claim
```

</details>

<details>
<summary>Scenario: with the fold open, the fold and all five moves show</summary>

```gherkin
@test @proved @spotFoldOpenShowsAll
Scenario: with the fold open, the fold and all five moves show
  Given the reviewers' five moves back to the contracts, at times b, d, f, h and j, eleven entries in all
  When  moveItems builds the reviewers' moves with the fold open
  Then  it returns 6 items
```

</details>

<details>
<summary>Scenario: an open fold never shows only three</summary>

```gherkin
@test @refuted @refuteFoldOpenShowsAll
Scenario: an open fold never shows only three
  Given the reviewers' five moves back to the contracts, at times b, d, f, h and j, eleven entries in all
  When  a test claims it returns 4 items
  Then  LemmaScript refuses that claim
```

</details>

<details>
<summary>Scenario: the first of two identical moves back is #0</summary>

```gherkin
@test @proved @spotFirstSameMove
Scenario: the first of two identical moves back is #0
  Given two moves back from plan.review to plan.spec, both at time c
  When  moveItems builds the reviewers' moves
  Then  the first move's key is "jump:plan:refunds:2:plan.review>plan.spec@c#0"
```

</details>

<details>
<summary>Scenario: the second of the two is #1, so the keys differ</summary>

```gherkin
@test @proved @spotSecondSameMove
Scenario: the second of the two is #1, so the keys differ
  Given two moves back from plan.review to plan.spec, both at time c
  When  moveItems builds the reviewers' moves
  Then  the second move's key is "jump:plan:refunds:2:plan.review>plan.spec@c#1"
```

</details>

<details>
<summary>Scenario: two identical moves never share a key</summary>

```gherkin
@test @refuted @refuteSecondSameMove
Scenario: two identical moves never share a key
  Given two moves back from plan.review to plan.spec, both at time c
  When  a test claims the second key ends in "@c#0"
  Then  LemmaScript refuses that claim
```

</details>

<details>
<summary>Scenario: a move back from another step at the same time is #0 too</summary>

```gherkin
@test @proved @spotOtherSourceMove
Scenario: a move back from another step at the same time is #0 too
  Given a move back from plan.review and one from plan.check to plan.spec, both at time c
  When  moveItems builds the reviewers' moves
  Then  the second move's key is "jump:plan:refunds:2:plan.check>plan.spec@c#0"
```

</details>

<details>
<summary>Scenario: the step a move left is never left out of the count</summary>

```gherkin
@test @refuted @refuteOtherSourceMove
Scenario: the step a move left is never left out of the count
  Given a move back from plan.review and one from plan.check to plan.spec, both at time c
  When  a test claims the second key is "jump:plan:refunds:2:plan.check>plan.spec@c#1"
  Then  LemmaScript refuses that claim
```

</details>

<details>
<summary>Scenario: security testing's fold has a key of its own</summary>

```gherkin
@test @proved @spotSecurityFoldKey
Scenario: security testing's fold has a key of its own
  Given five moves back from security testing to the contracts
  When  moveItems builds security testing's moves with the fold shut
  Then  the fold's key is "fold:plan:refunds:6"
```

</details>

<details>
<summary>Scenario: security testing's fold never takes the reviewers' key</summary>

```gherkin
@test @refuted @refuteSecurityFoldKey
Scenario: security testing's fold never takes the reviewers' key
  Given five moves back from security testing to the contracts
  When  a test claims the fold's key is "fold:plan:refunds:2"
  Then  LemmaScript refuses that claim
```

</details>

</details>

## 9. `/pdd-status`, `/pdd-graph`, `show`, `watch` → [`focusIndex`](https://github.com/githubnext/pdd-kit/blob/11be7da57c1316e890deb8184ed942e78885917a/packages/core/src/progress/graph-rules.ts#L856-L866)

- **Description:** Chooses the plan the person is most likely looking at, among the record's plans.

### Formal Spec

<details>
<summary>Formal spec</summary>

[`graph-rules.ts:856-866`](https://github.com/githubnext/pdd-kit/blob/11be7da57c1316e890deb8184ed942e78885917a/packages/core/src/progress/graph-rules.ts#L856-L866)

```typescript
export function focusIndex(activeKind: string, activeSlug: string, slugs: string[], ranks: number[], moved: boolean[]): number {
  //@ requires ranks.length === slugs.length && moved.length === slugs.length
  //@ type k nat
  //@ type p nat
  // The focused plan is the active one, else the one that moved last, else the first
  //@ ensures -1 <= \result && \result < slugs.length
  //@ ensures activeKind === "plan" ==> (\result === -1 ? forall(j: nat, j < slugs.length ==> slugs[j] !== activeSlug) : (slugs[\result] === activeSlug && forall(j: nat, j < \result ==> slugs[j] !== activeSlug)))
  //@ ensures activeKind !== "plan" ==> (\result === -1 <==> slugs.length === 0)
  //@ ensures activeKind !== "plan" && \result >= 0 && !moved[\result] ==> forall(j: nat, j < slugs.length ==> !moved[j])
  //@ ensures activeKind !== "plan" && \result >= 0 && !moved[\result] ==> \result === 0
  //@ ensures activeKind !== "plan" && \result >= 0 && moved[\result] ==> forall(j: nat, j < slugs.length && moved[j] ==> !(ranks[\result] < ranks[j]) && (j < \result ==> ranks[j] < ranks[\result]))
```

</details>

### Invariants

<details>
<summary>The focused plan is the active one, else the one that moved last, else the first</summary>

```mermaid
flowchart LR
  a{"active entry a plan?"} -- yes --> b["that plan, or none when the record lacks it"]
  a -- no --> c{"any plan moved?"}
  c -- yes --> d["the plan whose last step is latest, the first of a tie"]
  c -- no --> e["the first plan, or none when there is no plan"]
```

**Caption:** The focused plan, decided from left to right. render.ts ranks the plans' last step times as whole numbers; a time that doesn't read ranks lowest.

**Formal spec**

[`graph-rules.ts:856-866`](https://github.com/githubnext/pdd-kit/blob/11be7da57c1316e890deb8184ed942e78885917a/packages/core/src/progress/graph-rules.ts#L856-L866)

```typescript
export function focusIndex(activeKind: string, activeSlug: string, slugs: string[], ranks: number[], moved: boolean[]): number {
  //@ requires ranks.length === slugs.length && moved.length === slugs.length
  //@ type k nat
  //@ type p nat
  // The focused plan is the active one, else the one that moved last, else the first
  //@ ensures -1 <= \result && \result < slugs.length
  //@ ensures activeKind === "plan" ==> (\result === -1 ? forall(j: nat, j < slugs.length ==> slugs[j] !== activeSlug) : (slugs[\result] === activeSlug && forall(j: nat, j < \result ==> slugs[j] !== activeSlug)))
  //@ ensures activeKind !== "plan" ==> (\result === -1 <==> slugs.length === 0)
  //@ ensures activeKind !== "plan" && \result >= 0 && !moved[\result] ==> forall(j: nat, j < slugs.length ==> !moved[j])
  //@ ensures activeKind !== "plan" && \result >= 0 && !moved[\result] ==> \result === 0
  //@ ensures activeKind !== "plan" && \result >= 0 && moved[\result] ==> forall(j: nat, j < slugs.length && moved[j] ==> !(ranks[\result] < ranks[j]) && (j < \result ==> ranks[j] < ranks[\result]))
```

**Tests**

<details>
<summary>Scenario: a record with no plan focuses none</summary>

```gherkin
@test @proved @spotNoPlanNoFocus
Scenario: a record with no plan focuses none
  Given a record with no plan and no active entry
  When  focusIndex chooses
  Then  it returns -1
```

</details>

<details>
<summary>Scenario: no plan is focused even while a plan is the active entry</summary>

```gherkin
@test @proved @spotActivePlanNoPlans
Scenario: no plan is focused even while a plan is the active entry
  Given the active entry is the plan refunds, and the record holds no plan
  When  focusIndex chooses
  Then  it returns -1
```

</details>

<details>
<summary>Scenario: an active plan never focuses one when there are none</summary>

```gherkin
@test @refuted @refuteActivePlanNoPlans
Scenario: an active plan never focuses one when there are none
  Given the active entry is the plan refunds, and the record holds no plan
  When  a test claims it returns 0
  Then  LemmaScript refuses that claim
```

</details>

<details>
<summary>Scenario: with no active plan, the plan whose last step is latest is focused</summary>

```gherkin
@test @proved @spotLatestPlanFocused
Scenario: with no active plan, the plan whose last step is latest is focused
  Given the plans ledger, refunds and payouts, ranked 1, 3 and 2, each moved, and setup active
  When  focusIndex chooses
  Then  it returns 1, refunds
```

</details>

<details>
<summary>Scenario: the latest plan never loses to the first</summary>

```gherkin
@test @refuted @refuteLatestPlanFocused
Scenario: the latest plan never loses to the first
  Given the plans ledger, refunds and payouts, ranked 1, 3 and 2, each moved
  When  a test claims it returns 0
  Then  LemmaScript refuses that claim
```

</details>

<details>
<summary>Scenario: with no active plan and none moved, the first plan is focused</summary>

```gherkin
@test @proved @spotFirstPlanFocused
Scenario: with no active plan and none moved, the first plan is focused
  Given the plans ledger and refunds, neither moved
  When  focusIndex chooses
  Then  it returns 0
```

</details>

<details>
<summary>Scenario: unmoved plans never focus the last</summary>

```gherkin
@test @refuted @refuteFirstPlanFocused
Scenario: unmoved plans never focus the last
  Given the plans ledger and refunds, neither moved
  When  a test claims it returns 1
  Then  LemmaScript refuses that claim
```

</details>

<details>
<summary>Scenario: an active plan the record no longer holds focuses none</summary>

```gherkin
@test @proved @spotActivePlanGone
Scenario: an active plan the record no longer holds focuses none
  Given the active entry is the plan gone, and the record holds ledger and refunds
  When  focusIndex chooses
  Then  it returns -1
```

</details>

<details>
<summary>Scenario: a missing active plan never falls back to the first</summary>

```gherkin
@test @refuted @refuteActivePlanGone
Scenario: a missing active plan never falls back to the first
  Given the active entry is the plan gone, and the record holds ledger and refunds
  When  a test claims it returns 0
  Then  LemmaScript refuses that claim
```

</details>

<details>
<summary>Scenario: of two plans equally late, the first is focused</summary>

```gherkin
@test @proved @spotTiedPlansFocusTheFirst
Scenario: of two plans equally late, the first is focused
  Given the plans ledger, refunds and payouts, ranked 5, 9 and 9, each moved
  When  focusIndex chooses
  Then  it returns 1, refunds
```

</details>

<details>
<summary>Scenario: a tie never focuses the last</summary>

```gherkin
@test @refuted @refuteTiedPlansFocusTheFirst
Scenario: a tie never focuses the last
  Given the plans ledger, refunds and payouts, ranked 5, 9 and 9
  When  a test claims it returns 2
  Then  LemmaScript refuses that claim
```

</details>

<details>
<summary>Scenario: a plan with no step is never the one that moved last</summary>

```gherkin
@test @proved @spotUnmovedPlanNeverLatest
Scenario: a plan with no step is never the one that moved last
  Given the plans ledger, refunds and payouts, ranked 99, 3 and 3, ledger not moved
  When  focusIndex chooses
  Then  it returns 1, refunds
```

</details>

<details>
<summary>Scenario: an unmoved plan never ranks as latest</summary>

```gherkin
@test @refuted @refuteUnmovedPlanNeverLatest
Scenario: an unmoved plan never ranks as latest
  Given the plans ledger, refunds and payouts, ranked 99, 3 and 3, ledger not moved
  When  a test claims it returns 0
  Then  LemmaScript refuses that claim
```

</details>

<details>
<summary>Scenario: a record edited to hold two plans with one slug keeps the last, and Tab goes through every plan left</summary>

```gherkin
@integration @passed
Scenario: a record edited to hold two plans with one slug keeps the last, and Tab goes through every plan left
  Given a record holding refunds at plan.spec, refunds at prove.implement and ledger
  When  readProgress reads it and the panel opens
  Then  it keeps refunds at prove.implement and ledger, and the panel shows refunds (1 of 2)
  And   Tab shows ledger (2 of 2), and Tab again comes back to refunds
```

</details>

</details>

## 10. `show --format mermaid` → [`allMoves`](https://github.com/githubnext/pdd-kit/blob/11be7da57c1316e890deb8184ed942e78885917a/packages/core/src/progress/graph-rules.ts#L498-L503)

- **Description:** Lists every move back the plan's history records, none folded, for the Mermaid chart.

### Formal Spec

<details>
<summary>Formal spec</summary>

[`graph-rules.ts:498-503`](https://github.com/githubnext/pdd-kit/blob/11be7da57c1316e890deb8184ed942e78885917a/packages/core/src/progress/graph-rules.ts#L498-L503)

```typescript
export function allMoves(ms: number[], legal: boolean[], origin: number[]): MoveOut[] {
  //@ requires legal.length === ms.length && origin.length === ms.length
  //@ type k nat
  // Every move back the history records is listed once, in history order, from the milestone it left to the one it went back to
  //@ ensures \result.length === jumpsBefore(ms, legal, ms.length)
  //@ ensures forall(k: nat, (k >= 1 && k < ms.length && isJump(ms, legal, k)) ==> jumpsBefore(ms, legal, k) < \result.length && moveAt(\result, jumpsBefore(ms, legal, k)).from === ms[k - 1] && moveAt(\result, jumpsBefore(ms, legal, k)).to === ms[k] && moveAt(\result, jumpsBefore(ms, legal, k)).entry === origin[k])
```

</details>

### Invariants

<details>
<summary>Every move back the history records is listed once, in history order, from the milestone it left to the one it went back to</summary>

```mermaid
flowchart LR
  h["history 5, 6, 1, 4, 5, 6, 1"] --> k{"allowed and lower than the entry before?"}
  k -- yes --> m["a move: from, to, entry"]
  k -- no --> s["skipped"]
```

**Caption:** Each allowed move to an earlier milestone becomes one move, in history order, with the entry's place in the whole history. The checklist's folds don't apply here.

**Formal spec**

[`graph-rules.ts:498-503`](https://github.com/githubnext/pdd-kit/blob/11be7da57c1316e890deb8184ed942e78885917a/packages/core/src/progress/graph-rules.ts#L498-L503)

```typescript
export function allMoves(ms: number[], legal: boolean[], origin: number[]): MoveOut[] {
  //@ requires legal.length === ms.length && origin.length === ms.length
  //@ type k nat
  // Every move back the history records is listed once, in history order, from the milestone it left to the one it went back to
  //@ ensures \result.length === jumpsBefore(ms, legal, ms.length)
  //@ ensures forall(k: nat, (k >= 1 && k < ms.length && isJump(ms, legal, k)) ==> jumpsBefore(ms, legal, k) < \result.length && moveAt(\result, jumpsBefore(ms, legal, k)).from === ms[k - 1] && moveAt(\result, jumpsBefore(ms, legal, k)).to === ms[k] && moveAt(\result, jumpsBefore(ms, legal, k)).entry === origin[k])
```

**Tests**

<details>
<summary>Scenario: five moves back from the reviewers are five moves for the chart</summary>

```gherkin
@test @proved @spotAllFiveMoves
Scenario: five moves back from the reviewers are five moves for the chart
  Given the reviewers' five moves back to the contracts, at times b, d, f, h and j, eleven entries in all
  When  allMoves lists the moves
  Then  it returns 5 moves
```

</details>

<details>
<summary>Scenario: the chart never folds moves as the checklist does</summary>

```gherkin
@test @refuted @refuteAllFiveMoves
Scenario: the chart never folds moves as the checklist does
  Given the reviewers' five moves back to the contracts, at times b, d, f, h and j, eleven entries in all
  When  a test claims it returns 3 moves
  Then  LemmaScript refuses that claim
```

</details>

<details>
<summary>Scenario: the oldest move, the one the checklist folds first, comes first</summary>

```gherkin
@test @proved @spotOldestMoveFirst
Scenario: the oldest move, the one the checklist folds first, comes first
  Given the reviewers' five moves back to the contracts, at times b, d, f, h and j, eleven entries in all
  When  allMoves lists the moves
  Then  the first move's entry is 2
```

</details>

<details>
<summary>Scenario: the chart never starts after the fold</summary>

```gherkin
@test @refuted @refuteOldestMoveFirst
Scenario: the chart never starts after the fold
  Given the reviewers' five moves back to the contracts, at times b, d, f, h and j, eleven entries in all
  When  a test claims the first move's entry is 6
  Then  LemmaScript refuses that claim
```

</details>

<details>
<summary>Scenario: a move back from security testing leaves 6 for 1, and a refused one is no move</summary>

```gherkin
@test @proved @spotMoveFromSecurity
Scenario: a move back from security testing leaves 6 for 1, and a refused one is no move
  Given the history 5, 6, 1, 4, 5, 6, 1, with the last move refused
  When  allMoves lists the moves
  Then  it returns one move, from 6
```

</details>

<details>
<summary>Scenario: a refused move is never drawn</summary>

```gherkin
@test @refuted @refuteMoveFromSecurity
Scenario: a refused move is never drawn
  Given the history 5, 6, 1, 4, 5, 6, 1, with the last move refused
  When  a test claims the result is -1, so not exactly one move from 6
  Then  LemmaScript refuses that claim
```

</details>

</details>

# Glossary

<details>
<summary>Glossary</summary>

Shared vocabulary for humans and agents.

## Plans and their history

**Milestone**:
One of a plan's eight stages, numbered 0 to 7: 0 intent, 1 contracts, 2 reviewers, 3 plan written, 4 you approve, 5 code and its proof, 6 security testing, 7 build and CI.
_Avoid_: phase, station, box

**Planning**:
The **milestones** 0 to 4. An **entry** in planning starts a new **round** of proving.
_Avoid_: plan stage

**History**:
The steps a plan recorded, in order. The rules read only its plan steps, as three parallel arrays: **ms**, **legal** and **repairs**.
_Avoid_: log, trail

**Entry**:
One recorded step of a **history**, named by its position from 0. In the history 0, 1, 2, 1, entry 3 is on **milestone** 1.
_Avoid_: row, record

**ms**:
The **milestone** of each **entry**, in order, such as `[0, 1, 2, 1]`. The caller reads each from step-rules.ts's `milestoneOf`.
_Avoid_: milestones array

**legal**:
For each **entry**, whether step-rules.ts's `transitionRefusal` allows the move into it from the entry before it. Entry 0 is always `true`.
_Avoid_: valid, allowed flags

**repairs**:
For each **entry**, whether its step is `prove.repair`, such as `[false, false, true]`.
_Avoid_: fix flags

**Move back**:
An **entry** that moves the plan to an earlier **milestone** than the entry before it, by an allowed move. In 0, 1, 2, 1, entry 3 is a move back from the reviewers to the contracts.
_Avoid_: jump, regression, return

**isJump**:
Whether **entry** `k` is a **move back**: `k` is at least 1 and inside both arrays, **legal** marks it, and its **milestone** is lower than entry `k - 1`'s.
_Avoid_: is move

**jumpsInto**:
How many of the first `n` **entries** are **moves back** into milestone `m`. In 0, 1, 2, 1, 2, 1, 0, `jumpsInto` for milestone 1 over all seven entries is 2.
_Avoid_: redo total

**jumpsOutOf**:
How many of the first `n` **entries** are **moves back** out of milestone `m`, from the entry before. In 0, 1, 2, 1, 2, 1, 0, `jumpsOutOf` for milestone 1 over all seven entries is 1.
_Avoid_: departures

**Redone**:
How often a **milestone** was done again: the **moves back** into it. The checklist shows it as "redone ×2".
_Avoid_: retried, reopened

**shownJumps**:
The number of **moves back** out of one **milestone** that are shown: 3.
_Avoid_: page size

**Fold**:
The one "+N earlier" row that holds a **milestone**'s older **moves back**, past the three most recent. Four moves back out of the reviewers show three moves and "+1 earlier".
_Avoid_: collapse, overflow

**Round**:
The **entries** after the last entry in **planning**. A changed contract sends the plan back to planning, so proving starts over.
_Avoid_: cycle, iteration

**roundStart**:
Where the current **round** starts among the first `n` **entries**: the entry after the last one in **planning**, or 0 when none is. For 5, 6, 1, 5, 6, it is 3. Its own contract fixes that one answer. The start comes right after an entry in planning, and no entry from the start up to `n` is in planning. When `n` is outside 1 to the history's length, the start is 0.
_Avoid_: round index

**repairsBetween**:
How many **entries** from `from` up to entry `n` are repairs. For repairs `[true, false, true]`, from 1 to 3 it is 1.
_Avoid_: repair total

**Loop**:
A **milestone** whose step can repeat with a numbered try: `plan.review` for the reviewers, `prove.attack` for security testing.
_Avoid_: retry block

**Try**:
The number a loop's step records, from 1. A loop that starts over records try 1 again.
_Avoid_: attempt, round

**flags**:
For each **entry**, whether its step is the **loop**'s step, such as `[false, true, true]`.
_Avoid_: loop mask

**tries**:
For each **entry**, the **try** its step recorded, 1 when it records none, such as `[1, 1, 2]`.
_Avoid_: attempt numbers

**lastTryIn**:
The **try** of the last of the first `n` **entries** that **flags** marks, or 0 when none is. For flags `[false, true, true]` and tries `[1, 1, 2]`, it is 2.
_Avoid_: max try

**MilestoneStatus**:
A **milestone**'s status in the checklist's words: `"done"`, `"now"`, `"to-do"` or `"stopped"`.
_Avoid_: state, colour

**at**:
The **milestone** of the plan's current step, or -1 when the plan has no step.
_Avoid_: current index

**finished**:
Whether the plan's current step finishes its **milestone**: `approved`, `proved` or `ship.done`.
_Avoid_: complete

**stopped**:
Whether the plan's current step is `blocked` or `failed`.
_Avoid_: halted, error

## Items and groups

**GroupItem**:
One row the checklist and every drawing show: a milestone, a move back, a fold, a backend's setup or the inline check. It holds its status, label, tries, key, recorded entries and counts. A field that doesn't apply holds "", 0 or -1.
_Avoid_: row, node

**ItemGroup**:
One group of **items**: Set up, Quick check, Plan, Prove or Ship, with its status, whether it counts its steps, how many are done of how many, and where its items start (`first`) and how many there are (`count`).
_Avoid_: stage block, section

**ItemGroups**:
The groups and all their items, in the order the checklist lists them.
_Avoid_: model, view data

**Fold key**:
The key that opens or shuts a milestone's **fold**: `fold:plan:<slug>:<milestone>`, such as `fold:plan:refunds:6`.
_Avoid_: expand key

**Move key**:
A **move back**'s key: `jump:plan:<slug>:<milestone>:<from step>><to step>@<time>#<n>`, where `<n>` counts the same move out of the same milestone before it. Two identical moves at one time get `#0` and `#1`.
_Avoid_: jump id

**expanded**:
The **fold keys** the person opened.
_Avoid_: open folds list

**origin**:
For each plan **entry**, its place in the whole history, quick-check and setup entries included, such as `[0, 2, 3]`.
_Avoid_: index map

**focus**:
The place of the focused plan among the record's plans, or -1 when no plan is focused.
_Avoid_: selection

**itemAt**:
Item `i` of a list of items, or an empty quick item past its end.
_Avoid_: get

**groupAt**:
Group `g` of a list of groups, or an empty group past its end.
_Avoid_: get

**itemsBetween**:
How many items milestones `from` up to `to` add: each its own item, its fold when it has one, and each **move back** it shows.
_Avoid_: item total

**foldedMoves**:
How many **moves back** out of a milestone fold into its "+N earlier" item: all but the three most recent, or 0.
_Avoid_: hidden moves

**shownMoves**:
How many **moves back** out of a milestone show: all of them when its fold is open, else the three most recent at most.
_Avoid_: visible moves

**atMilestone**:
How many of the first `n` **entries** are at a milestone.
_Avoid_: milestone count

**holdsEntry**:
Whether an item holds, at a given place in its `entries`, a given **entry**'s place in the whole history (**origin**).
_Avoid_: contains

**holdsNumber**:
Whether a list of numbers holds, at a given place, a given **entry**'s place in the whole history (**origin**).
_Avoid_: contains

**isMilestoneItem**:
Whether an item is a milestone's own: its status by **milestoneStatus**, its label, its tries in words, how often it was **redone**, the current **round**'s repairs on security testing, its key, and the blocked or failed step it stopped on.
_Avoid_: milestone check

**isFoldItem**:
Whether an item is a milestone's "+N earlier" item: done, how many moves it folds, its words ("2 earlier moves back" shut, "fold the 2 earlier moves back" open) and its **fold key**.
_Avoid_: fold check

**isMoveItem**:
Whether an item is the **move back** at a given **entry**: done, its target milestone, its time, its words ("back to the contracts") and its **move key**.
_Avoid_: move check

**isSetupItem**:
Whether an item is a backend's setup row: done with the backend's name once `setup.ready`, else now, saying what it is doing, with the key `setup:<backend>`.
_Avoid_: setup check

**isQuickItem**:
Whether an item is the inline check's row: now, with its note, and the key `quick`.
_Avoid_: quick check test

**isGroup**:
Whether a group has a given label, counting flag, first item and item count, with its status, done count and total from its steps.
_Avoid_: group check

**isMoveKind**:
Whether an item is a **move back** or a **fold**. A group leaves both out of its steps.
_Avoid_: non-step

**stepsFrom**:
How many of `n` items from `first` on are steps, not moves back or folds.
_Avoid_: step total

**statusFrom**:
How many of `n` items from `first` on are steps with a given status.
_Avoid_: status total

**groupStatus**:
A group's status from its steps': stopped when one stopped, done when all are, to do when none started, else now.
_Avoid_: group colour

**MoveOut**:
A **move back** as the Mermaid chart draws it: the milestone it left (`from`), the one it went back to (`to`), and its **entry**'s place in the whole history.
_Avoid_: edge

**jumpsBefore**:
How many of the first `n` **entries** are **moves back**. **allMoves** puts entry `k`'s move at this place.
_Avoid_: move index

**moveAt**:
Move `i` of a list of moves, or a move from -1 to -1 past its end.
_Avoid_: get

**ranks**:
Each plan's last plan step time as a whole number, larger for later, as render.ts's `timeRank` reads it. A time that doesn't read ranks lowest.
_Avoid_: timestamps

**moved**:
For each plan, whether it has a recorded plan step.
_Avoid_: active flags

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

**//@ ensures**:
What the function promises about `\result`, the value it returns, for every input that meets its `//@ requires`.
_Avoid_: postcondition

**//@ requires**:
What every caller must make true, such as `legal.length === ms.length`.
_Avoid_: precondition

**//@ pure**:
Marks a function that a contract may call. LemmaScript reads its body as its meaning.
_Avoid_: helper

**nat**:
A whole number from 0 up. `//@ type k nat` gives a counter this type in the proof.
_Avoid_: unsigned

**<==>**:
"exactly when": `a <==> b` holds when both are true or both are false.
_Avoid_: iff

**forall**:
A condition for every value: `forall(k: nat, … ==> ms[k] >= 5)` says that every entry `k` the condition picks is outside **planning**.
_Avoid_: for each

**==>**:
"if": `a ==> b` means that when `a` holds, `b` holds too.
_Avoid_: implies arrow

## Relationships

- A **history** has one **entry** per recorded plan step, and **ms**, **legal**, **repairs**, **flags** and **tries** each have one value per entry.
- A **move back** goes out of one **milestone** and into one earlier milestone, so it adds 1 to **jumpsOutOf** for the first and 1 to **jumpsInto** for the second.
- A **milestone** has at most one **fold**, holding every **move back** out of it except the **shownJumps** most recent.
- A plan has one current **round**, and **repairCount** counts the repairs inside it.
- The checklist and the graph read the same items from render.ts's `progressGroups`, so they show the same statuses and counts.
- **ItemGroups** has one **ItemGroup** per group shown and one **GroupItem** per row, and each group's items are `count` items from `first` on.
- A milestone adds one own item, at most one **fold** and one item per **move back** it shows.
- **allMoves** has one **MoveOut** per **move back** of the history, folded ones included.

## Flagged ambiguities

- "Jump" in the code and "move back" in the views name the same thing. Settled: this plan says **move back**, and the code's names keep `jump`.
- "Tries" while a loop runs and "tries" after it finishes differ. While it runs, the checklist shows "try 2 of 10" from the plan's current step. After it finishes, it shows **lastTry**'s count.
- "Redone" counts moves back into a milestone, not out of it. A milestone the plan left by a move back isn't redone by that move.
- The rules read moves between consecutive plan entries. A setup or quick-check step that a hand-edited history holds is left out first, so the entries on either side of it count as consecutive.
- The spec's note "loop counts equal what the history records" covers the finished count only. A history that skips the loop in a later round still shows the earlier round's tries.

## Trusted Computing Base

**lsc-translation** *(assumed)*:
LemmaScript's translator writes Lean that means what the TypeScript means. Nothing checks this translation. The Node tests run the same tests on the TypeScript. → [`graph-rules.ts:20-228`](https://github.com/githubnext/pdd-kit/blob/8c58974a1f6ee5e755383d09bcb7b2e5f66190c9/packages/core/src/progress/graph-rules.ts#L20-L228)

**Numbers are whole numbers** *(assumed)*:
The proofs read each `number` as a whole number of any size. The code adds 1 to counts and subtracts from positions, and these stay exact while an array is shorter than 2^53 entries. → [`graph-rules.ts:63-136`](https://github.com/githubnext/pdd-kit/blob/8c58974a1f6ee5e755383d09bcb7b2e5f66190c9/packages/core/src/progress/graph-rules.ts#L63-L136)

**Plain data** *(assumed)*:
The arrays the rules read from their callers are plain data of their declared types, with no getters, setters or proxies. The JavaScript standard library is unchanged. The checker checks this only inside graph-rules.ts. → [`graph-rules.ts:20-228`](https://github.com/githubnext/pdd-kit/blob/8c58974a1f6ee5e755383d09bcb7b2e5f66190c9/packages/core/src/progress/graph-rules.ts#L20-L228)

**The caller in render.ts** *(assumed)*:
`progressGroups` reads the record and calls **progressGroupsOf**. The record reader, `parseRecord` in progress-record.ts, keeps only the last plan of each slug and the last setup of each backend, as the record's writer does, so no two plans share a slug and no two setup rows share a key. `progressGroups` keeps only plan steps (`isPlanStep`), and hands the rules only safe whole numbers as indices. It passes slugs, backends and times through `leanText`, so two different texts stay different and no lone surrogate reaches the rules. A plan whose tries aren't safe whole numbers is drawn as no plan, and the setup stays. `focusPlan` ranks each plan's last plan step by `timeRank` and calls **focusIndex**. Widths count in terminal columns. This adapter is tested, not proven. → [`render.ts:109-151`](https://github.com/githubnext/pdd-kit/blob/34953601a615c10a1c3400c93c5631fc0905529b/packages/core/src/progress/render.ts#L109-L151), [`render.ts:346-394`](https://github.com/githubnext/pdd-kit/blob/34953601a615c10a1c3400c93c5631fc0905529b/packages/core/src/progress/render.ts#L346-L394)

**The record's rules in step-rules.ts** *(assumed)*:
`milestoneOf` gives each plan step its milestone from 0 to 7, `transitionRefusal` returns "" for an allowed move, and `isPlanStep` names the plan's steps. Their own LemmaScript unit proves them. → [`step-rules.ts:77-79`](https://github.com/githubnext/pdd-kit/blob/8c58974a1f6ee5e755383d09bcb7b2e5f66190c9/packages/core/src/progress/step-rules.ts#L77-L79), [`step-rules.ts:147-150`](https://github.com/githubnext/pdd-kit/blob/8c58974a1f6ee5e755383d09bcb7b2e5f66190c9/packages/core/src/progress/step-rules.ts#L147-L150)

**The recursive helpers** *(assumed)*:
`jumpsInto`, `jumpsOutOf`, `roundStart`, `repairsBetween` and `lastTryIn` say what the contracts mean, and the code never calls them at run time. They recurse once per entry, so a direct caller with 25,000 or more entries can run out of stack. They stay exported because tsconfig's `noUnusedLocals` refuses a function that only `//@` comments use, and LemmaScript 0.6.19 has no proof-only functions. → [`graph-rules.ts:230-231`](https://github.com/githubnext/pdd-kit/blob/8c58974a1f6ee5e755383d09bcb7b2e5f66190c9/packages/core/src/progress/graph-rules.ts#L230-L231)

</details>
