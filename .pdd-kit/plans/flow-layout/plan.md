# Flow chart layout Specification

| Author(s) | Tags |
| --- | --- |
| Disa Mhembere | `progress`, `LemmaScript`, `flow chart`, `layout`, `graph` |

# Summary

- **What it does:** Decides, on plain numbers, where the flow chart of /pdd-graph puts its spine, boxes, return lines, labels and security loop. It also decides when the chart keeps its return lines, which shape a narrow row takes and which row each box goes on. Each choice reads both styles' lengths, so ASCII changes only the symbols. A narrow branch names its box before its time. LemmaScript checked each rule for every input. flow-chart.ts, which puts the chart's parts in rows by these rules, is tested, not proven: its proof continues in a follow-up.
- **Entrypoints:**
  - `tagWidth`: Gives how wide a stage tag is at most: 7 columns, or 9 in ASCII.
  - `spineBand`: Gives the spine's column for a width, before the labels or the boxes push it right.
  - `halfOf`: Gives half a length, rounded down, which centres a box on the spine.
  - `railColumn`: Gives the column of the return line with a given rank, counted from the left.
  - `freeColumn`: Gives the first column right of the stage tags and the return lines, where the jumps' labels start.
  - `spineColumn`: Places the spine at its column for the width, or further right when the jumps' labels or the boxes need the room.
  - `boxLeft`: Gives the column a box starts at: centred on the spine, and never left of the labels' column.
  - `arrowLength`: Gives how many line characters the arrow from a return line into its box has.
  - `jumpFill`: Gives how many line characters follow a jump's label before its line meets the spine.
  - `armColumn`: Places the security loop's arm right of the security box and of its repair label.
  - `stopsBeside`: Says whether blocked and failed stand side by side, which needs 70 columns and room left of the spine in both styles.
  - `wideFits`: Says whether the chart keeps its return lines: only from 57 columns, and only when every row fits in both styles.
  - `shapeIndex`: Picks the shape a row of the narrow chart takes: the fullest that fits in both styles, else the barest.
  - `keptChars`: Gives how many characters of a row's text a room keeps, leaving room for the ellipsis when it cuts the text.
  - `rowsBefore`: Counts the rows that the parts of the first boxes of the chart take.
  - `boxRow`: Gives the row a box goes on, from the rows that the parts of the chart before it take.

# Entrypoints

## 1. [`tagWidth`](https://github.com/githubnext/pdd-kit/blob/8c58974a1f6ee5e755383d09bcb7b2e5f66190c9/packages/core/src/progress/flow-rules.ts#L11-L16)

- **Description:** Gives how wide a stage tag is at most: 7 columns, or 9 in ASCII.

### Formal Spec

<details>
<summary>Formal spec</summary>

[`flow-rules.ts:11-14`](https://github.com/githubnext/pdd-kit/blob/8c58974a1f6ee5e755383d09bcb7b2e5f66190c9/packages/core/src/progress/flow-rules.ts#L11-L14)

```typescript
//@ pure
export function tagWidth(ascii: boolean): number {
  // Note: a stage tag takes 7 columns, 9 in ASCII, whose marks take 3.
  //@ ensures \result === (ascii ? 9 : 7)
```

</details>

## 2. [`spineBand`](https://github.com/githubnext/pdd-kit/blob/8c58974a1f6ee5e755383d09bcb7b2e5f66190c9/packages/core/src/progress/flow-rules.ts#L19-L24)

- **Description:** Gives the spine's column for a width, before the labels or the boxes push it right.

### Formal Spec

<details>
<summary>Formal spec</summary>

[`flow-rules.ts:19-22`](https://github.com/githubnext/pdd-kit/blob/8c58974a1f6ee5e755383d09bcb7b2e5f66190c9/packages/core/src/progress/flow-rules.ts#L19-L22)

```typescript
//@ pure
export function spineBand(width: number, ascii: boolean): number {
  // Note: the spine stands at column 29 below 70 columns and 33 from 70, two columns further right in ASCII.
  //@ ensures \result === (width >= 70 ? 33 : 29) + (ascii ? 2 : 0)
```

</details>

## 3. [`halfOf`](https://github.com/githubnext/pdd-kit/blob/8c58974a1f6ee5e755383d09bcb7b2e5f66190c9/packages/core/src/progress/flow-rules.ts#L27-L35)

- **Description:** Gives half a length, rounded down, which centres a box on the spine.

### Formal Spec

<details>
<summary>Formal spec</summary>

[`flow-rules.ts:27-32`](https://github.com/githubnext/pdd-kit/blob/8c58974a1f6ee5e755383d09bcb7b2e5f66190c9/packages/core/src/progress/flow-rules.ts#L27-L32)

```typescript
//@ pure
export function halfOf(len: number): number {
  //@ type len nat
  //@ decreases len
  // Note: half of the length, rounded down.
  //@ ensures 2 * \result <= len && len <= 2 * \result + 1
```

</details>

## 4. [`railColumn`](https://github.com/githubnext/pdd-kit/blob/8c58974a1f6ee5e755383d09bcb7b2e5f66190c9/packages/core/src/progress/flow-rules.ts#L38-L45)

- **Description:** Gives the column of the return line with a given rank, counted from the left.

### Formal Spec

<details>
<summary>Formal spec</summary>

[`flow-rules.ts:38-43`](https://github.com/githubnext/pdd-kit/blob/8c58974a1f6ee5e755383d09bcb7b2e5f66190c9/packages/core/src/progress/flow-rules.ts#L38-L43)

```typescript
//@ pure
export function railColumn(rank: number, ascii: boolean): number {
  // No two labels or lines overlap
  //@ ensures rank >= 0 ==> \result >= (ascii ? 9 : 7) + 1
  // Note: the return lines stand two columns apart, from the column after the stage tags and a space.
  //@ ensures \result === (ascii ? 9 : 7) + 1 + 2 * rank
```

</details>

### Invariants

<details>
<summary>No two labels or lines overlap</summary>

```mermaid
flowchart LR
    tag["stage tag: columns 0 to 6, or 0 to 8 in ASCII"] --> r0["rank 0 at 8, or 10"] --> r1["rank 1 at 10, or 12"] --> r2["rank 2 at 12, or 14"]
```

**Caption:** The return lines stand two columns apart, right of the stage tags and a space. In ASCII the tags are 9 wide, so the third line stands at column 14.

**Formal spec**

[`flow-rules.ts:38-43`](https://github.com/githubnext/pdd-kit/blob/8c58974a1f6ee5e755383d09bcb7b2e5f66190c9/packages/core/src/progress/flow-rules.ts#L38-L43)

```typescript
//@ pure
export function railColumn(rank: number, ascii: boolean): number {
  // No two labels or lines overlap
  //@ ensures rank >= 0 ==> \result >= (ascii ? 9 : 7) + 1
  // Note: the return lines stand two columns apart, from the column after the stage tags and a space.
  //@ ensures \result === (ascii ? 9 : 7) + 1 + 2 * rank
```

**Tests**

<details>
<summary>Scenario: in ASCII, the third return line stands at column 14</summary>

```gherkin
@test @proved @spotThirdRailAscii
Scenario: in ASCII, the third return line stands at column 14
  Given the ASCII style
  When  railColumn places the return line of rank 2
  Then  it returns 14
```

</details>

<details>
<summary>Scenario: the first return line stands at column 8</summary>

```gherkin
@test @proved @spotFirstRail
Scenario: the first return line stands at column 8
  Given the Unicode style
  When  railColumn places the return line of rank 0
  Then  it returns 8
```

</details>

<details>
<summary>Scenario: the third return line can't ignore the wider ASCII tags</summary>

```gherkin
@test @refuted @refuteThirdRailAscii
Scenario: the third return line can't ignore the wider ASCII tags
  Given the ASCII style
  When  a test claims railColumn returns 12 for rank 2
  Then  LemmaScript refuses that claim
```

</details>

</details>

## 5. [`freeColumn`](https://github.com/githubnext/pdd-kit/blob/8c58974a1f6ee5e755383d09bcb7b2e5f66190c9/packages/core/src/progress/flow-rules.ts#L48-L56)

- **Description:** Gives the first column right of the stage tags and the return lines, where the jumps' labels start.

### Formal Spec

<details>
<summary>Formal spec</summary>

[`flow-rules.ts:48-54`](https://github.com/githubnext/pdd-kit/blob/8c58974a1f6ee5e755383d09bcb7b2e5f66190c9/packages/core/src/progress/flow-rules.ts#L48-L54)

```typescript
//@ pure
export function freeColumn(rails: number, ascii: boolean): number {
  // No two labels or lines overlap
  //@ ensures forall(r: nat, r < rails ==> railColumn(r, ascii) + 2 <= \result)
  //@ ensures forall(r: nat, r + 1 < rails ==> railColumn(r, ascii) + 2 <= railColumn(r + 1, ascii))
  // Note: the column after the last return line and a space.
  //@ ensures \result === tagWidth(ascii) + 1 + 2 * rails
```

</details>

### Invariants

<details>
<summary>No two labels or lines overlap</summary>

```mermaid
flowchart LR
    tag["stage tags"] --> r0["return line 0 at 8"] --> r1["return line 1 at 10"] --> free["labels from 12"]
```

**Caption:** With two return lines in Unicode, the lines stand at columns 8 and 10. The jumps' labels start at column 12, after a space.

**Formal spec**

[`flow-rules.ts:48-54`](https://github.com/githubnext/pdd-kit/blob/8c58974a1f6ee5e755383d09bcb7b2e5f66190c9/packages/core/src/progress/flow-rules.ts#L48-L54)

```typescript
//@ pure
export function freeColumn(rails: number, ascii: boolean): number {
  // No two labels or lines overlap
  //@ ensures forall(r: nat, r < rails ==> railColumn(r, ascii) + 2 <= \result)
  //@ ensures forall(r: nat, r + 1 < rails ==> railColumn(r, ascii) + 2 <= railColumn(r + 1, ascii))
  // Note: the column after the last return line and a space.
  //@ ensures \result === tagWidth(ascii) + 1 + 2 * rails
```

[`flow-rules.ts:38-43`](https://github.com/githubnext/pdd-kit/blob/8c58974a1f6ee5e755383d09bcb7b2e5f66190c9/packages/core/src/progress/flow-rules.ts#L38-L43)

```typescript
//@ pure
export function railColumn(rank: number, ascii: boolean): number {
  // No two labels or lines overlap
  //@ ensures rank >= 0 ==> \result >= (ascii ? 9 : 7) + 1
  // Note: the return lines stand two columns apart, from the column after the stage tags and a space.
  //@ ensures \result === (ascii ? 9 : 7) + 1 + 2 * rank
```

[`flow-rules.ts:11-14`](https://github.com/githubnext/pdd-kit/blob/8c58974a1f6ee5e755383d09bcb7b2e5f66190c9/packages/core/src/progress/flow-rules.ts#L11-L14)

```typescript
//@ pure
export function tagWidth(ascii: boolean): number {
  // Note: a stage tag takes 7 columns, 9 in ASCII, whose marks take 3.
  //@ ensures \result === (ascii ? 9 : 7)
```

**Tests**

<details>
<summary>Scenario: the labels of three return lines start two columns right of the last line, as no fewer may</summary>

```gherkin
@test @proved @spotLabelsClearLastRail
Scenario: the labels of three return lines start two columns right of the last line, as no fewer may
  Given three return lines in Unicode
  When  freeColumn and railColumn give the labels' column and the last line's
  Then  the labels start at least 2 columns right of the last line
  And   they start exactly 2 columns right of it
```

</details>

<details>
<summary>Scenario: in ASCII, the labels of two return lines start at column 14</summary>

```gherkin
@test @proved @spotFreeColumnAscii
Scenario: in ASCII, the labels of two return lines start at column 14
  Given two return lines in ASCII
  When  freeColumn gives the labels' column
  Then  it returns 14
```

</details>

<details>
<summary>Scenario: in ASCII a stage tag takes 9 columns</summary>

```gherkin
@test @proved @spotTagWidthAscii
Scenario: in ASCII a stage tag takes 9 columns
  Given the ASCII style
  When  tagWidth gives a stage tag's width
  Then  it returns 9
```

</details>

<details>
<summary>Scenario: the labels can't need three columns past the last return line</summary>

```gherkin
@test @refuted @refuteLabelsClearLastRail
Scenario: the labels can't need three columns past the last return line
  Given three return lines in Unicode
  When  a test claims the labels start at least 3 columns right of the last line
  Then  LemmaScript refuses that claim
```

</details>

<details>
<summary>Scenario: return lines into four boxes cross where they must, and a run blocked in security takes its blocked exit</summary>

```gherkin
@unit @passed
Scenario: return lines into four boxes cross where they must, and a run blocked in security takes its blocked exit
  Given a run whose jumps went back into four boxes, with a fold and jumps from security and ship
  And   security stopped the run as blocked
  When  flowRows draws it at 84 columns and at 44 columns
  Then  each drawing equals the one the test holds
  And   flowRows placed every row without two parts overlapping, since it throws when two parts overlap
```

</details>

</details>

## 6. [`spineColumn`](https://github.com/githubnext/pdd-kit/blob/8c58974a1f6ee5e755383d09bcb7b2e5f66190c9/packages/core/src/progress/flow-rules.ts#L62-L73)

- **Description:** Places the spine at its column for the width, or further right when the jumps' labels or the boxes need the room.

### Formal Spec

<details>
<summary>Formal spec</summary>

[`flow-rules.ts:62-68`](https://github.com/githubnext/pdd-kit/blob/8c58974a1f6ee5e755383d09bcb7b2e5f66190c9/packages/core/src/progress/flow-rules.ts#L62-L68)

```typescript
export function spineColumn(band: number, free: number, labelLen: number, half: number): number {
  // No two labels or lines overlap
  //@ ensures \result >= free + labelLen + 1
  //@ ensures \result >= free + half
  // Note: the spine stays at its column for the width unless the labels or boxes need it further right.
  //@ ensures \result >= band
  //@ ensures \result === band || \result === free + labelLen + 1 || \result === free + half
```

</details>

### Invariants

<details>
<summary>No two labels or lines overlap</summary>

```mermaid
flowchart LR
    band["the spine's column for the width: 29"] --> need{"labels or boxes need more?"}
    need -- "a label 15 long from column 16 needs 32" --> pushed["the spine stands at 32"]
    need -- no --> stays["the spine stays at 29"]
```

**Caption:** A label 15 long from column 16 ends at column 30. The spine moves from column 29 to column 32, a blank column past the label.

**Formal spec**

[`flow-rules.ts:62-68`](https://github.com/githubnext/pdd-kit/blob/8c58974a1f6ee5e755383d09bcb7b2e5f66190c9/packages/core/src/progress/flow-rules.ts#L62-L68)

```typescript
export function spineColumn(band: number, free: number, labelLen: number, half: number): number {
  // No two labels or lines overlap
  //@ ensures \result >= free + labelLen + 1
  //@ ensures \result >= free + half
  // Note: the spine stays at its column for the width unless the labels or boxes need it further right.
  //@ ensures \result >= band
  //@ ensures \result === band || \result === free + labelLen + 1 || \result === free + half
```

[`flow-rules.ts:19-22`](https://github.com/githubnext/pdd-kit/blob/8c58974a1f6ee5e755383d09bcb7b2e5f66190c9/packages/core/src/progress/flow-rules.ts#L19-L22)

```typescript
//@ pure
export function spineBand(width: number, ascii: boolean): number {
  // Note: the spine stands at column 29 below 70 columns and 33 from 70, two columns further right in ASCII.
  //@ ensures \result === (width >= 70 ? 33 : 29) + (ascii ? 2 : 0)
```

**Tests**

<details>
<summary>Scenario: a label 15 long from column 16 pushes the spine from column 29 to column 32</summary>

```gherkin
@test @proved @spotSpinePushedByLabels
Scenario: a label 15 long from column 16 pushes the spine from column 29 to column 32
  Given the spine's column for the width is 29
  And   the labels start at column 16 and are 15 long at most
  And   the boxes are 8 wide on each side at most
  When  spineColumn places the spine
  Then  it returns 32
```

</details>

<details>
<summary>Scenario: at 84 columns the spine stands at column 33</summary>

```gherkin
@test @proved @spotSpineBandAt84
Scenario: at 84 columns the spine stands at column 33
  Given a width of 84 columns in Unicode
  When  spineBand gives the spine's column for the width
  Then  it returns 33
```

</details>

<details>
<summary>Scenario: below 70 columns the ASCII spine stands at column 31</summary>

```gherkin
@test @proved @spotSpineBandAt64Ascii
Scenario: below 70 columns the ASCII spine stands at column 31
  Given a width of 64 columns in ASCII
  When  spineBand gives the spine's column for the width
  Then  it returns 31
```

</details>

<details>
<summary>Scenario: the spine stays at its column for the width, 33, when the labels and boxes need less</summary>

```gherkin
@test @proved @spotSpineStaysAtBand
Scenario: the spine stays at its column for the width, 33, when the labels and boxes need less
  Given the spine's column for the width is 33
  And   the labels start at column 10 and are 13 long at most
  And   the boxes are 8 wide on each side at most
  When  spineColumn places the spine
  Then  it returns 33
```

</details>

<details>
<summary>Scenario: a box 9 wide on each side pushes the spine from column 15 to column 19, past a short label</summary>

```gherkin
@test @proved @spotSpinePushedByBox
Scenario: a box 9 wide on each side pushes the spine from column 15 to column 19, past a short label
  Given the spine's column for the width is 15
  And   the labels start at column 10 and are 3 long at most
  And   the boxes are 9 wide on each side at most
  When  spineColumn places the spine
  Then  it returns 19
```

</details>

<details>
<summary>Scenario: the spine can't ignore the box</summary>

```gherkin
@test @refuted @refuteSpinePushedByBox
Scenario: the spine can't ignore the box
  Given the spine's column for the width is 15, and a box 9 wide on each side from labels at column 10
  When  a test claims spineColumn returns 15
  Then  LemmaScript refuses that claim
```

</details>

<details>
<summary>Scenario: the spine can't ignore the labels</summary>

```gherkin
@test @refuted @refuteSpinePushedByLabels
Scenario: the spine can't ignore the labels
  Given the spine's column for the width is 29, and a label 15 long starts at column 16
  When  a test claims spineColumn returns 29
  Then  LemmaScript refuses that claim
```

</details>

</details>

## 7. [`boxLeft`](https://github.com/githubnext/pdd-kit/blob/8c58974a1f6ee5e755383d09bcb7b2e5f66190c9/packages/core/src/progress/flow-rules.ts#L79-L87)

- **Description:** Gives the column a box starts at: centred on the spine, and never left of the labels' column.

### Formal Spec

<details>
<summary>Formal spec</summary>

[`flow-rules.ts:79-85`](https://github.com/githubnext/pdd-kit/blob/8c58974a1f6ee5e755383d09bcb7b2e5f66190c9/packages/core/src/progress/flow-rules.ts#L79-L85)

```typescript
export function boxLeft(axis: number, len: number, half: number, free: number): number {
  //@ requires 2 * half <= len && len <= 2 * half + 1
  // No two labels or lines overlap
  //@ ensures \result >= free
  // Note: each box is centred on the spine when there is room: half its length, rounded down, lies left of the spine.
  //@ ensures 2 * (axis - \result) <= len
  //@ ensures \result === free || len <= 2 * (axis - \result) + 1
```

</details>

### Invariants

<details>
<summary>No two labels or lines overlap</summary>

```mermaid
flowchart LR
    subgraph Odd["[ ✓ contracts ], 15 long"]
        o["starts at 22: 7 columns left of the spine at 29"]
    end
    subgraph Even["[ ✓ code+proof ], 16 long"]
        e["starts at 21: 8 columns left of the spine at 29"]
    end
```

**Caption:** Half of each box's length, rounded down, lies left of the spine. Neither box starts left of column 10, where the labels start.

**Formal spec**

[`flow-rules.ts:79-85`](https://github.com/githubnext/pdd-kit/blob/8c58974a1f6ee5e755383d09bcb7b2e5f66190c9/packages/core/src/progress/flow-rules.ts#L79-L85)

```typescript
export function boxLeft(axis: number, len: number, half: number, free: number): number {
  //@ requires 2 * half <= len && len <= 2 * half + 1
  // No two labels or lines overlap
  //@ ensures \result >= free
  // Note: each box is centred on the spine when there is room: half its length, rounded down, lies left of the spine.
  //@ ensures 2 * (axis - \result) <= len
  //@ ensures \result === free || len <= 2 * (axis - \result) + 1
```

[`flow-rules.ts:27-32`](https://github.com/githubnext/pdd-kit/blob/8c58974a1f6ee5e755383d09bcb7b2e5f66190c9/packages/core/src/progress/flow-rules.ts#L27-L32)

```typescript
//@ pure
export function halfOf(len: number): number {
  //@ type len nat
  //@ decreases len
  // Note: half of the length, rounded down.
  //@ ensures 2 * \result <= len && len <= 2 * \result + 1
```

**Tests**

<details>
<summary>Scenario: the contracts box, 15 long, starts at column 22 on a spine at column 29</summary>

```gherkin
@test @proved @spotContractsBox
Scenario: the contracts box, 15 long, starts at column 22 on a spine at column 29
  Given a spine at column 29 and labels from column 10
  And   a box 15 long, whose half is 7
  When  boxLeft places the box
  Then  it returns 22
```

</details>

<details>
<summary>Scenario: the code+proof box, 16 long, starts at column 21 on a spine at column 29, its middle on the spine</summary>

```gherkin
@test @proved @spotEvenBox
Scenario: the code+proof box, 16 long, starts at column 21 on a spine at column 29, its middle on the spine
  Given a spine at column 29 and labels from column 10
  And   a box 16 long, whose half is 8
  When  boxLeft places the box
  Then  it returns 21
```

</details>

<details>
<summary>Scenario: a box 16 long on a spine at column 20 starts at column 14, the labels' column, not left of it</summary>

```gherkin
@test @proved @spotBoxClampedAtFree
Scenario: a box 16 long on a spine at column 20 starts at column 14, the labels' column, not left of it
  Given a spine at column 20 and labels from column 14
  And   a box 16 long, whose half is 8
  When  boxLeft places the box
  Then  it returns 14
```

</details>

<details>
<summary>Scenario: half of a box 15 long, rounded down, is 7</summary>

```gherkin
@test @proved @spotHalfOfOdd
Scenario: half of a box 15 long, rounded down, is 7
  Given a box 15 long
  When  halfOf halves its length
  Then  it returns 7
```

</details>

<details>
<summary>Scenario: a box can't start at the spine</summary>

```gherkin
@test @refuted @refuteContractsBox
Scenario: a box can't start at the spine
  Given a spine at column 29 and a box 15 long
  When  a test claims boxLeft returns 29
  Then  LemmaScript refuses that claim
```

</details>

<details>
<summary>Scenario: a box of even length can't start a column right of centre</summary>

```gherkin
@test @refuted @refuteEvenBox
Scenario: a box of even length can't start a column right of centre
  Given a spine at column 29 and a box 16 long
  When  a test claims boxLeft returns 22
  Then  LemmaScript refuses that claim
```

</details>

<details>
<summary>Scenario: a box can't start left of the labels' column</summary>

```gherkin
@test @refuted @refuteBoxClampedAtFree
Scenario: a box can't start left of the labels' column
  Given a spine at column 20, labels from column 14 and a box 16 long
  When  a test claims boxLeft returns 12
  Then  LemmaScript refuses that claim
```

</details>

</details>

## 8. [`arrowLength`](https://github.com/githubnext/pdd-kit/blob/8c58974a1f6ee5e755383d09bcb7b2e5f66190c9/packages/core/src/progress/flow-rules.ts#L90-L96)

- **Description:** Gives how many line characters the arrow from a return line into its box has.

### Formal Spec

<details>
<summary>Formal spec</summary>

[`flow-rules.ts:90-94`](https://github.com/githubnext/pdd-kit/blob/8c58974a1f6ee5e755383d09bcb7b2e5f66190c9/packages/core/src/progress/flow-rules.ts#L90-L94)

```typescript
export function arrowLength(rail: number, left: number): number {
  //@ requires left >= rail + 2
  // Each return line ends at the box its jumps went back to
  //@ ensures rail + 1 + \result + 1 === left
  //@ ensures \result >= 0
```

</details>

### Invariants

<details>
<summary>Each return line ends at the box its jumps went back to</summary>

```mermaid
flowchart LR
    rail["return line's corner at 8"] -- "12 line characters" --> head["arrowhead at 21"] --> box["[ ✓ contracts ] from 22"]
```

**Caption:** The corner at column 8, 12 line characters and the arrowhead fill columns 8 to 21. The arrow meets the box at column 22.

**Formal spec**

[`flow-rules.ts:90-94`](https://github.com/githubnext/pdd-kit/blob/8c58974a1f6ee5e755383d09bcb7b2e5f66190c9/packages/core/src/progress/flow-rules.ts#L90-L94)

```typescript
export function arrowLength(rail: number, left: number): number {
  //@ requires left >= rail + 2
  // Each return line ends at the box its jumps went back to
  //@ ensures rail + 1 + \result + 1 === left
  //@ ensures \result >= 0
```

**Tests**

<details>
<summary>Scenario: the arrow from the return line at column 8 into a box at column 22 has 12 line characters</summary>

```gherkin
@test @proved @spotArrowIntoContracts
Scenario: the arrow from the return line at column 8 into a box at column 22 has 12 line characters
  Given a return line at column 8 and a box that starts at column 22
  When  arrowLength counts the arrow's line
  Then  it returns 12
```

</details>

<details>
<summary>Scenario: the arrow can't stop short of the box</summary>

```gherkin
@test @refuted @refuteArrowIntoContracts
Scenario: the arrow can't stop short of the box
  Given a return line at column 8 and a box at column 22
  When  a test claims arrowLength returns 11
  Then  LemmaScript refuses that claim
```

</details>

</details>

## 9. [`jumpFill`](https://github.com/githubnext/pdd-kit/blob/8c58974a1f6ee5e755383d09bcb7b2e5f66190c9/packages/core/src/progress/flow-rules.ts#L99-L105)

- **Description:** Gives how many line characters follow a jump's label before its line meets the spine.

### Formal Spec

<details>
<summary>Formal spec</summary>

[`flow-rules.ts:99-103`](https://github.com/githubnext/pdd-kit/blob/8c58974a1f6ee5e755383d09bcb7b2e5f66190c9/packages/core/src/progress/flow-rules.ts#L99-L103)

```typescript
export function jumpFill(axis: number, free: number, labelLen: number): number {
  //@ requires axis >= free + labelLen + 1
  // No two labels or lines overlap
  //@ ensures free + labelLen + \result === axis
  //@ ensures \result >= 1
```

</details>

### Invariants

<details>
<summary>No two labels or lines overlap</summary>

```mermaid
flowchart LR
    label["label ' no: ↩ 14:02 ' from 10"] --> fill["line characters up to the spine"] --> spine["the spine at 29"]
```

**Caption:** A jump's label starts at the labels' column. The line after it has at least one line character and meets the spine past the label.

**Formal spec**

[`flow-rules.ts:99-103`](https://github.com/githubnext/pdd-kit/blob/8c58974a1f6ee5e755383d09bcb7b2e5f66190c9/packages/core/src/progress/flow-rules.ts#L99-L103)

```typescript
export function jumpFill(axis: number, free: number, labelLen: number): number {
  //@ requires axis >= free + labelLen + 1
  // No two labels or lines overlap
  //@ ensures free + labelLen + \result === axis
  //@ ensures \result >= 1
```

**Tests**

<details>
<summary>Scenario: the jump label " no: ↩ 14:02 ", 13 long from column 10, leaves 6 line characters before the spine at 29</summary>

```gherkin
@test @proved @spotJumpFillAt64
Scenario: the jump label " no: ↩ 14:02 ", 13 long from column 10, leaves 6 line characters before the spine at 29
  Given a spine at column 29
  And   a jump label 13 long from column 10
  When  jumpFill counts the line after the label
  Then  it returns 6
```

</details>

<details>
<summary>Scenario: state A at 64 columns draws the flow chart the design shows</summary>

```gherkin
@unit @passed
Scenario: state A at 64 columns draws the flow chart the design shows
  Given the design's state A: the reviewers sent the contracts back at 14:02
  When  flowRows draws it at 64 columns
  Then  the drawing equals the design's, with the row "└─ no: ↩ 14:02 ──────┤" meeting the spine
```

</details>

</details>

## 10. [`armColumn`](https://github.com/githubnext/pdd-kit/blob/8c58974a1f6ee5e755383d09bcb7b2e5f66190c9/packages/core/src/progress/flow-rules.ts#L108-L117)

- **Description:** Places the security loop's arm right of the security box and of its repair label.

### Formal Spec

<details>
<summary>Formal spec</summary>

[`flow-rules.ts:108-113`](https://github.com/githubnext/pdd-kit/blob/8c58974a1f6ee5e755383d09bcb7b2e5f66190c9/packages/core/src/progress/flow-rules.ts#L108-L113)

```typescript
export function armColumn(axis: number, right: number, repairLen: number): number {
  // No two labels or lines overlap
  //@ ensures \result >= right + 3
  //@ ensures \result >= axis + repairLen + 3
  // Note: the arm is as close as both allow.
  //@ ensures \result === right + 3 || \result === axis + repairLen + 3
```

</details>

### Invariants

<details>
<summary>No two labels or lines overlap</summary>

```mermaid
flowchart LR
    q["< ○ security? > ends before 41"] --> arm{"which needs more room?"}
    arm -- "the repair label, 11 long, from the spine at 33" --> a47["the arm at 47"]
    arm -- "the box, when the label is 7 long" --> a44["the arm at 44"]
```

**Caption:** The arm stands three columns past the box or past the repair label, whichever ends further right.

**Formal spec**

[`flow-rules.ts:108-113`](https://github.com/githubnext/pdd-kit/blob/8c58974a1f6ee5e755383d09bcb7b2e5f66190c9/packages/core/src/progress/flow-rules.ts#L108-L113)

```typescript
export function armColumn(axis: number, right: number, repairLen: number): number {
  // No two labels or lines overlap
  //@ ensures \result >= right + 3
  //@ ensures \result >= axis + repairLen + 3
  // Note: the arm is as close as both allow.
  //@ ensures \result === right + 3 || \result === axis + repairLen + 3
```

**Tests**

<details>
<summary>Scenario: the security loop's arm stands at column 47 when its label is 11 long on a spine at column 33</summary>

```gherkin
@test @proved @spotRepairArm
Scenario: the security loop's arm stands at column 47 when its label is 11 long on a spine at column 33
  Given a spine at column 33 and a security box that ends before column 41
  And   a repair label 11 long
  When  armColumn places the arm
  Then  it returns 47
```

</details>

<details>
<summary>Scenario: the security loop's arm stands three columns past a box ending before column 41, when its label needs less</summary>

```gherkin
@test @proved @spotArmClearsBox
Scenario: the security loop's arm stands three columns past a box ending before column 41, when its label needs less
  Given a spine at column 33 and a security box that ends before column 41
  And   a repair label 7 long
  When  armColumn places the arm
  Then  it returns 44
```

</details>

<details>
<summary>Scenario: the arm can't ignore the repair label</summary>

```gherkin
@test @refuted @refuteRepairArm
Scenario: the arm can't ignore the repair label
  Given a spine at column 33, a box that ends before column 41 and a repair label 11 long
  When  a test claims armColumn returns 44
  Then  LemmaScript refuses that claim
```

</details>

</details>

## 11. [`stopsBeside`](https://github.com/githubnext/pdd-kit/blob/8c58974a1f6ee5e755383d09bcb7b2e5f66190c9/packages/core/src/progress/flow-rules.ts#L124-L130)

- **Description:** Says whether blocked and failed stand side by side, which needs 70 columns and room left of the spine in both styles.

### Formal Spec

<details>
<summary>Formal spec</summary>

[`flow-rules.ts:124-128`](https://github.com/githubnext/pdd-kit/blob/8c58974a1f6ee5e755383d09bcb7b2e5f66190c9/packages/core/src/progress/flow-rules.ts#L124-L128)

```typescript
export function stopsBeside(width: number, axis: number, free: number, leftLen: number, asciiAxis: number, asciiFree: number, asciiLeftLen: number): boolean {
  // No two labels or lines overlap
  //@ ensures \result ==> axis - leftLen >= free + 1 && asciiAxis - asciiLeftLen >= asciiFree + 1
  // The ASCII style changes only the symbols
  //@ ensures \result <==> (width >= 70 && axis - leftLen >= free + 1 && asciiAxis - asciiLeftLen >= asciiFree + 1)
```

</details>

### Invariants

<details>
<summary>No two labels or lines overlap</summary>

```mermaid
flowchart LR
    left["blocked · stop ◀┄┄┄"] --> spine["┼ on the spine"] --> right["┄┄┄▶ failed · stop"]
    labels["the labels' column"] -. "left of the blocked stop" .-> left
```

**Caption:** Side by side, the blocked stop ends at the spine and starts right of the labels' column, in Unicode and in ASCII.

**Formal spec**

[`flow-rules.ts:124-128`](https://github.com/githubnext/pdd-kit/blob/8c58974a1f6ee5e755383d09bcb7b2e5f66190c9/packages/core/src/progress/flow-rules.ts#L124-L128)

```typescript
export function stopsBeside(width: number, axis: number, free: number, leftLen: number, asciiAxis: number, asciiFree: number, asciiLeftLen: number): boolean {
  // No two labels or lines overlap
  //@ ensures \result ==> axis - leftLen >= free + 1 && asciiAxis - asciiLeftLen >= asciiFree + 1
  //@ ensures \result <==> (width >= 70 && axis - leftLen >= free + 1 && asciiAxis - asciiLeftLen >= asciiFree + 1)
```

**Tests**

<details>
<summary>Scenario: at 84 columns, blocked and failed stand one under the other when the left stop would reach the return lines</summary>

```gherkin
@test @proved @spotStopsClearTheRails
Scenario: at 84 columns, blocked and failed stand one under the other when the left stop would reach the return lines
  Given a width of 84 columns
  And   a spine at column 30, labels from column 13 and a blocked stop 18 long
  And   in ASCII, a spine at column 32, labels from column 15 and a stop 19 long
  When  stopsBeside decides
  Then  it returns false
```

</details>

<details>
<summary>Scenario: the stops can't stand side by side over the return lines</summary>

```gherkin
@test @refuted @refuteStopsClearTheRails
Scenario: the stops can't stand side by side over the return lines
  Given a width of 84 columns, and a blocked stop that would reach the labels' column
  When  a test claims stopsBeside returns true
  Then  LemmaScript refuses that claim
```

</details>

<details>
<summary>Scenario: state B at 84 columns draws the flow chart the design shows</summary>

```gherkin
@unit @passed
Scenario: state B at 84 columns draws the flow chart the design shows
  Given the design's state B: security testing sent the run back to the contracts at 16:40
  When  flowRows draws it at 84 columns
  Then  the drawing equals the design's, with "blocked · stop ◀┄┄┄┼┄┄┄▶ failed · stop" on one row
```

</details>

</details>

<details>
<summary>The ASCII style changes only the symbols</summary>

```mermaid
flowchart LR
    w{"70 columns or more?"}
    w -- no --> stacked["one under the other, in both styles"]
    w -- yes --> room{"room left of the spine in Unicode and in ASCII?"}
    room -- yes --> beside["side by side, in both styles"]
    room -- no --> stacked
```

**Caption:** The choice reads both styles' columns, so a chart never stands its stops side by side in one style and stacked in the other.

**Formal spec**

[`flow-rules.ts:124-128`](https://github.com/githubnext/pdd-kit/blob/8c58974a1f6ee5e755383d09bcb7b2e5f66190c9/packages/core/src/progress/flow-rules.ts#L124-L128)

```typescript
export function stopsBeside(width: number, axis: number, free: number, leftLen: number, asciiAxis: number, asciiFree: number, asciiLeftLen: number): boolean {
  //@ ensures \result ==> axis - leftLen >= free + 1 && asciiAxis - asciiLeftLen >= asciiFree + 1
  // The ASCII style changes only the symbols
  //@ ensures \result <==> (width >= 70 && axis - leftLen >= free + 1 && asciiAxis - asciiLeftLen >= asciiFree + 1)
```

**Tests**

<details>
<summary>Scenario: at 69 columns, blocked and failed stand one under the other</summary>

```gherkin
@test @proved @spotStopsStackedAt69
Scenario: at 69 columns, blocked and failed stand one under the other
  Given a width of 69 columns, with room left of the spine in both styles
  When  stopsBeside decides
  Then  it returns false
```

</details>

<details>
<summary>Scenario: at 70 columns, blocked and failed stand side by side when they clear the return lines in both styles</summary>

```gherkin
@test @proved @spotStopsBesideAt70
Scenario: at 70 columns, blocked and failed stand side by side when they clear the return lines in both styles
  Given a width of 70 columns, with room left of the spine in both styles
  When  stopsBeside decides
  Then  it returns true
```

</details>

<details>
<summary>Scenario: the stops can't stay one under the other when they fit side by side</summary>

```gherkin
@test @refuted @refuteStopsBesideAt70
Scenario: the stops can't stay one under the other when they fit side by side
  Given a width of 70 columns, with room left of the spine in both styles
  When  a test claims stopsBeside returns false
  Then  LemmaScript refuses that claim
```

</details>

<details>
<summary>Scenario: at every width the ASCII chart has the rows of the Unicode chart, with its return lines or its branches alike</summary>

```gherkin
@unit @passed
Scenario: at every width the ASCII chart has the rows of the Unicode chart, with its return lines or its branches alike
  Given the design's states A and B, a run with jumps into four boxes and a run with five jumps
  When  flowRows draws each at every width from 1 to 120 columns, in Unicode and in ASCII
  Then  both styles draw the same number of rows
  And   both keep their return lines, or both list branches
  And   from 40 columns, each row is blank in one style exactly when it is blank in the other
```

</details>

</details>

## 12. [`wideFits`](https://github.com/githubnext/pdd-kit/blob/8c58974a1f6ee5e755383d09bcb7b2e5f66190c9/packages/core/src/progress/flow-rules.ts#L136-L164)

- **Description:** Says whether the chart keeps its return lines: only from 57 columns, and only when every row fits in both styles.

### Formal Spec

<details>
<summary>Formal spec</summary>

[`flow-rules.ts:136-145`](https://github.com/githubnext/pdd-kit/blob/8c58974a1f6ee5e755383d09bcb7b2e5f66190c9/packages/core/src/progress/flow-rules.ts#L136-L145)

```typescript
export function wideFits(width: number, lengths: number[], asciiLengths: number[]): boolean {
  //@ type k nat
  //@ type a nat
  // No row is wider than the width
  //@ ensures \result ==> forall(j: nat, j < lengths.length ==> lengths[j] <= width)
  // The ASCII style changes only the symbols
  //@ ensures \result ==> forall(j: nat, j < asciiLengths.length ==> asciiLengths[j] <= width)
  // Note: the return lines need 57 columns, and are kept whenever every row fits in both styles.
  //@ ensures \result ==> width >= 57
  //@ ensures (width >= 57 && forall(j: nat, j < lengths.length ==> lengths[j] <= width) && forall(j: nat, j < asciiLengths.length ==> asciiLengths[j] <= width)) ==> \result
```

</details>

### Invariants

<details>
<summary>No row is wider than the width</summary>

```mermaid
flowchart LR
    w{"57 columns or more?"}
    w -- no --> br["branches"]
    w -- yes --> rows{"every row fits, Unicode and ASCII?"}
    rows -- yes --> keep["return lines"]
    rows -- no --> br
```

**Caption:** At 56 columns the chart lists each jump as a branch, even when every row would fit.

**Formal spec**

[`flow-rules.ts:136-145`](https://github.com/githubnext/pdd-kit/blob/8c58974a1f6ee5e755383d09bcb7b2e5f66190c9/packages/core/src/progress/flow-rules.ts#L136-L145)

```typescript
export function wideFits(width: number, lengths: number[], asciiLengths: number[]): boolean {
  //@ type k nat
  //@ type a nat
  // No row is wider than the width
  //@ ensures \result ==> forall(j: nat, j < lengths.length ==> lengths[j] <= width)
  //@ ensures \result ==> forall(j: nat, j < asciiLengths.length ==> asciiLengths[j] <= width)
  // Note: the return lines need 57 columns, and are kept whenever every row fits in both styles.
  //@ ensures \result ==> width >= 57
  //@ ensures (width >= 57 && forall(j: nat, j < lengths.length ==> lengths[j] <= width) && forall(j: nat, j < asciiLengths.length ==> asciiLengths[j] <= width)) ==> \result
```

**Tests**

<details>
<summary>Scenario: at 80 columns, a row 81 long makes the chart list each jump as a branch</summary>

```gherkin
@test @proved @spotWideRowTooLong
Scenario: at 80 columns, a row 81 long makes the chart list each jump as a branch
  Given a width of 80 columns
  And   rows 56 and 81 long in Unicode, and 56 and 80 long in ASCII
  When  wideFits decides
  Then  it returns false
```

</details>

<details>
<summary>Scenario: the chart can't keep its return lines with a row too long</summary>

```gherkin
@test @refuted @refuteWideRowTooLong
Scenario: the chart can't keep its return lines with a row too long
  Given a width of 80 columns, and a Unicode row 81 long
  When  a test claims wideFits returns true
  Then  LemmaScript refuses that claim
```

</details>

<details>
<summary>Scenario: at 56 columns, the chart lists each jump as a branch, even when its rows would fit</summary>

```gherkin
@test @proved @spotBranchesAt56
Scenario: at 56 columns, the chart lists each jump as a branch, even when its rows would fit
  Given a width of 56 columns
  And   rows 56 and 40 long in Unicode, and 56 and 42 long in ASCII
  When  wideFits decides
  Then  it returns false
```

</details>

<details>
<summary>Scenario: no row is wider than the width, at every width from 1 to 120, in Unicode and ASCII</summary>

```gherkin
@unit @passed
Scenario: no row is wider than the width, at every width from 1 to 120, in Unicode and ASCII
  Given the design's states A and B, a run with jumps into four boxes and a run with five jumps
  When  flowRows draws each at every width from 1 to 120 columns, in Unicode and in ASCII
  Then  no row is longer than its width
  And   every ASCII row holds only printable ASCII characters
```

</details>

</details>

<details>
<summary>The ASCII style changes only the symbols</summary>

```mermaid
flowchart LR
    u["Unicode rows 56 and 57 long"] --> d{"every row at most 57?"}
    a["ASCII rows 58 and 57 long"] --> d
    d -- "no: an ASCII row is 58" --> br["both styles list branches"]
```

**Caption:** At 57 columns one ASCII row is 58 long, so both styles list each jump as a branch.

**Formal spec**

[`flow-rules.ts:136-145`](https://github.com/githubnext/pdd-kit/blob/8c58974a1f6ee5e755383d09bcb7b2e5f66190c9/packages/core/src/progress/flow-rules.ts#L136-L145)

```typescript
export function wideFits(width: number, lengths: number[], asciiLengths: number[]): boolean {
  //@ type k nat
  //@ type a nat
  //@ ensures \result ==> forall(j: nat, j < lengths.length ==> lengths[j] <= width)
  // The ASCII style changes only the symbols
  //@ ensures \result ==> forall(j: nat, j < asciiLengths.length ==> asciiLengths[j] <= width)
  // Note: the return lines need 57 columns, and are kept whenever every row fits in both styles.
  //@ ensures \result ==> width >= 57
  //@ ensures (width >= 57 && forall(j: nat, j < lengths.length ==> lengths[j] <= width) && forall(j: nat, j < asciiLengths.length ==> asciiLengths[j] <= width)) ==> \result
```

**Tests**

<details>
<summary>Scenario: at 57 columns, a row 58 long in ASCII makes both styles list each jump as a branch</summary>

```gherkin
@test @proved @spotAsciiRowDecidesAt57
Scenario: at 57 columns, a row 58 long in ASCII makes both styles list each jump as a branch
  Given a width of 57 columns
  And   rows 56 and 57 long in Unicode, and 58 and 57 long in ASCII
  When  wideFits decides
  Then  it returns false
```

</details>

<details>
<summary>Scenario: the Unicode rows alone can't decide the layout</summary>

```gherkin
@test @refuted @refuteAsciiRowDecidesAt57
Scenario: the Unicode rows alone can't decide the layout
  Given a width of 57 columns, and one ASCII row 58 long
  When  a test claims wideFits returns true
  Then  LemmaScript refuses that claim
```

</details>

<details>
<summary>Scenario: at 57 columns, the chart keeps its return lines when every row fits in both styles</summary>

```gherkin
@test @proved @spotReturnLinesAt57
Scenario: at 57 columns, the chart keeps its return lines when every row fits in both styles
  Given a width of 57 columns
  And   rows 56 and 57 long in Unicode, and 57 and 40 long in ASCII
  When  wideFits decides
  Then  it returns true
```

</details>

<details>
<summary>Scenario: the return lines can't need more than 57 columns</summary>

```gherkin
@test @refuted @refuteReturnLinesAt57
Scenario: the return lines can't need more than 57 columns
  Given a width of 57 columns, and every row 57 long or less in both styles
  When  a test claims wideFits returns false
  Then  LemmaScript refuses that claim
```

</details>

</details>

## 13. [`shapeIndex`](https://github.com/githubnext/pdd-kit/blob/8c58974a1f6ee5e755383d09bcb7b2e5f66190c9/packages/core/src/progress/flow-rules.ts#L172-L199)

- **Description:** Picks the shape a row of the narrow chart takes: the fullest that fits in both styles, else the barest.

### Formal Spec

<details>
<summary>Formal spec</summary>

[`flow-rules.ts:172-182`](https://github.com/githubnext/pdd-kit/blob/8c58974a1f6ee5e755383d09bcb7b2e5f66190c9/packages/core/src/progress/flow-rules.ts#L172-L182)

```typescript
export function shapeIndex(width: number, lengths: number[], asciiLengths: number[]): number {
  //@ requires lengths.length >= 1 && asciiLengths.length === lengths.length
  //@ type k nat
  //@ type at nat
  // No row is wider than the width
  //@ ensures \result >= 0 && \result < lengths.length
  //@ ensures \result + 1 === lengths.length || (\result < lengths.length && lengths[\result] <= width && asciiLengths[\result] <= width)
  // The ASCII style changes only the symbols
  //@ ensures forall(j: nat, j < \result ==> j < lengths.length && (lengths[j] > width || asciiLengths[j] > width))
  // Branches to different boxes read differently whenever the width allows it
  //@ ensures forall(j: nat, j < lengths.length && j + 1 === lengths.length && lengths[j] <= width && j < asciiLengths.length && asciiLengths[j] <= width ==> \result < lengths.length && lengths[\result] <= width && asciiLengths[\result] <= width)
```

</details>

### Invariants

<details>
<summary>No row is wider than the width</summary>

```mermaid
flowchart LR
    s0["shape 0: 29, or 31 in ASCII"] -- "too wide" --> s1["shape 1: 23, or 25"] -- "too wide" --> s2["shape 2: 19, or 21"] -- "too wide" --> s3["shape 3: 17, or 18"] -- "too wide" --> s4["shape 4: 15, or 15: fits 16"]
```

**Caption:** At 16 columns a branch tries its shapes, fullest first, and takes the fifth, the first that fits in both styles.

**Formal spec**

[`flow-rules.ts:172-182`](https://github.com/githubnext/pdd-kit/blob/8c58974a1f6ee5e755383d09bcb7b2e5f66190c9/packages/core/src/progress/flow-rules.ts#L172-L182)

```typescript
export function shapeIndex(width: number, lengths: number[], asciiLengths: number[]): number {
  //@ requires lengths.length >= 1 && asciiLengths.length === lengths.length
  //@ type k nat
  //@ type at nat
  // No row is wider than the width
  //@ ensures \result >= 0 && \result < lengths.length
  //@ ensures \result + 1 === lengths.length || (\result < lengths.length && lengths[\result] <= width && asciiLengths[\result] <= width)
  //@ ensures forall(j: nat, j < \result ==> j < lengths.length && (lengths[j] > width || asciiLengths[j] > width))
  //@ ensures forall(j: nat, j < lengths.length && j + 1 === lengths.length && lengths[j] <= width && j < asciiLengths.length && asciiLengths[j] <= width ==> \result < lengths.length && lengths[\result] <= width && asciiLengths[\result] <= width)
```

**Tests**

<details>
<summary>Scenario: at 16 columns a branch takes its fifth shape, the first that fits in both styles</summary>

```gherkin
@test @proved @spotBranchShapeAt16
Scenario: at 16 columns a branch takes its fifth shape, the first that fits in both styles
  Given a width of 16 columns
  And   shapes 29, 23, 19, 17 and 15 long in Unicode, and 31, 25, 21, 18 and 15 long in ASCII
  When  shapeIndex picks the shape
  Then  it returns 4
```

</details>

<details>
<summary>Scenario: a branch can't keep a shape too wide</summary>

```gherkin
@test @refuted @refuteBranchShapeAt16
Scenario: a branch can't keep a shape too wide
  Given a width of 16 columns, and a fourth shape 17 long in Unicode and 18 in ASCII
  When  a test claims shapeIndex returns 3
  Then  LemmaScript refuses that claim
```

</details>

<details>
<summary>Scenario: at 2 columns, no shape of a branch fits, so it takes its last and barest, which the row then cuts</summary>

```gherkin
@test @proved @spotBranchFallsBackAt2
Scenario: at 2 columns, no shape of a branch fits, so it takes its last and barest, which the row then cuts
  Given a width of 2 columns
  And   shapes 29, 23, 19, 17, 15, 9 and 3 long in Unicode, and 31, 25, 21, 18, 15, 9 and 3 long in ASCII
  When  shapeIndex picks the shape
  Then  it returns 6
```

</details>

</details>

<details>
<summary>The ASCII style changes only the symbols</summary>

```mermaid
flowchart LR
    u["Unicode lengths"] --> pick["shapeIndex"]
    a["ASCII lengths"] --> pick
    pick --> one["one shape for the row, in both styles"]
```

**Caption:** The rule reads both styles' lengths and takes no style, so a row takes the same shape in Unicode and in ASCII.

**Formal spec**

[`flow-rules.ts:172-182`](https://github.com/githubnext/pdd-kit/blob/8c58974a1f6ee5e755383d09bcb7b2e5f66190c9/packages/core/src/progress/flow-rules.ts#L172-L182)

```typescript
export function shapeIndex(width: number, lengths: number[], asciiLengths: number[]): number {
  //@ requires lengths.length >= 1 && asciiLengths.length === lengths.length
  //@ type k nat
  //@ type at nat
  //@ ensures \result >= 0 && \result < lengths.length
  //@ ensures \result + 1 === lengths.length || (\result < lengths.length && lengths[\result] <= width && asciiLengths[\result] <= width)
  // The ASCII style changes only the symbols
  //@ ensures forall(j: nat, j < \result ==> j < lengths.length && (lengths[j] > width || asciiLengths[j] > width))
  //@ ensures forall(j: nat, j < lengths.length && j + 1 === lengths.length && lengths[j] <= width && j < asciiLengths.length && asciiLengths[j] <= width ==> \result < lengths.length && lengths[\result] <= width && asciiLengths[\result] <= width)
```

**Tests**

<details>
<summary>Scenario: at 16 columns the same run takes the same layout in Unicode and ASCII, each box keeping its mark</summary>

```gherkin
@unit @passed
Scenario: at 16 columns the same run takes the same layout in Unicode and ASCII, each box keeping its mark
  Given a run whose reviewers sent the contracts back five times
  When  flowRows draws it at 16 columns, in Unicode and in ASCII
  Then  each drawing equals the one the test holds for its style
```

</details>

</details>

<details>
<summary>Branches to different boxes read differently whenever the width allows it</summary>

```mermaid
flowchart LR
    w{"width?"}
    w -- "16 or more" --> whole["contracts 15:16 and code+proof 15:16"]
    w -- "9" --> short["con 15:16 and cod 15:16"]
    w -- "3" --> bare["con and cod"]
```

**Caption:** Two branches in the same minute, one to the contracts and one to the code and its proof. Each names its box first, so they differ from 3 columns on.

**Formal spec**

[`flow-rules.ts:172-182`](https://github.com/githubnext/pdd-kit/blob/8c58974a1f6ee5e755383d09bcb7b2e5f66190c9/packages/core/src/progress/flow-rules.ts#L172-L182)

```typescript
export function shapeIndex(width: number, lengths: number[], asciiLengths: number[]): number {
  //@ requires lengths.length >= 1 && asciiLengths.length === lengths.length
  //@ type k nat
  //@ type at nat
  //@ ensures \result >= 0 && \result < lengths.length
  //@ ensures \result + 1 === lengths.length || (\result < lengths.length && lengths[\result] <= width && asciiLengths[\result] <= width)
  //@ ensures forall(j: nat, j < \result ==> j < lengths.length && (lengths[j] > width || asciiLengths[j] > width))
  // Branches to different boxes read differently whenever the width allows it
  //@ ensures forall(j: nat, j < lengths.length && j + 1 === lengths.length && lengths[j] <= width && j < asciiLengths.length && asciiLengths[j] <= width ==> \result < lengths.length && lengths[\result] <= width && asciiLengths[\result] <= width)
```

**Tests**

<details>
<summary>Scenario: at 3 columns a branch takes its barest shape, the name of the box it went back to, whole</summary>

```gherkin
@test @proved @spotBranchNamesItsBoxAt3
Scenario: at 3 columns a branch takes its barest shape, the name of the box it went back to, whole
  Given a width of 3 columns
  And   shapes 29, 23, 19, 17, 15, 9 and 3 long in Unicode, and 31, 25, 21, 18, 15, 9 and 3 long in ASCII
  When  shapeIndex picks the shape
  Then  it returns 6
```

</details>

<details>
<summary>Scenario: a narrow branch can't cut its box's name when the name fits</summary>

```gherkin
@test @refuted @refuteBranchNamesItsBoxAt3
Scenario: a narrow branch can't cut its box's name when the name fits
  Given a width of 3 columns, and a barest shape 3 long in both styles
  When  a test claims shapeIndex returns 5
  Then  LemmaScript refuses that claim
```

</details>

<details>
<summary>Scenario: two moves back in the same minute name their boxes first when the room is tight</summary>

```gherkin
@unit @passed
Scenario: two moves back in the same minute name their boxes first when the room is tight
  Given a run whose security testing sent it back to the contracts and to the code and its proof, both at 15:16
  When  flowRows draws it in Unicode and in ASCII
  Then  at 9 columns the two branches read "con 15:16" and "cod 15:16"
  And   at 16 columns they read "contracts 15:16" and "code+proof 15:16"
  And   at 3 columns they read "con" and "cod"
```

</details>

<details>
<summary>Scenario: branches to different boxes read differently at every width from 3 to 120, in both styles, even in the same minute</summary>

```gherkin
@unit @passed
Scenario: branches to different boxes read differently at every width from 3 to 120, in both styles, even in the same minute
  Given the design's states A and B, a run with jumps into four boxes, a run with five jumps and the same-minute run
  When  flowRows draws each at every width from 3 to 120 columns, in Unicode and in ASCII
  Then  no two branches to different boxes are drawn as the same row
```

</details>

</details>

<details>
<summary>Without colour, a narrow chart still shows which stop a stopped run took</summary>

```mermaid
flowchart LR
    subgraph Blocked["blocked in security, 16 columns"]
        b1["✗ blocked: stop"] --- b2["├ failed: stop"]
    end
    subgraph Failed["failed in security, 16 columns"]
        f1["├ blocked: stop"] --- f2["✗ failed: stop"]
    end
```

**Caption:** At 16 columns the exit a stopped run took leads with the stopped mark, ✗ in Unicode and [!] in ASCII. The two charts differ without colour.

**Tests**

<details>
<summary>Scenario: without colour, a run blocked in security and one that failed there draw different charts at every width, in both styles</summary>

```gherkin
@unit @passed
Scenario: without colour, a run blocked in security and one that failed there draw different charts at every width, in both styles
  Given the same run stopped in security once as blocked and once as failed
  When  flowRows draws each with no colour at every width from 1 to 120, in Unicode and in ASCII
  Then  the two charts differ at every width
  And   at 16 columns the blocked chart reads "✗ blocked: stop" and "├ failed: stop"
  And   in ASCII at 16 columns the failed chart reads "+ blocked: stop" and "[!] failed: stop"
  And   at 44 columns the blocked exit keeps its solid line: "├─ blocked ─▶ stop"
  And   a record with no history, blocked and then failed, also draws two different charts at every width in both styles
```

</details>

</details>

## 14. [`keptChars`](https://github.com/githubnext/pdd-kit/blob/8c58974a1f6ee5e755383d09bcb7b2e5f66190c9/packages/core/src/progress/flow-rules.ts#L205-L216)

- **Description:** Gives how many characters of a row's text a room keeps, leaving room for the ellipsis when it cuts the text.

### Formal Spec

<details>
<summary>Formal spec</summary>

[`flow-rules.ts:205-212`](https://github.com/githubnext/pdd-kit/blob/8c58974a1f6ee5e755383d09bcb7b2e5f66190c9/packages/core/src/progress/flow-rules.ts#L205-L212)

```typescript
export function keptChars(len: number, room: number, ellipsis: number): number {
  //@ requires len >= 0 && room >= 1 && ellipsis >= 1
  // No row is wider than the width
  //@ ensures \result + (len > room && room > ellipsis ? ellipsis : 0) <= room
  // Note: the text is cut only when it doesn't fit, and ends in the ellipsis when there is room for one.
  //@ ensures len <= room ==> \result === len
  //@ ensures len > room && room > ellipsis ==> \result === room - ellipsis
  //@ ensures len > room && room <= ellipsis ==> \result === room
```

</details>

### Invariants

<details>
<summary>No row is wider than the width</summary>

```mermaid
flowchart LR
    t{"text at most as long as the room?"}
    t -- yes --> whole["keeps it whole"]
    t -- no --> e{"room for more than the ellipsis?"}
    e -- yes --> cut["keeps the room less the ellipsis"]
    e -- no --> all["keeps the room, with no ellipsis"]
```

**Caption:** A label 20 long in 10 columns keeps 9 characters and a one-column ellipsis. In one column a row keeps its first character, a step's mark.

**Formal spec**

[`flow-rules.ts:205-212`](https://github.com/githubnext/pdd-kit/blob/8c58974a1f6ee5e755383d09bcb7b2e5f66190c9/packages/core/src/progress/flow-rules.ts#L205-L212)

```typescript
export function keptChars(len: number, room: number, ellipsis: number): number {
  //@ requires len >= 0 && room >= 1 && ellipsis >= 1
  // No row is wider than the width
  //@ ensures \result + (len > room && room > ellipsis ? ellipsis : 0) <= room
  // Note: the text is cut only when it doesn't fit, and ends in the ellipsis when there is room for one.
  //@ ensures len <= room ==> \result === len
  //@ ensures len > room && room > ellipsis ==> \result === room - ellipsis
  //@ ensures len > room && room <= ellipsis ==> \result === room
```

**Tests**

<details>
<summary>Scenario: a label 20 long in 10 columns keeps 9 characters and its ellipsis</summary>

```gherkin
@test @proved @spotCutLabel
Scenario: a label 20 long in 10 columns keeps 9 characters and its ellipsis
  Given a text 20 long, a room of 10 columns and an ellipsis 1 long
  When  keptChars counts what is kept
  Then  it returns 9
```

</details>

<details>
<summary>Scenario: a label exactly as long as its room is kept whole</summary>

```gherkin
@test @proved @spotWholeLabel
Scenario: a label exactly as long as its room is kept whole
  Given a text 10 long, a room of 10 columns and an ellipsis 1 long
  When  keptChars counts what is kept
  Then  it returns 10
```

</details>

<details>
<summary>Scenario: in one column a row keeps its first character, a step's mark</summary>

```gherkin
@test @proved @spotMarkAtOneColumn
Scenario: in one column a row keeps its first character, a step's mark
  Given a text 9 long, a room of 1 column and an ellipsis 1 long
  When  keptChars counts what is kept
  Then  it returns 1
```

</details>

<details>
<summary>Scenario: a cut label can't drop its ellipsis</summary>

```gherkin
@test @refuted @refuteCutLabel
Scenario: a cut label can't drop its ellipsis
  Given a text 20 long, a room of 10 columns and an ellipsis 1 long
  When  a test claims keptChars returns 10
  Then  LemmaScript refuses that claim
```

</details>

<details>
<summary>Scenario: a row of one column can't keep nothing</summary>

```gherkin
@test @refuted @refuteMarkAtOneColumn
Scenario: a row of one column can't keep nothing
  Given a text 9 long, a room of 1 column and an ellipsis 1 long
  When  a test claims keptChars returns 0
  Then  LemmaScript refuses that claim
```

</details>

</details>

## 15. [`rowsBefore`](https://github.com/githubnext/pdd-kit/blob/8c58974a1f6ee5e755383d09bcb7b2e5f66190c9/packages/core/src/progress/flow-rules.ts#L219-L229)

- **Description:** Counts the rows that the parts of the first boxes of the chart take.

### Formal Spec

<details>
<summary>Formal spec</summary>

[`flow-rules.ts:219-226`](https://github.com/githubnext/pdd-kit/blob/8c58974a1f6ee5e755383d09bcb7b2e5f66190c9/packages/core/src/progress/flow-rules.ts#L219-L226)

```typescript
//@ pure
export function rowsBefore(heights: number[], n: number): number {
  //@ type n nat
  //@ decreases n
  // Note: no rows come before the first box, and each box's part adds its rows.
  //@ ensures n === 0 ==> \result === 0
  //@ ensures n >= 1 && n <= heights.length ==> \result === rowsBefore(heights, n - 1) + heights[n - 1]
  //@ ensures forall(k: nat, k < heights.length ==> heights[k] >= 1) && n <= heights.length ==> \result >= n
```

</details>

## 16. [`boxRow`](https://github.com/githubnext/pdd-kit/blob/8c58974a1f6ee5e755383d09bcb7b2e5f66190c9/packages/core/src/progress/flow-rules.ts#L232-L251)

- **Description:** Gives the row a box goes on, from the rows that the parts of the chart before it take.

### Formal Spec

<details>
<summary>Formal spec</summary>

[`flow-rules.ts:232-240`](https://github.com/githubnext/pdd-kit/blob/8c58974a1f6ee5e755383d09bcb7b2e5f66190c9/packages/core/src/progress/flow-rules.ts#L232-L240)

```typescript
export function boxRow(heights: number[], i: number, lead: number): number {
  //@ type i nat
  //@ type k nat
  //@ requires forall(j: nat, j < heights.length ==> heights[j] >= 1)
  //@ requires i < heights.length && lead >= 0 && lead < heights[i]
  // Reading top to bottom visits the boxes in milestone order, none dropped or repeated
  //@ ensures rowsBefore(heights, i) <= \result && \result < rowsBefore(heights, i + 1)
  // Note: the row itself.
  //@ ensures \result === rowsBefore(heights, i) + lead
```

</details>

### Invariants

<details>
<summary>Reading top to bottom visits the boxes in milestone order, none dropped or repeated</summary>

```mermaid
flowchart TD
    p0["box 0's part: rows 0 to 2"] --> p1["box 1's part: row 3"] --> p2["box 2's part: rows 4 to 7, the box on row 5"]
```

**Caption:** Parts 3, 1 and 4 rows tall follow one another. Box 2, one row into its part, goes on row 5, inside its own part.

**Formal spec**

[`flow-rules.ts:232-240`](https://github.com/githubnext/pdd-kit/blob/8c58974a1f6ee5e755383d09bcb7b2e5f66190c9/packages/core/src/progress/flow-rules.ts#L232-L240)

```typescript
export function boxRow(heights: number[], i: number, lead: number): number {
  //@ type i nat
  //@ type k nat
  //@ requires forall(j: nat, j < heights.length ==> heights[j] >= 1)
  //@ requires i < heights.length && lead >= 0 && lead < heights[i]
  // Reading top to bottom visits the boxes in milestone order, none dropped or repeated
  //@ ensures rowsBefore(heights, i) <= \result && \result < rowsBefore(heights, i + 1)
  // Note: the row itself.
  //@ ensures \result === rowsBefore(heights, i) + lead
```

[`flow-rules.ts:219-229`](https://github.com/githubnext/pdd-kit/blob/8c58974a1f6ee5e755383d09bcb7b2e5f66190c9/packages/core/src/progress/flow-rules.ts#L219-L229)

```typescript
//@ pure
export function rowsBefore(heights: number[], n: number): number {
  //@ type n nat
  //@ decreases n
  // Note: no rows come before the first box, and each box's part adds its rows.
  //@ ensures n === 0 ==> \result === 0
  //@ ensures n >= 1 && n <= heights.length ==> \result === rowsBefore(heights, n - 1) + heights[n - 1]
  //@ ensures forall(k: nat, k < heights.length ==> heights[k] >= 1) && n <= heights.length ==> \result >= n
  if (n === 0 || n > heights.length) return 0;
  return rowsBefore(heights, n - 1) + heights[n - 1]!;
}
```

**Tests**

<details>
<summary>Scenario: the third box, a row into its part, is on row 5 when the parts before it take 3 rows and 1</summary>

```gherkin
@test @proved @spotThirdBoxRow
Scenario: the third box, a row into its part, is on row 5 when the parts before it take 3 rows and 1
  Given parts 3, 1 and 4 rows tall
  When  boxRow places box 2, one row into its part
  Then  it returns 5
```

</details>

<details>
<summary>Scenario: the second box, leading its part, is on row 3 when the first box's part takes 3 rows</summary>

```gherkin
@test @proved @spotSecondBoxRow
Scenario: the second box, leading its part, is on row 3 when the first box's part takes 3 rows
  Given parts 3, 1 and 4 rows tall
  When  boxRow places box 1, leading its part
  Then  it returns 3
```

</details>

<details>
<summary>Scenario: a box's row can't ignore its lead</summary>

```gherkin
@test @refuted @refuteThirdBoxRow
Scenario: a box's row can't ignore its lead
  Given parts 3, 1 and 4 rows tall
  When  a test claims boxRow returns 4 for box 2, one row into its part
  Then  LemmaScript refuses that claim
```

</details>

<details>
<summary>Scenario: each item that has a key is drawn exactly once, in the order progressGroups lists them</summary>

```gherkin
@unit @passed
Scenario: each item that has a key is drawn exactly once, in the order progressGroups lists them
  Given the design's states A and B, a run with jumps into four boxes and a run with five jumps
  When  flowRows draws each at every width from 40 to 120 columns, in Unicode and in ASCII
  Then  each box, jump and fold that has a key is drawn exactly once
  And   reading top to bottom, then left to right, meets them in the order progressGroups lists them
```

</details>

</details>

# Glossary

<details>
<summary>Glossary</summary>

Shared vocabulary for humans and agents.

## The chart

**Flow chart**:
The /pdd-graph drawing that shows a plan's eight **milestones** as **boxes** on one vertical **spine**, read top to bottom.
_Avoid_: graph, diagram

**Milestone**:
One of a plan's eight stages, numbered 0 to 7: intent, contracts, reviewers, plan, approval, code+proof, security and ship.
_Avoid_: phase, step

**Box**:
A **milestone** drawn on the **spine**, such as `[ ✓ intent ]`. A milestone that decides something is a question, such as `< ● reviewers? >`.
_Avoid_: node, station

**Spine**:
The vertical line every **box** is centred on. Its column is the **axis**.
_Avoid_: trunk, main line

**axis**:
The column of the **spine**, such as 29.
_Avoid_: centre

**band**:
The **spine**'s column for a width, before the labels or the boxes push it right. It is 29 below 70 columns and 33 from 70, and 2 more in ASCII.
_Avoid_: default column

**spineBand**:
The rule that gives the **band**. `spineBand(84, false)` is 33.
_Avoid_: band rule

**Stage tag**:
A stage's mark and name at the left of its first **box**, such as `● Plan`, or `[>] Plan` in ASCII.
_Avoid_: header, group label

**tagWidth**:
How wide a **stage tag** is at most: 7 columns in Unicode, 9 in ASCII. `tagWidth(true)` is 9.
_Avoid_: tag size

**Jump**:
A move back from one **box** to an earlier one, such as the reviewers sending the contracts back at 14:02.
_Avoid_: move back, regression

**Return line**:
One vertical line left of the **spine** for each **box** that **jumps** went back to. Every jump into that box joins it.
_Avoid_: rail, loop line

**rank**:
A **return line**'s place from the left, from 0. The line into the lowest box jumped back to has rank 0.
_Avoid_: order

**railColumn**:
The column of the **return line** with a given **rank**: `tagWidth + 1 + 2 × rank`. In ASCII, rank 2 stands at column 14.
_Avoid_: rail position

**rails**:
How many **return lines** the chart has, such as 2.
_Avoid_: line count

**free**:
The first column right of the **stage tags** and of every **return line**, where the **jumps**' labels start, such as 12.
_Avoid_: label column

**freeColumn**:
The rule that gives **free**: `tagWidth + 1 + 2 × rails`. With 2 rails in Unicode, it is 12.
_Avoid_: free rule

**labelLen**:
How long the longest **jump** label is, such as 13 for ` no: ↩ 14:02 `.
_Avoid_: label width

**half**:
Half a **box**'s length, rounded down, such as 7 for a box 15 long.
_Avoid_: radius

**halfOf**:
The rule that gives **half**. `halfOf(16)` is 8.
_Avoid_: halve

**len**:
How long a **box** is in columns, such as 15 for `[ ✓ contracts ]`.
_Avoid_: size

**Arrow**:
The line from a **return line**'s corner into the **box** its jumps went back to, ending in `▶`.
_Avoid_: connector

**rail**:
The column of the **return line** an **arrow** starts from, such as 8.
_Avoid_: rank

**left**:
The column a **box** starts at, such as 22.
_Avoid_: x

**Security loop**:
The repair loop right of the security **box**: an arm that runs down from the box and back. Its label counts the repairs, such as ` 2 repairs `.
_Avoid_: retry loop

**right**:
The column right after the security **box** ends, such as 41.
_Avoid_: box end

**repairLen**:
How long the **security loop**'s label is at most, such as 11 for ` 9 repairs `.
_Avoid_: label width

**Stops**:
Security's two dead ends, `blocked · stop` and `failed · stop`. From 70 columns they can stand side by side across the **spine**.
_Avoid_: exits, errors

**leftLen**:
How long the blocked stop left of the **spine** is, such as 19 for `blocked · stop ◀┄┄┄`.
_Avoid_: stop width

**asciiAxis**:
The ASCII chart's **axis**. **asciiFree** and **asciiLeftLen** are its **free** and **leftLen**.
_Avoid_: second axis

**asciiFree**:
The ASCII chart's **free**, such as 12 with one **return line**.
_Avoid_: second free

**asciiLeftLen**:
The ASCII chart's **leftLen**, such as 19.
_Avoid_: second length

**Branch**:
A **jump** listed under its **box** when the chart has no **return lines**, such as `├─ no ─▶ ↩ 14:02 to contracts`.
_Avoid_: stub, fork

**Narrow chart**:
The chart with each **jump** as a **branch**. It applies below 57 columns, or when some row would be too wide in either style.
_Avoid_: compact mode

**Shape**:
One way to write a row of the **narrow chart**, fullest first. A branch goes from `├─ no ─▶ ↩ 12:07 to contracts` down to `contracts 12:07`, `con 12:07` and `con`.
_Avoid_: variant, form

**Shortest distinct name**:
The shortest start of a box's short name that starts no other box's name, such as `con` for the contracts and `cod` for code+proof.
_Avoid_: abbreviation

**lengths**:
How long each row or each **shape** is in Unicode, such as `[56, 40]`. **asciiLengths** holds the same in ASCII.
_Avoid_: widths

**asciiLengths**:
How long each row or each **shape** is in ASCII, such as `[56, 42]`.
_Avoid_: ASCII widths

**room**:
How many columns a row may use, such as 10.
_Avoid_: budget

**Ellipsis**:
The text that ends a cut row: `…` in Unicode, one column, and `...` in ASCII, three columns.
_Avoid_: dots

**ellipsis**:
How long the **Ellipsis** is: 1 in Unicode, 3 in ASCII.
_Avoid_: dots length

**Part**:
The rows one **box** takes in the chart. It holds the box, its notes, its jumps and the line down to the next box, and its stage tag in the **narrow chart**. Each part takes at least 1 row.
_Avoid_: section, block

**heights**:
How many rows each **part** takes, in **milestone** order, such as `[3, 1, 4]`.
_Avoid_: sizes

**rowsBefore**:
How many rows the **parts** of the first `n` **boxes** take. For heights `[3, 1, 4]`, `rowsBefore(heights, 2)` is 4.
_Avoid_: offset

**lead**:
How many rows into its **part** a **box** goes, such as 1 below its **stage tag** in the **narrow chart**.
_Avoid_: offset

**ASCII style**:
The chart drawn with ASCII symbols only, such as `[x]` for done and `+` for a corner, when the terminal has no Unicode.
_Avoid_: plain mode

**Width**:
The columns the chart may use: the panel's inside, which is the terminal's columns less 4, or `--width` when printed. It is at least 1.
_Avoid_: size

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
What every caller must make true, such as `left >= rail + 2`.
_Avoid_: precondition

**//@ pure**:
Marks a function that a contract may call. LemmaScript reads its body as its meaning.
_Avoid_: helper

**//@ type**:
Gives a variable a type in the proof only, such as `nat`. `//@ type len nat` makes `halfOf`'s length a whole number from 0 up.
_Avoid_: cast

**//@ decreases**:
A number that each recursive call or loop pass makes smaller, so the proof knows it ends.
_Avoid_: variant

**nat**:
A whole number from 0 up.
_Avoid_: unsigned

**forall**:
"for every": `forall(r: nat, r < rails ==> ...)` speaks of every **return line**.
_Avoid_: all

**<==>**:
"exactly when": `a <==> b` holds when both are true or both are false.
_Avoid_: iff

**==>**:
"if": `a ==> b` means that when `a` holds, `b` holds too.
_Avoid_: implies arrow

## Relationships

- A **flow chart** has one **box** per **milestone**, eight in all, each in its own **part**, on one **spine**.
- Each **box** that **jumps** went back to has one **return line**, and every jump into it joins that line.
- The chart keeps its **return lines** when **wideFits** allows them, and is the **narrow chart** otherwise, in both styles alike.
- Each row of the **narrow chart** takes one **shape**, picked by **shapeIndex** from both styles' **lengths**.
- flowRows asks the rules for every column, length and choice, and places each **part** at its **boxRow**.

## Flagged ambiguities

- Each title states a promise of the whole chart from the design. Each contract states the one number its rule decides, and flow.ts puts the rules together. For example, "No row is wider than the width" over **wideFits** says only which layout the rule allows. flow.ts cuts each narrow row with **keptChars**, and a test checks every width from 1 to 120.
- "The ASCII style changes only the symbols" means one layout in both styles. Both make the same choice of **return lines** or **branches**, arrange the **stops** alike and give each row the same **shape**. ASCII columns still sit about two further right, because its marks are three wide.
- "No two labels or lines overlap" stands under seven rules. Each states the one distance its rule keeps, such as **railColumn**'s two columns between **return lines**.
- "Branches to different boxes read differently" over **shapeIndex** says only that a row takes a shape that fits whenever its barest shape fits. The barest shape is the **shortest distinct name**, which flow.ts builds, and tests check that branches differ from 3 columns.
- **rowsBefore**'s contract is not read by any proof. It is `//@ pure`, so the proofs use its body.
- A **jump** in the code is a move back in the checklist. This plan says jump, as the code does.

## Trusted Computing Base

**lsc-translation** *(assumed)*:
LemmaScript's translator writes Lean that means what the TypeScript means. Nothing checks this translation. The Node tests run the same tests on the TypeScript. → [`flow-rules.ts:12-251`](https://github.com/githubnext/pdd-kit/blob/8c58974a1f6ee5e755383d09bcb7b2e5f66190c9/packages/core/src/progress/flow-rules.ts#L12-L251)

**Numbers are whole numbers** *(assumed)*:
The proofs read each `number` as a whole number of any size. flow.ts passes whole numbers of columns, lengths and rows, far below 2^53. → [`flow-rules.ts:12-251`](https://github.com/githubnext/pdd-kit/blob/8c58974a1f6ee5e755383d09bcb7b2e5f66190c9/packages/core/src/progress/flow-rules.ts#L12-L251)

**Plain data** *(assumed)*:
The arrays the rules read, **lengths**, **asciiLengths** and **heights**, are plain arrays of their declared types, with no getters, setters or proxies. The JavaScript standard library is unchanged. The checker checks this only inside flow-rules.ts. → [`flow-rules.ts:136-251`](https://github.com/githubnext/pdd-kit/blob/8c58974a1f6ee5e755383d09bcb7b2e5f66190c9/packages/core/src/progress/flow-rules.ts#L136-L251)

**The callers in flow.ts and flow-chart.ts** *(assumed)*:
`flowRows` in flow.ts reads the Plan, Prove and Ship groups into boxes, jumps and the selection, and draws nothing for a width that isn't a safe integer or is below 1, for a ninth milestone, or for groups that aren't a plan the chart can draw. `flowChart` in flow-chart.ts then calls these rules and puts every part in its row, in Unicode and ASCII at once, so the two styles share their parts and differ only in their symbols. flow-chart.ts is tested, not proven: its contracts are kept as `// @` lines that LemmaScript doesn't read, it is in no Lean target, and the trust gate doesn't check it. It checks that each number it hands a proven flow rule or marks.ts is a safe integer before the call, as the class guard LF-3 asks of every caller outside the proofs; the chart's columns and counts always are, so the drawing didn't change. So no proof shows that the drawn rows keep the promises these rules make: each box's mark on its row in its tone, the selection on exactly one row, and no part over another. Tests draw the chart at every width from 1 to 120 in both styles, for every selection, with a regression test for each break the first review found. → [`flow.ts:33-74`](https://github.com/githubnext/pdd-kit/blob/34953601a615c10a1c3400c93c5631fc0905529b/packages/core/src/progress/flow.ts#L33-L74), [`flow.ts:101-107`](https://github.com/githubnext/pdd-kit/blob/34953601a615c10a1c3400c93c5631fc0905529b/packages/core/src/progress/flow.ts#L101-L107), [`flow-chart.ts:2253-2323`](https://github.com/githubnext/pdd-kit/blob/4aac2b35681ac02bd6606a2fe8e3e06e360db86b/packages/core/src/progress/flow-chart.ts#L2253-L2323)

**The callers in render.ts** *(assumed)*:
`progressGroups` builds the items both drawings read. It measures and cuts text in terminal columns through columns.ts's `columnsOf` and `fitColumns`, where a wide character or an emoji takes two. A move back's key is `jump:plan:<slug>:<milestone>:<from step>><to step>@<at>#<n>`, where `n` counts identical moves before it. A fold's key is `fold:plan:<slug>:<milestone>`. Tests check that a title in wide characters keeps its chat cue in both views, and that a different move at the same time never takes over a move's key. → [`render.ts:324-341`](https://github.com/githubnext/pdd-kit/blob/8c58974a1f6ee5e755383d09bcb7b2e5f66190c9/packages/core/src/progress/render.ts#L324-L341), [`render.ts:122-126`](https://github.com/githubnext/pdd-kit/blob/8c58974a1f6ee5e755383d09bcb7b2e5f66190c9/packages/core/src/progress/render.ts#L122-L126), [`columns.ts:26-67`](https://github.com/githubnext/pdd-kit/blob/8c58974a1f6ee5e755383d09bcb7b2e5f66190c9/packages/core/src/progress/columns.ts#L26-L67), [`progress-render.test.ts:498-509`](https://github.com/githubnext/pdd-kit/blob/8c58974a1f6ee5e755383d09bcb7b2e5f66190c9/packages/core/test/progress-render.test.ts#L498-L509), [`progress-render.test.ts:511-521`](https://github.com/githubnext/pdd-kit/blob/8c58974a1f6ee5e755383d09bcb7b2e5f66190c9/packages/core/test/progress-render.test.ts#L511-L521)

</details>
