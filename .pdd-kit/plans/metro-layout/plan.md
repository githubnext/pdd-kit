# Metro map layout Specification

| Author(s) | Tags |
| --- | --- |
| Disa Mhembere | `progress`, `LemmaScript`, `metro map`, `layout`, `graph` |

# Summary

- **What it does:** Decides, on plain numbers, how the metro map of /pdd-graph lays out its stations. It says how many a row holds, which way each row runs and each station's column. It also places the turns, the room each text has, each side track's label and each stub clear of the lines down. Each text reserves the wider of its Unicode and ASCII forms, so ASCII changes only the symbols. metro-map.ts then lays the map out and draws its cells and tones from these rules; it is in its third review, so its contracts may change. LemmaScript checked each rule and each drawing function for every input; metro.ts, which reads the items into the map's values, is tested.
- **Entrypoints:**
  - `perRowChoice`: Gives choice j of how many stations a row holds: 8 down to 1 with 7 skipped, then 0.
  - `stationsPerRow`: Picks how many stations each row of the map holds: the first choice, most first, whose rows fit the width.
  - `rowLength`: Says how many stations the row that starts at a given station holds: a full row, or the stations left.
  - `runsLeft`: Says whether a row of the map runs right to left, which every second row does.
  - `column`: Gives the column of a station in its row, counted the way the row runs.
  - `narrowMap`: Says whether the map is too narrow for its margin and turns, so that every station stands at column 0.
  - `labelRoom`: Gives how many columns a station's label, note or stage tag may use at a width.
  - `stubRoom`: Gives how many columns a stub or a "+N earlier" fold may use at a width.
  - `sharedEnd`: Gives where a text ends for the layout: past the wider of its Unicode and its ASCII form.
  - `clearOfLeg`: Gives where a stub's or a fold's text starts, so it doesn't cover a line that runs down from a move above it.
  - `turnColumn`: Gives the column where the line turns between rows, one column past the widest text of the map.
  - `fitsWidth`: Says whether a map whose line turns at a given column fits the width.
  - `turnAt`: Gives the column of the turn after a row: the right edge after a left-to-right row, else the left edge.
  - `tagShowsCount`: Says whether a stage tag has room to show its count as well as its mark and name.
  - `trackLabelGap`: Picks the gap between stations that holds a side track's label: the middle one.
  - `trackLabelWidth`: Gives how many columns of a side track's label show between its two corners.
  - `trackLabelStart`: Gives the column where a side track's label starts, centred between its corners.
  - `cutKeep`: Gives how many characters of a text a room keeps, leaving a column for the ellipsis when it cuts the text.
  - `shownWidth`: Gives how many columns of a drawn row show at a width.
  - `/pdd-graph`, `show --format graph`, `watch` → `metroMap`: Draws the metro map's cells and tones for the plan's stations, moves back and stage tags, at a width, in Unicode or ASCII.
  - `/pdd-graph`, `show --format graph`, `watch` → `metroLayout`: Lays the map out: how many stations a row holds, each station's row, slot and column, and where every move, tag and line goes.
  - `/pdd-graph`, `show --format graph`, `watch` → `metroDraw`: Turns a laid-out map into the commands that draw it: lines, tracks, stubs, tags, notes, labels and, last, the marks.
  - `/pdd-graph`, `show --format graph`, `watch` → `metroCompose`: Writes the map's commands into rows of cells, each with its tone and owner, at a width and height.
  - `/pdd-graph`, `show --format graph`, `watch` → `reached`: Says whether the line has reached a station, so the line into it is solid.
  - `/pdd-graph`, `show --format graph`, `watch` → `noteTexts`: Gives the notes under a station, in order: the loop's tries, the redone count, the repairs, then may stop.
  - `/pdd-graph`, `show --format graph`, `watch` → `noteTones`: Gives each note's tone: the now tone for a running loop's tries, muted for every other note.
  - `/pdd-graph`, `show --format graph`, `watch` → `turnInto`: Draws the turn from one row's end down into the next row, in its tone.
  - `/pdd-graph`, `show --format graph`, `watch` → `mapTexts`: Gives every text of the map for a width and a style: the labels, the notes, the stage tags and the moves' texts.

# Entrypoints

## 1. [`perRowChoice`](https://github.com/githubnext/pdd-kit/blob/8c58974a1f6ee5e755383d09bcb7b2e5f66190c9/packages/core/src/progress/metro-rules.ts#L20-L33)

- **Description:** Gives choice j of how many stations a row holds: 8 down to 1 with 7 skipped, then 0.

### Formal Spec

<details>
<summary>Formal spec</summary>

[`metro-rules.ts:20-24`](https://github.com/githubnext/pdd-kit/blob/8c58974a1f6ee5e755383d09bcb7b2e5f66190c9/packages/core/src/progress/metro-rules.ts#L20-L24)

```typescript
//@ pure
export function perRowChoice(j: number): number {
  //@ type j nat
  // Note: the choices are 8, 6, 5, 4, 3, 2 and 1, and every index past them is 0, which no row holds.
  //@ ensures \result === (j === 0 ? 8 : (j === 1 ? 6 : (j === 2 ? 5 : (j === 3 ? 4 : (j === 4 ? 3 : (j === 5 ? 2 : (j === 6 ? 1 : 0)))))))
```

</details>

## 2. [`stationsPerRow`](https://github.com/githubnext/pdd-kit/blob/8c58974a1f6ee5e755383d09bcb7b2e5f66190c9/packages/core/src/progress/metro-rules.ts#L40-L65)

- **Description:** Picks how many stations each row of the map holds: the first choice, most first, whose rows fit the width.

### Formal Spec

<details>
<summary>Formal spec</summary>

[`metro-rules.ts:40-46`](https://github.com/githubnext/pdd-kit/blob/8c58974a1f6ee5e755383d09bcb7b2e5f66190c9/packages/core/src/progress/metro-rules.ts#L40-L46)

```typescript
export function stationsPerRow(fits: boolean[]): number {
  //@ type j nat
  //@ type at nat
  // The map puts as many stations on a row as fit
  //@ ensures \result >= 1
  //@ ensures forall(i: nat, i < fits.length && perRowChoice(i) > \result ==> !fits[i])
  //@ ensures \result === 1 || exists(i: nat, i < fits.length && fits[i] && perRowChoice(i) === \result)
```

</details>

### Invariants

<details>
<summary>The map puts as many stations on a row as fit</summary>

```mermaid
flowchart LR
    c8{"8 a row fits?"} -- no --> c6{"6 a row fits?"} -- no --> c5{"5 a row fits?"} -- no --> c4{"4 a row fits?"}
    c8 -- yes --> r8["each row holds 8"]
    c4 -- yes --> r4["each row holds 4"]
    c4 -- "no, and so on down to 1" --> r1["each row holds 1"]
```

**Caption:** The choices are tried most first, and 7 is never one. When 8, 6 and 5 don't fit and 4 does, each row holds 4. A flag past the seventh choice picks nothing, so a row always holds at least 1.

**Formal spec**

[`metro-rules.ts:40-46`](https://github.com/githubnext/pdd-kit/blob/8c58974a1f6ee5e755383d09bcb7b2e5f66190c9/packages/core/src/progress/metro-rules.ts#L40-L46)

```typescript
export function stationsPerRow(fits: boolean[]): number {
  //@ type j nat
  //@ type at nat
  // The map puts as many stations on a row as fit
  //@ ensures \result >= 1
  //@ ensures forall(i: nat, i < fits.length && perRowChoice(i) > \result ==> !fits[i])
  //@ ensures \result === 1 || exists(i: nat, i < fits.length && fits[i] && perRowChoice(i) === \result)
```

[`metro-rules.ts:20-33`](https://github.com/githubnext/pdd-kit/blob/8c58974a1f6ee5e755383d09bcb7b2e5f66190c9/packages/core/src/progress/metro-rules.ts#L20-L33)

```typescript
//@ pure
export function perRowChoice(j: number): number {
  //@ type j nat
  // Note: the choices are 8, 6, 5, 4, 3, 2 and 1, and every index past them is 0, which no row holds.
  //@ ensures \result === (j === 0 ? 8 : (j === 1 ? 6 : (j === 2 ? 5 : (j === 3 ? 4 : (j === 4 ? 3 : (j === 5 ? 2 : (j === 6 ? 1 : 0)))))))
  if (j === 0) return 8;
  if (j === 1) return 6;
  if (j === 2) return 5;
  if (j === 3) return 4;
  if (j === 4) return 3;
  if (j === 5) return 2;
  if (j === 6) return 1;
  return 0;
}
```

**Tests**

<details>
<summary>Scenario: all eight stations share one row when eight fit</summary>

```gherkin
@test @proved @spotEightFit
Scenario: all eight stations share one row when eight fit
  Given the map fits with 8 stations a row, so fits is [true]
  When  stationsPerRow chooses
  Then  it returns 8
```

</details>

<details>
<summary>Scenario: six a row when eight don't fit but six do, since seven is never a choice</summary>

```gherkin
@test @proved @spotSevenSkipped
Scenario: six a row when eight don't fit but six do, since seven is never a choice
  Given the map doesn't fit with 8 a row and fits with 6, so fits is [false, true]
  When  stationsPerRow chooses
  Then  it returns 6
```

</details>

<details>
<summary>Scenario: four a row when only four or fewer fit</summary>

```gherkin
@test @proved @spotFourFit
Scenario: four a row when only four or fewer fit
  Given the map fits with 4 a row and not with 8, 6 or 5, so fits is [false, false, false, true]
  When  stationsPerRow chooses
  Then  it returns 4
```

</details>

<details>
<summary>Scenario: five a row when only five or fewer fit</summary>

```gherkin
@test @proved @spotFiveFit
Scenario: five a row when only five or fewer fit
  Given the map fits with 5 a row and not with 8 or 6, so fits is [false, false, true]
  When  stationsPerRow chooses
  Then  it returns 5
```

</details>

<details>
<summary>Scenario: three a row when only three or fewer fit</summary>

```gherkin
@test @proved @spotThreeFit
Scenario: three a row when only three or fewer fit
  Given the map fits with 3 a row and not with 8, 6, 5 or 4, so fits is [false, false, false, false, true]
  When  stationsPerRow chooses
  Then  it returns 3
```

</details>

<details>
<summary>Scenario: two a row when only two or fewer fit</summary>

```gherkin
@test @proved @spotTwoFit
Scenario: two a row when only two or fewer fit
  Given the map fits with 2 a row and with none of the five choices before it
  When  stationsPerRow chooses
  Then  it returns 2
```

</details>

<details>
<summary>Scenario: one a row when only one fits</summary>

```gherkin
@test @proved @spotOneFits
Scenario: one a row when only one fits
  Given the map fits with 1 a row and with none of the six choices before it
  When  stationsPerRow chooses
  Then  it returns 1
```

</details>

<details>
<summary>Scenario: one station a row when nothing fits</summary>

```gherkin
@test @proved @spotNothingFits
Scenario: one station a row when nothing fits
  Given the map fits with none of the seven choices, so fits holds seven false values
  When  stationsPerRow chooses
  Then  it returns 1
```

</details>

<details>
<summary>Scenario: eight that don't fit can't give seven a row</summary>

```gherkin
@test @refuted @refuteSevenSkipped
Scenario: eight that don't fit can't give seven a row
  Given fits is [false, true]
  When  a test claims stationsPerRow returns 7
  Then  LemmaScript refuses that claim
```

</details>

<details>
<summary>Scenario: the map can't take the fewest stations that fit</summary>

```gherkin
@test @refuted @refuteFourFit
Scenario: the map can't take the fewest stations that fit
  Given fits is [false, false, false, true]
  When  a test claims stationsPerRow returns 1
  Then  LemmaScript refuses that claim
```

</details>

<details>
<summary>Scenario: two a row that fit can't fall back to one</summary>

```gherkin
@test @refuted @refuteTwoFit
Scenario: two a row that fit can't fall back to one
  Given the map fits with 2 a row and with none of the five choices before it
  When  a test claims stationsPerRow returns 1
  Then  LemmaScript refuses that claim
```

</details>

<details>
<summary>Scenario: a flag past the last choice is no choice: with it alone set, each row holds one station</summary>

```gherkin
@test @proved @spotFlagPastTheTable
Scenario: a flag past the last choice is no choice: with it alone set, each row holds one station
  Given fits holds seven false values, then a true one past the last choice
  When  stationsPerRow chooses
  Then  it returns 1
```

</details>

<details>
<summary>Scenario: past the last choice the table holds 0, which no row holds</summary>

```gherkin
@test @proved @spotPastTheTable
Scenario: past the last choice the table holds 0, which no row holds
  Given choice 7, one past the last
  When  perRowChoice gives it
  Then  it returns 0
```

</details>

<details>
<summary>Scenario: a flag past the table can't pick no station</summary>

```gherkin
@test @refuted @refuteFlagPastTheTable
Scenario: a flag past the table can't pick no station
  Given fits holds seven false values, then a true one past the last choice
  When  a test claims stationsPerRow returns 0
  Then  LemmaScript refuses that claim
```

</details>

<details>
<summary>Scenario: past the last choice the table can't hold one station</summary>

```gherkin
@test @refuted @refutePastTheTable
Scenario: past the last choice the table can't hold one station
  Given choice 7, one past the last
  When  a test claims perRowChoice returns 1
  Then  LemmaScript refuses that claim
```

</details>

</details>

## 3. [`rowLength`](https://github.com/githubnext/pdd-kit/blob/8c58974a1f6ee5e755383d09bcb7b2e5f66190c9/packages/core/src/progress/metro-rules.ts#L71-L77)

- **Description:** Says how many stations the row that starts at a given station holds: a full row, or the stations left.

### Formal Spec

<details>
<summary>Formal spec</summary>

[`metro-rules.ts:71-75`](https://github.com/githubnext/pdd-kit/blob/8c58974a1f6ee5e755383d09bcb7b2e5f66190c9/packages/core/src/progress/metro-rules.ts#L71-L75)

```typescript
export function rowLength(start: number, count: number, perRow: number): number {
  // Reading the rows in snake order visits the stations in milestone order, none dropped or repeated
  //@ ensures \result <= perRow
  //@ ensures start + \result <= count
  //@ ensures \result === perRow || start + \result === count
```

</details>

### Invariants

<details>
<summary>Reading the rows in snake order visits the stations in milestone order, none dropped or repeated</summary>

```mermaid
flowchart LR
    r0["row 0: stations 0, 1, 2"] --> r1["row 1: stations 3, 4, 5"] --> r2["row 2: stations 6, 7"]
```

**Caption:** Eight stations, three a row. Each row starts right after the one before it, and the last row holds the 2 stations left.

**Formal spec**

[`metro-rules.ts:71-75`](https://github.com/githubnext/pdd-kit/blob/8c58974a1f6ee5e755383d09bcb7b2e5f66190c9/packages/core/src/progress/metro-rules.ts#L71-L75)

```typescript
export function rowLength(start: number, count: number, perRow: number): number {
  // Reading the rows in snake order visits the stations in milestone order, none dropped or repeated
  //@ ensures \result <= perRow
  //@ ensures start + \result <= count
  //@ ensures \result === perRow || start + \result === count
```

**Tests**

<details>
<summary>Scenario: the first row holds a full row of stations</summary>

```gherkin
@test @proved @spotFullFirstRow
Scenario: the first row holds a full row of stations
  Given 8 stations, 3 a row
  When  rowLength asks how many the row starting at station 0 holds
  Then  it returns 3
```

</details>

<details>
<summary>Scenario: with three a row, the row starting at the seventh of eight stations holds the last two</summary>

```gherkin
@test @proved @spotShortLastRow
Scenario: with three a row, the row starting at the seventh of eight stations holds the last two
  Given 8 stations, 3 a row
  When  rowLength asks how many the row starting at station 6 holds
  Then  it returns 2
```

</details>

<details>
<summary>Scenario: reading the rows in snake order names the stations in milestone order, each once</summary>

```gherkin
@unit @passed
Scenario: reading the rows in snake order names the stations in milestone order, each once
  Given the design's states A and B and a run with a folded move back, in Unicode and ASCII
  When  metroRows draws each at every width from 15 to 120 columns
  Then  reading the label lines in snake order names the eight stations in milestone order, each once
```

</details>

</details>

## 4. [`runsLeft`](https://github.com/githubnext/pdd-kit/blob/8c58974a1f6ee5e755383d09bcb7b2e5f66190c9/packages/core/src/progress/metro-rules.ts#L80-L84)

- **Description:** Says whether a row of the map runs right to left, which every second row does.

### Formal Spec

<details>
<summary>Formal spec</summary>

[`metro-rules.ts:80-82`](https://github.com/githubnext/pdd-kit/blob/8c58974a1f6ee5e755383d09bcb7b2e5f66190c9/packages/core/src/progress/metro-rules.ts#L80-L82)

```typescript
export function runsLeft(row: number): boolean {
  // Rows alternate: the first runs left to right, the next right to left
  //@ ensures \result <==> row % 2 === 1
```

</details>

### Invariants

<details>
<summary>Rows alternate: the first runs left to right, the next right to left</summary>

```mermaid
flowchart TD
    r0["row 0: intent to plan, left to right"] --> r1["row 1: approval to ship, right to left"] --> r2["row 2: left to right again"]
```

**Caption:** Row 0 runs left to right, row 1 right to left, and row 2 left to right, so the line snakes down the map.

**Formal spec**

[`metro-rules.ts:80-82`](https://github.com/githubnext/pdd-kit/blob/8c58974a1f6ee5e755383d09bcb7b2e5f66190c9/packages/core/src/progress/metro-rules.ts#L80-L82)

```typescript
export function runsLeft(row: number): boolean {
  // Rows alternate: the first runs left to right, the next right to left
  //@ ensures \result <==> row % 2 === 1
```

**Tests**

<details>
<summary>Scenario: the first row runs left to right and the second right to left</summary>

```gherkin
@test @proved @spotSecondRowRunsLeft
Scenario: the first row runs left to right and the second right to left
  Given rows 0 and 1
  When  runsLeft is asked about each
  Then  row 0 doesn't run right to left, and row 1 does
```

</details>

</details>

## 5. [`column`](https://github.com/githubnext/pdd-kit/blob/8c58974a1f6ee5e755383d09bcb7b2e5f66190c9/packages/core/src/progress/metro-rules.ts#L90-L94)

- **Description:** Gives the column of a station in its row, counted the way the row runs.

### Formal Spec

<details>
<summary>Formal spec</summary>

[`metro-rules.ts:90-92`](https://github.com/githubnext/pdd-kit/blob/8c58974a1f6ee5e755383d09bcb7b2e5f66190c9/packages/core/src/progress/metro-rules.ts#L90-L92)

```typescript
export function column(slot: number, perRow: number, leftward: boolean): number {
  // Each station's column follows the way its row runs, 12 columns from the next, so no two labels, notes or tags of one row overlap
  //@ ensures \result === (leftward ? 2 + 12 * (perRow - 1 - slot) : 2 + 12 * slot)
```

</details>

### Invariants

<details>
<summary>Each station's column follows the way its row runs, 12 columns from the next, so no two labels, notes or tags of one row overlap</summary>

```mermaid
flowchart LR
    subgraph Right["a left-to-right row of 4"]
        a0["slot 0 at 2"] --> a1["slot 1 at 14"] --> a2["slot 2 at 26"] --> a3["slot 3 at 38"]
    end
    subgraph Left["a right-to-left row of 4"]
        b0["slot 0 at 38"] --> b1["slot 1 at 26"] --> b2["slot 2 at 14"] --> b3["slot 3 at 2"]
    end
```

**Caption:** A row of four stations stands at columns 2, 14, 26 and 38. A right-to-left row reaches them from the right, so its slot 1 stands at column 26.

**Formal spec**

[`metro-rules.ts:90-92`](https://github.com/githubnext/pdd-kit/blob/8c58974a1f6ee5e755383d09bcb7b2e5f66190c9/packages/core/src/progress/metro-rules.ts#L90-L92)

```typescript
export function column(slot: number, perRow: number, leftward: boolean): number {
  // Each station's column follows the way its row runs, 12 columns from the next, so no two labels, notes or tags of one row overlap
  //@ ensures \result === (leftward ? 2 + 12 * (perRow - 1 - slot) : 2 + 12 * slot)
```

**Tests**

<details>
<summary>Scenario: the second station of a left-to-right row stands at column 14</summary>

```gherkin
@test @proved @spotRightwardColumn
Scenario: the second station of a left-to-right row stands at column 14
  Given a left-to-right row of 4 stations
  When  column asks where slot 1 stands
  Then  it returns 14
```

</details>

<details>
<summary>Scenario: the second station of a right-to-left row of four stands at column 26</summary>

```gherkin
@test @proved @spotLeftwardColumn
Scenario: the second station of a right-to-left row of four stands at column 26
  Given a right-to-left row of 4 stations
  When  column asks where slot 1 stands
  Then  it returns 26
```

</details>

<details>
<summary>Scenario: a right-to-left row can't count its stations from the left</summary>

```gherkin
@test @refuted @refuteLeftwardColumn
Scenario: a right-to-left row can't count its stations from the left
  Given a right-to-left row of 4 stations
  When  a test claims column returns 14 for slot 1
  Then  LemmaScript refuses that claim
```

</details>

<details>
<summary>Scenario: no label, note, tag, stub or line is drawn over another, and no line runs into text, at any width in either style</summary>

```gherkin
@unit @passed
Scenario: no label, note, tag, stub or line is drawn over another, and no line runs into text, at any width in either style
  Given eleven review runs, the design's states A and B among them
  When  metroRows draws each at every width from 1 to 120 columns, in both styles, with no item and then each item selected
  Then  metroRows never throws, so no part is drawn over another and no line down runs into text
```

</details>

</details>

## 6. [`narrowMap`](https://github.com/githubnext/pdd-kit/blob/8c58974a1f6ee5e755383d09bcb7b2e5f66190c9/packages/core/src/progress/metro-rules.ts#L100-L104)

- **Description:** Says whether the map is too narrow for its margin and turns, so that every station stands at column 0.

### Formal Spec

<details>
<summary>Formal spec</summary>

[`metro-rules.ts:100-102`](https://github.com/githubnext/pdd-kit/blob/8c58974a1f6ee5e755383d09bcb7b2e5f66190c9/packages/core/src/progress/metro-rules.ts#L100-L102)

```typescript
export function narrowMap(width: number): boolean {
  // At the narrowest widths every station's mark stays visible
  //@ ensures \result <==> width < 5
```

</details>

### Invariants

<details>
<summary>At the narrowest widths every station's mark stays visible</summary>

```mermaid
flowchart LR
    w{"width below 5 columns?"}
    w -- yes --> n["narrow map: every station at column 0, no turns"]
    w -- no --> m["stations from column 2, with turns between rows"]
```

**Caption:** At 4 columns or fewer the map stands every station at column 0, so each mark falls in a column the width shows.

**Formal spec**

[`metro-rules.ts:100-102`](https://github.com/githubnext/pdd-kit/blob/8c58974a1f6ee5e755383d09bcb7b2e5f66190c9/packages/core/src/progress/metro-rules.ts#L100-L102)

```typescript
export function narrowMap(width: number): boolean {
  // At the narrowest widths every station's mark stays visible
  //@ ensures \result <==> width < 5
```

**Tests**

<details>
<summary>Scenario: a map 4 columns wide is narrow</summary>

```gherkin
@test @proved @spotNarrowMap
Scenario: a map 4 columns wide is narrow
  Given a map 4 columns wide
  When  narrowMap checks it
  Then  it returns true
```

</details>

<details>
<summary>Scenario: a map 5 columns wide fits one station a row with its margin and turns</summary>

```gherkin
@test @proved @spotWideEnoughMap
Scenario: a map 5 columns wide fits one station a row with its margin and turns
  Given a map 5 columns wide
  When  narrowMap checks it
  Then  it returns false
```

</details>

<details>
<summary>Scenario: a map 4 columns wide can't keep its margin and turns</summary>

```gherkin
@test @refuted @refuteNarrowMap
Scenario: a map 4 columns wide can't keep its margin and turns
  Given a map 4 columns wide
  When  a test claims narrowMap returns false
  Then  LemmaScript refuses that claim
```

</details>

<details>
<summary>Scenario: at the narrowest widths every station keeps its mark in a column the width shows</summary>

```gherkin
@unit @passed
Scenario: at the narrowest widths every station keeps its mark in a column the width shows
  Given the design's states A and B, and a run whose reviewers sent the contracts back five times
  When  metroRows draws each at every width from 1 to 5 columns
  Then  the station lines show 8 station marks
  And   at 2 columns with the reviewers selected, the first lines read "●…", "✓" and "i…"
```

</details>

</details>

## 7. [`labelRoom`](https://github.com/githubnext/pdd-kit/blob/8c58974a1f6ee5e755383d09bcb7b2e5f66190c9/packages/core/src/progress/metro-rules.ts#L110-L116)

- **Description:** Gives how many columns a station's label, note or stage tag may use at a width.

### Formal Spec

<details>
<summary>Formal spec</summary>

[`metro-rules.ts:110-112`](https://github.com/githubnext/pdd-kit/blob/8c58974a1f6ee5e755383d09bcb7b2e5f66190c9/packages/core/src/progress/metro-rules.ts#L110-L112)

```typescript
export function labelRoom(width: number): number {
  // A label, note or tag ends a column before the next station, and one station a row still fits
  //@ ensures \result === (width >= 15 ? 11 : (width >= 5 ? width - 4 : (width > 0 ? width : 0)))
```

</details>

### Invariants

<details>
<summary>A label, note or tag ends a column before the next station, and one station a row still fits</summary>

```mermaid
flowchart LR
    w{"width?"}
    w -- "15 or more" --> a["11 columns"]
    w -- "5 to 14" --> b["the width less 4"]
    w -- "1 to 4" --> c["the whole width"]
    w -- "0 or less" --> d["0 columns"]
```

**Caption:** A label gets 11 columns, one less than the 12 between stations, from 15 columns on. At 10 columns it gets 6, and at 2 columns both.

**Formal spec**

[`metro-rules.ts:110-112`](https://github.com/githubnext/pdd-kit/blob/8c58974a1f6ee5e755383d09bcb7b2e5f66190c9/packages/core/src/progress/metro-rules.ts#L110-L112)

```typescript
export function labelRoom(width: number): number {
  // A label, note or tag ends a column before the next station, and one station a row still fits
  //@ ensures \result === (width >= 15 ? 11 : (width >= 5 ? width - 4 : (width > 0 ? width : 0)))
```

**Tests**

<details>
<summary>Scenario: from 15 columns of width a label has the whole gap but one column, 11</summary>

```gherkin
@test @proved @spotWideLabelRoom
Scenario: from 15 columns of width a label has the whole gap but one column, 11
  Given a map 15 columns wide
  When  labelRoom gives a label's room
  Then  it returns 11
```

</details>

<details>
<summary>Scenario: a label at 10 columns of width has 6 columns of room</summary>

```gherkin
@test @proved @spotNarrowLabelRoom
Scenario: a label at 10 columns of width has 6 columns of room
  Given a map 10 columns wide
  When  labelRoom gives a label's room
  Then  it returns 6
```

</details>

<details>
<summary>Scenario: on a map 2 columns wide, a label keeps both columns</summary>

```gherkin
@test @proved @spotNarrowMapLabelRoom
Scenario: on a map 2 columns wide, a label keeps both columns
  Given a map 2 columns wide
  When  labelRoom gives a label's room
  Then  it returns 2
```

</details>

<details>
<summary>Scenario: a label on a map 2 columns wide can't lose all its room</summary>

```gherkin
@test @refuted @refuteNarrowMapLabelRoom
Scenario: a label on a map 2 columns wide can't lose all its room
  Given a map 2 columns wide
  When  a test claims labelRoom returns 0
  Then  LemmaScript refuses that claim
```

</details>

<details>
<summary>Scenario: a label at 15 columns can't have a column less than the gap but one</summary>

```gherkin
@test @refuted @refuteWideLabelRoom
Scenario: a label at 15 columns can't have a column less than the gap but one
  Given a map 15 columns wide
  When  a test claims labelRoom returns 10
  Then  LemmaScript refuses that claim
```

</details>

</details>

## 8. [`stubRoom`](https://github.com/githubnext/pdd-kit/blob/8c58974a1f6ee5e755383d09bcb7b2e5f66190c9/packages/core/src/progress/metro-rules.ts#L122-L127)

- **Description:** Gives how many columns a stub or a "+N earlier" fold may use at a width.

### Formal Spec

<details>
<summary>Formal spec</summary>

[`metro-rules.ts:122-124`](https://github.com/githubnext/pdd-kit/blob/8c58974a1f6ee5e755383d09bcb7b2e5f66190c9/packages/core/src/progress/metro-rules.ts#L122-L124)

```typescript
export function stubRoom(width: number): number {
  // A stub ends before the turn when one station a row fits
  //@ ensures \result === (width >= 5 ? width - 4 : (width > 0 ? width : 0))
```

</details>

### Invariants

<details>
<summary>A stub ends before the turn when one station a row fits</summary>

```mermaid
flowchart LR
    w{"width?"}
    w -- "5 or more" --> a["the width less 4"]
    w -- "1 to 4" --> b["the whole width"]
    w -- "0 or less" --> c["0 columns"]
```

**Caption:** A stub sits on a line of its own, so it may pass the next station. At 60 columns it gets 56, not a label's 11.

**Formal spec**

[`metro-rules.ts:122-124`](https://github.com/githubnext/pdd-kit/blob/8c58974a1f6ee5e755383d09bcb7b2e5f66190c9/packages/core/src/progress/metro-rules.ts#L122-L124)

```typescript
export function stubRoom(width: number): number {
  // A stub ends before the turn when one station a row fits
  //@ ensures \result === (width >= 5 ? width - 4 : (width > 0 ? width : 0))
```

**Tests**

<details>
<summary>Scenario: a stub at 60 columns of width has 56 columns of room</summary>

```gherkin
@test @proved @spotStubRoom
Scenario: a stub at 60 columns of width has 56 columns of room
  Given a map 60 columns wide
  When  stubRoom gives a stub's room
  Then  it returns 56
```

</details>

<details>
<summary>Scenario: on a map 4 columns wide, a stub keeps all 4 columns</summary>

```gherkin
@test @proved @spotNarrowMapStubRoom
Scenario: on a map 4 columns wide, a stub keeps all 4 columns
  Given a map 4 columns wide
  When  stubRoom gives a stub's room
  Then  it returns 4
```

</details>

<details>
<summary>Scenario: a stub's room can't be a label's room</summary>

```gherkin
@test @refuted @refuteStubRoom
Scenario: a stub's room can't be a label's room
  Given a map 60 columns wide
  When  a test claims stubRoom returns 11
  Then  LemmaScript refuses that claim
```

</details>

<details>
<summary>Scenario: a stub on a map 4 columns wide can't lose all its room</summary>

```gherkin
@test @refuted @refuteNarrowMapStubRoom
Scenario: a stub on a map 4 columns wide can't lose all its room
  Given a map 4 columns wide
  When  a test claims stubRoom returns 0
  Then  LemmaScript refuses that claim
```

</details>

</details>

## 9. [`sharedEnd`](https://github.com/githubnext/pdd-kit/blob/8c58974a1f6ee5e755383d09bcb7b2e5f66190c9/packages/core/src/progress/metro-rules.ts#L133-L137)

- **Description:** Gives where a text ends for the layout: past the wider of its Unicode and its ASCII form.

### Formal Spec

<details>
<summary>Formal spec</summary>

[`metro-rules.ts:133-135`](https://github.com/githubnext/pdd-kit/blob/8c58974a1f6ee5e755383d09bcb7b2e5f66190c9/packages/core/src/progress/metro-rules.ts#L133-L135)

```typescript
export function sharedEnd(x: number, unicode: number, ascii: number): number {
  // ASCII changes only the symbols: a text reserves the room of the wider of its two forms
  //@ ensures \result === x + (unicode > ascii ? unicode : ascii)
```

</details>

### Invariants

<details>
<summary>ASCII changes only the symbols: a text reserves the room of the wider of its two forms</summary>

```mermaid
flowchart LR
    u["Unicode stub: 22 columns from 14"] --> w{"which form is wider?"}
    a["ASCII stub: 23 columns from 14"] --> w
    w -- "ASCII" --> e["both styles reserve up to column 37"]
```

**Caption:** A stub whose ASCII form is a column wider ends at column 37 for the layout in both styles. Both styles then place the same turn and rows.

**Formal spec**

[`metro-rules.ts:133-135`](https://github.com/githubnext/pdd-kit/blob/8c58974a1f6ee5e755383d09bcb7b2e5f66190c9/packages/core/src/progress/metro-rules.ts#L133-L135)

```typescript
export function sharedEnd(x: number, unicode: number, ascii: number): number {
  // ASCII changes only the symbols: a text reserves the room of the wider of its two forms
  //@ ensures \result === x + (unicode > ascii ? unicode : ascii)
```

**Tests**

<details>
<summary>Scenario: a stub whose ASCII form is a column wider than its Unicode form reserves the ASCII width in both styles</summary>

```gherkin
@test @proved @spotSharedEndAscii
Scenario: a stub whose ASCII form is a column wider than its Unicode form reserves the ASCII width in both styles
  Given a stub at column 14, 22 columns wide in Unicode and 23 in ASCII
  When  sharedEnd gives where it ends
  Then  it returns 37
```

</details>

<details>
<summary>Scenario: a note whose Unicode form is wider reserves the Unicode width</summary>

```gherkin
@test @proved @spotSharedEndUnicode
Scenario: a note whose Unicode form is wider reserves the Unicode width
  Given a note at column 26, 10 columns wide in Unicode and 8 in ASCII
  When  sharedEnd gives where it ends
  Then  it returns 36
```

</details>

<details>
<summary>Scenario: the layout can't ignore the wider ASCII form</summary>

```gherkin
@test @refuted @refuteSharedEndAscii
Scenario: the layout can't ignore the wider ASCII form
  Given a stub at column 14, 22 columns wide in Unicode and 23 in ASCII
  When  a test claims sharedEnd returns 36
  Then  LemmaScript refuses that claim
```

</details>

<details>
<summary>Scenario: ASCII changes only the symbols: at every width both styles draw the same lines, with each item in the same place</summary>

```gherkin
@unit @passed
Scenario: ASCII changes only the symbols: at every width both styles draw the same lines, with each item in the same place
  Given eleven review runs, the design's states A and B among them
  When  metroRows draws each at every width from 1 to 120 columns, in Unicode and in ASCII, with each item selected in turn
  Then  both styles draw the same number of lines
  And   each selected item stands on the same line and column in both styles
  And   a run that returns from Ship, drawn at 35 columns, puts its eight labels on the same lines in both styles
```

</details>

</details>

## 10. [`clearOfLeg`](https://github.com/githubnext/pdd-kit/blob/8c58974a1f6ee5e755383d09bcb7b2e5f66190c9/packages/core/src/progress/metro-rules.ts#L144-L148)

- **Description:** Gives where a stub's or a fold's text starts, so it doesn't cover a line that runs down from a move above it.

### Formal Spec

<details>
<summary>Formal spec</summary>

[`metro-rules.ts:144-146`](https://github.com/githubnext/pdd-kit/blob/8c58974a1f6ee5e755383d09bcb7b2e5f66190c9/packages/core/src/progress/metro-rules.ts#L144-L146)

```typescript
export function clearOfLeg(start: number, width: number, leg: number): number {
  // No stub or fold covers a line that runs down to a station
  //@ ensures \result === (start <= leg && leg < start + width ? leg + 3 : start)
```

</details>

### Invariants

<details>
<summary>No stub or fold covers a line that runs down to a station</summary>

```mermaid
flowchart LR
    s["a stub from column 14, 22 columns wide"] --> c{"a line runs down column 26, inside it?"}
    c -- yes --> m["the text starts at column 29, and the stub's line crosses the line down"]
    c -- no --> k["the text starts at column 14"]
```

**Caption:** A line down column 26 lies inside a stub from column 14 that is 22 wide. The stub's text starts three columns past the line, at 29.

**Formal spec**

[`metro-rules.ts:144-146`](https://github.com/githubnext/pdd-kit/blob/8c58974a1f6ee5e755383d09bcb7b2e5f66190c9/packages/core/src/progress/metro-rules.ts#L144-L146)

```typescript
export function clearOfLeg(start: number, width: number, leg: number): number {
  // No stub or fold covers a line that runs down to a station
  //@ ensures \result === (start <= leg && leg < start + width ? leg + 3 : start)
```

**Tests**

<details>
<summary>Scenario: a stub that would cover the line down column 26 starts three columns past it</summary>

```gherkin
@test @proved @spotStubClearsLeg
Scenario: a stub that would cover the line down column 26 starts three columns past it
  Given a stub that starts at column 14 and is 22 columns wide
  And   a line that runs down column 26
  When  clearOfLeg places the stub's text
  Then  it returns 29
```

</details>

<details>
<summary>Scenario: a stub that ends before the line down column 38 keeps its start</summary>

```gherkin
@test @proved @spotStubBeforeLeg
Scenario: a stub that ends before the line down column 38 keeps its start
  Given a stub that starts at column 14 and is 22 columns wide
  And   a line that runs down column 38
  When  clearOfLeg places the stub's text
  Then  it returns 14
```

</details>

<details>
<summary>Scenario: a stub that starts past the line down column 2 keeps its start</summary>

```gherkin
@test @proved @spotStubAfterLeg
Scenario: a stub that starts past the line down column 2 keeps its start
  Given a stub that starts at column 14 and is 22 columns wide
  And   a line that runs down column 2
  When  clearOfLeg places the stub's text
  Then  it returns 14
```

</details>

<details>
<summary>Scenario: a stub can't cover the line down</summary>

```gherkin
@test @refuted @refuteStubClearsLeg
Scenario: a stub can't cover the line down
  Given a stub that starts at column 14 and is 22 columns wide
  And   a line that runs down column 26
  When  a test claims clearOfLeg returns 14
  Then  LemmaScript refuses that claim
```

</details>

<details>
<summary>Scenario: a stub below a side track starts past the track's lines down, so every line reaches its station unbroken</summary>

```gherkin
@unit @passed
Scenario: a stub below a side track starts past the track's lines down, so every line reaches its station unbroken
  Given a run with a fold, side tracks and stubs from the security station
  When  metroRows draws it at 56 columns in Unicode
  Then  the drawing equals the one the test holds
  And   the stub at 15:26 starts past the line down column 26, its own line crossing it as "╋"
```

</details>

<details>
<summary>Scenario: on a right-to-left row, a station's stub starts past the lines down from the stations before it</summary>

```gherkin
@unit @passed
Scenario: on a right-to-left row, a station's stub starts past the lines down from the stations before it
  Given a run with moves back from approval, code+proof, security and ship
  When  metroRows draws it at 63 columns in ASCII
  Then  the drawing equals the one the test holds
  And   state A at 37 columns, and the same run at 62 and at 38 columns, draw the same number of lines in both styles
```

</details>

<details>
<summary>Scenario: no label, note, tag, stub or line is drawn over another, and no line runs into text, at any width in either style</summary>

```gherkin
@unit @passed
Scenario: no label, note, tag, stub or line is drawn over another, and no line runs into text, at any width in either style
  Given eleven review runs, the design's states A and B among them
  When  metroRows draws each at every width from 1 to 120 columns, in both styles, with no item and then each item selected
  Then  metroRows never throws, so no part is drawn over another and no line down runs into text
```

</details>

</details>

## 11. [`turnColumn`](https://github.com/githubnext/pdd-kit/blob/8c58974a1f6ee5e755383d09bcb7b2e5f66190c9/packages/core/src/progress/metro-rules.ts#L154-L172)

- **Description:** Gives the column where the line turns between rows, one column past the widest text of the map.

### Formal Spec

<details>
<summary>Formal spec</summary>

[`metro-rules.ts:154-159`](https://github.com/githubnext/pdd-kit/blob/8c58974a1f6ee5e755383d09bcb7b2e5f66190c9/packages/core/src/progress/metro-rules.ts#L154-L159)

```typescript
export function turnColumn(ends: number[]): number {
  //@ type k nat
  // Each turn sits past every row's widest text
  //@ ensures forall(i: nat, i < ends.length ==> ends[i] < \result)
  //@ ensures \result >= 3
  //@ ensures \result === 3 || exists(i: nat, i < ends.length && \result === ends[i] + 1)
```

</details>

### Invariants

<details>
<summary>Each turn sits past every row's widest text</summary>

```mermaid
flowchart LR
    e["texts end at 46, 45 and 10"] --> w["the widest ends at 46"] --> t["the line turns at 47"]
```

**Caption:** Texts that end at columns 46, 45 and 10 put the turn at column 47, one past the widest. With every text ending before column 2, the turn is at column 3.

**Formal spec**

[`metro-rules.ts:154-159`](https://github.com/githubnext/pdd-kit/blob/8c58974a1f6ee5e755383d09bcb7b2e5f66190c9/packages/core/src/progress/metro-rules.ts#L154-L159)

```typescript
export function turnColumn(ends: number[]): number {
  //@ type k nat
  // Each turn sits past every row's widest text
  //@ ensures forall(i: nat, i < ends.length ==> ends[i] < \result)
  //@ ensures \result >= 3
  //@ ensures \result === 3 || exists(i: nat, i < ends.length && \result === ends[i] + 1)
```

**Tests**

<details>
<summary>Scenario: the line turns one blank column past the widest text, even when another text ends a column before it</summary>

```gherkin
@test @proved @spotTurnPastWidest
Scenario: the line turns one blank column past the widest text, even when another text ends a column before it
  Given texts that end at columns 46, 45 and 10
  When  turnColumn places the turn
  Then  it returns 47
```

</details>

<details>
<summary>Scenario: with every text ending before column 2, the line turns at column 3, past the first station</summary>

```gherkin
@test @proved @spotTurnPastFirstStation
Scenario: with every text ending before column 2, the line turns at column 3, past the first station
  Given one text that ends at column 1
  When  turnColumn places the turn
  Then  it returns 3
```

</details>

<details>
<summary>Scenario: the turn can't touch the widest text</summary>

```gherkin
@test @refuted @refuteTurnPastWidest
Scenario: the turn can't touch the widest text
  Given texts that end at columns 46, 45 and 10
  When  a test claims turnColumn returns 46
  Then  LemmaScript refuses that claim
```

</details>

</details>

## 12. [`fitsWidth`](https://github.com/githubnext/pdd-kit/blob/8c58974a1f6ee5e755383d09bcb7b2e5f66190c9/packages/core/src/progress/metro-rules.ts#L175-L179)

- **Description:** Says whether a map whose line turns at a given column fits the width.

### Formal Spec

<details>
<summary>Formal spec</summary>

[`metro-rules.ts:175-177`](https://github.com/githubnext/pdd-kit/blob/8c58974a1f6ee5e755383d09bcb7b2e5f66190c9/packages/core/src/progress/metro-rules.ts#L175-L177)

```typescript
export function fitsWidth(turn: number, width: number): boolean {
  // No row is wider than the width
  //@ ensures \result <==> turn + 1 <= width
```

</details>

### Invariants

<details>
<summary>No row is wider than the width</summary>

```mermaid
flowchart LR
    t["the line turns at column 47"] --> w{"width at least 48?"}
    w -- yes --> f["fits"]
    w -- no --> n["doesn't fit: try fewer stations a row"]
```

**Caption:** A map whose line turns at column 47 needs 48 columns, since the turn is the widest thing on any row.

**Formal spec**

[`metro-rules.ts:175-177`](https://github.com/githubnext/pdd-kit/blob/8c58974a1f6ee5e755383d09bcb7b2e5f66190c9/packages/core/src/progress/metro-rules.ts#L175-L177)

```typescript
export function fitsWidth(turn: number, width: number): boolean {
  // No row is wider than the width
  //@ ensures \result <==> turn + 1 <= width
```

**Tests**

<details>
<summary>Scenario: a line that turns at column 47 fits 48 columns</summary>

```gherkin
@test @proved @spotTurnFits
Scenario: a line that turns at column 47 fits 48 columns
  Given a line that turns at column 47 and a width of 48
  When  fitsWidth checks the map
  Then  it returns true
```

</details>

<details>
<summary>Scenario: a line that turns at column 47 doesn't fit 47 columns</summary>

```gherkin
@test @proved @spotTurnTooWide
Scenario: a line that turns at column 47 doesn't fit 47 columns
  Given a line that turns at column 47 and a width of 47
  When  fitsWidth checks the map
  Then  it returns false
```

</details>

<details>
<summary>Scenario: a turn on the last column can't fail to fit</summary>

```gherkin
@test @refuted @refuteTurnFits
Scenario: a turn on the last column can't fail to fit
  Given a line that turns at column 47 and a width of 48
  When  a test claims fitsWidth returns false
  Then  LemmaScript refuses that claim
```

</details>

<details>
<summary>Scenario: every line of the map fits its width, at every width from 1 to 120, in Unicode and ASCII</summary>

```gherkin
@unit @passed
Scenario: every line of the map fits its width, at every width from 1 to 120, in Unicode and ASCII
  Given the design's states A and B and a run with a folded move back
  When  metroRows draws each at every width from 1 to 120 columns, in Unicode and ASCII
  Then  no line is longer than its width
```

</details>

</details>

## 13. [`turnAt`](https://github.com/githubnext/pdd-kit/blob/8c58974a1f6ee5e755383d09bcb7b2e5f66190c9/packages/core/src/progress/metro-rules.ts#L182-L187)

- **Description:** Gives the column of the turn after a row: the right edge after a left-to-right row, else the left edge.

### Formal Spec

<details>
<summary>Formal spec</summary>

[`metro-rules.ts:182-185`](https://github.com/githubnext/pdd-kit/blob/8c58974a1f6ee5e755383d09bcb7b2e5f66190c9/packages/core/src/progress/metro-rules.ts#L182-L185)

```typescript
export function turnAt(row: number, turn: number): number {
  // The line turns down at the end of each row, where the row's run ends
  //@ ensures row % 2 === 0 ==> \result === turn
  //@ ensures row % 2 === 1 ==> \result === 0
```

</details>

### Invariants

<details>
<summary>The line turns down at the end of each row, where the row's run ends</summary>

```mermaid
flowchart TD
    r0["row 0 runs left to right"] -- "turns down at column 47" --> r1["row 1 runs right to left"]
    r1 -- "turns down at column 0" --> r2["row 2 runs left to right"]
```

**Caption:** With the turn at column 47, the line turns down at column 47 after row 0 and at column 0 after row 1.

**Formal spec**

[`metro-rules.ts:182-185`](https://github.com/githubnext/pdd-kit/blob/8c58974a1f6ee5e755383d09bcb7b2e5f66190c9/packages/core/src/progress/metro-rules.ts#L182-L185)

```typescript
export function turnAt(row: number, turn: number): number {
  // The line turns down at the end of each row, where the row's run ends
  //@ ensures row % 2 === 0 ==> \result === turn
  //@ ensures row % 2 === 1 ==> \result === 0
```

**Tests**

<details>
<summary>Scenario: the first row runs left to right, so the line turns at the right edge after it</summary>

```gherkin
@test @proved @spotTurnAtRight
Scenario: the first row runs left to right, so the line turns at the right edge after it
  Given the turn column 47
  When  turnAt gives the turn after row 0
  Then  it returns 47
```

</details>

<details>
<summary>Scenario: the second row runs right to left, so the line turns at the left edge after it</summary>

```gherkin
@test @proved @spotTurnAtLeft
Scenario: the second row runs right to left, so the line turns at the left edge after it
  Given the turn column 47
  When  turnAt gives the turn after row 1
  Then  it returns 0
```

</details>

<details>
<summary>Scenario: the first row can't turn at the left edge</summary>

```gherkin
@test @refuted @refuteTurnAtRight
Scenario: the first row can't turn at the left edge
  Given the turn column 47
  When  a test claims turnAt returns 0 after row 0
  Then  LemmaScript refuses that claim
```

</details>

<details>
<summary>Scenario: the second row can't turn at the right edge</summary>

```gherkin
@test @refuted @refuteTurnAtLeft
Scenario: the second row can't turn at the right edge
  Given the turn column 47
  When  a test claims turnAt returns 47 after row 1
  Then  LemmaScript refuses that claim
```

</details>

</details>

## 14. [`tagShowsCount`](https://github.com/githubnext/pdd-kit/blob/8c58974a1f6ee5e755383d09bcb7b2e5f66190c9/packages/core/src/progress/metro-rules.ts#L193-L197)

- **Description:** Says whether a stage tag has room to show its count as well as its mark and name.

### Formal Spec

<details>
<summary>Formal spec</summary>

[`metro-rules.ts:193-195`](https://github.com/githubnext/pdd-kit/blob/8c58974a1f6ee5e755383d09bcb7b2e5f66190c9/packages/core/src/progress/metro-rules.ts#L193-L195)

```typescript
export function tagShowsCount(x: number, bare: number, count: number, nextTag: number, turn: number): boolean {
  // No two tags overlap, and none reaches the turn
  //@ ensures \result <==> (x + bare + count < nextTag && x + bare + count < turn)
```

</details>

### Invariants

<details>
<summary>No two tags overlap, and none reaches the turn</summary>

```mermaid
flowchart LR
    t["tag at 26, 7 wide, count 13 wide"] --> e{"ends before the next tag at 99 and the turn at 46?"}
    e -- "yes" --> c["shows its count"]
    e -- "no: it ends at 46" --> b["drops its count"]
```

**Caption:** A tag at column 26 with its count ends at column 46. With the turn at 47 it shows its count, and with the turn at 46 it drops it.

**Formal spec**

[`metro-rules.ts:193-195`](https://github.com/githubnext/pdd-kit/blob/8c58974a1f6ee5e755383d09bcb7b2e5f66190c9/packages/core/src/progress/metro-rules.ts#L193-L195)

```typescript
export function tagShowsCount(x: number, bare: number, count: number, nextTag: number, turn: number): boolean {
  // No two tags overlap, and none reaches the turn
  //@ ensures \result <==> (x + bare + count < nextTag && x + bare + count < turn)
```

**Tests**

<details>
<summary>Scenario: a stage tag shows its count when the whole tag ends a column before the turn</summary>

```gherkin
@test @proved @spotTagShowsCount
Scenario: a stage tag shows its count when the whole tag ends a column before the turn
  Given a stage tag at column 26, 7 columns wide, with a count 13 columns wide
  And   the next tag at column 99 and the turn at column 47
  When  tagShowsCount checks the tag
  Then  it returns true
```

</details>

<details>
<summary>Scenario: a stage tag drops its count when the count would reach the turn</summary>

```gherkin
@test @proved @spotTagDropsCount
Scenario: a stage tag drops its count when the count would reach the turn
  Given a stage tag at column 26, 7 columns wide, with a count 13 columns wide
  And   the next tag at column 99 and the turn at column 46
  When  tagShowsCount checks the tag
  Then  it returns false
```

</details>

<details>
<summary>Scenario: a tag with room for its count can't drop it</summary>

```gherkin
@test @refuted @refuteTagShowsCount
Scenario: a tag with room for its count can't drop it
  Given a stage tag at column 26, 7 columns wide, a count 13 columns wide and the turn at column 47
  When  a test claims tagShowsCount returns false
  Then  LemmaScript refuses that claim
```

</details>

</details>

## 15. [`trackLabelGap`](https://github.com/githubnext/pdd-kit/blob/8c58974a1f6ee5e755383d09bcb7b2e5f66190c9/packages/core/src/progress/metro-rules.ts#L204-L211)

- **Description:** Picks the gap between stations that holds a side track's label: the middle one.

### Formal Spec

<details>
<summary>Formal spec</summary>

[`metro-rules.ts:204-208`](https://github.com/githubnext/pdd-kit/blob/8c58974a1f6ee5e755383d09bcb7b2e5f66190c9/packages/core/src/progress/metro-rules.ts#L204-L208)

```typescript
export function trackLabelGap(span: number): number {
  //@ requires span >= 1
  // A side track's label sits in one gap between two stations, so no line down to a station crosses it
  //@ ensures \result <= span - 1 - \result && span - 1 - \result <= \result + 1
  //@ type before nat
```

</details>

### Invariants

<details>
<summary>A side track's label sits in one gap between two stations, so no line down to a station crosses it</summary>

```mermaid
flowchart LR
    g0["gap 0"] --- g1["gap 1"] --- g2["gap 2: the label"] --- g3["gap 3"] --- g4["gap 4"]
```

**Caption:** A side track five gaps long holds its label in gap 2, its middle gap. Lines run down at the stations, never through a gap.

**Formal spec**

[`metro-rules.ts:204-208`](https://github.com/githubnext/pdd-kit/blob/8c58974a1f6ee5e755383d09bcb7b2e5f66190c9/packages/core/src/progress/metro-rules.ts#L204-L208)

```typescript
export function trackLabelGap(span: number): number {
  //@ requires span >= 1
  // A side track's label sits in one gap between two stations, so no line down to a station crosses it
  //@ ensures \result <= span - 1 - \result && span - 1 - \result <= \result + 1
  //@ type before nat
```

**Tests**

<details>
<summary>Scenario: a side track one gap long holds its label in that gap</summary>

```gherkin
@test @proved @spotTrackLabelOnlyGap
Scenario: a side track one gap long holds its label in that gap
  Given a side track 1 gap long
  When  trackLabelGap picks the label's gap
  Then  it returns 0
```

</details>

<details>
<summary>Scenario: a side track five gaps long holds its label in its third gap</summary>

```gherkin
@test @proved @spotTrackLabelMiddleGap
Scenario: a side track five gaps long holds its label in its third gap
  Given a side track 5 gaps long
  When  trackLabelGap picks the label's gap
  Then  it returns 2
```

</details>

<details>
<summary>Scenario: stacked side tracks on one row each run down to the stations they join</summary>

```gherkin
@unit @passed
Scenario: stacked side tracks on one row each run down to the stations they join
  Given a run whose reviewers sent the contracts back five times
  When  metroRows draws it at 40 columns
  Then  the drawing equals the one the test holds, with "+2 earlier" and three stacked side tracks
  And   each side track's lines run down to the contracts and the reviewers
```

</details>

</details>

## 16. [`trackLabelWidth`](https://github.com/githubnext/pdd-kit/blob/8c58974a1f6ee5e755383d09bcb7b2e5f66190c9/packages/core/src/progress/metro-rules.ts#L214-L218)

- **Description:** Gives how many columns of a side track's label show between its two corners.

### Formal Spec

<details>
<summary>Formal spec</summary>

[`metro-rules.ts:214-216`](https://github.com/githubnext/pdd-kit/blob/8c58974a1f6ee5e755383d09bcb7b2e5f66190c9/packages/core/src/progress/metro-rules.ts#L214-L216)

```typescript
export function trackLabelWidth(a: number, b: number, label: number): number {
  // A side track's label stays between its two corners
  //@ ensures \result === (label < b - a - 1 ? label : b - a - 1)
```

</details>

### Invariants

<details>
<summary>A side track's label stays between its two corners</summary>

```mermaid
flowchart LR
    a["corner at 14"] --- s["11 columns between"] --- b["corner at 26"]
    s --> l9["a label of 9 shows 9"]
    s --> l15["a label of 15 shows 11"]
```

**Caption:** Corners at columns 14 and 26 leave 11 columns between them, so a label shows at most 11 columns.

**Formal spec**

[`metro-rules.ts:214-216`](https://github.com/githubnext/pdd-kit/blob/8c58974a1f6ee5e755383d09bcb7b2e5f66190c9/packages/core/src/progress/metro-rules.ts#L214-L216)

```typescript
export function trackLabelWidth(a: number, b: number, label: number): number {
  // A side track's label stays between its two corners
  //@ ensures \result === (label < b - a - 1 ? label : b - a - 1)
```

**Tests**

<details>
<summary>Scenario: a side track's 9-column label shows whole in one gap of 11 columns</summary>

```gherkin
@test @proved @spotTrackLabelShown
Scenario: a side track's 9-column label shows whole in one gap of 11 columns
  Given corners at columns 14 and 26
  And   a label 9 columns long
  When  trackLabelWidth gives the columns shown
  Then  it returns 9
```

</details>

<details>
<summary>Scenario: a side track's label longer than its gap shows 11 columns</summary>

```gherkin
@test @proved @spotTrackLabelCut
Scenario: a side track's label longer than its gap shows 11 columns
  Given corners at columns 14 and 26
  And   a label 15 columns long
  When  trackLabelWidth gives the columns shown
  Then  it returns 11
```

</details>

</details>

## 17. [`trackLabelStart`](https://github.com/githubnext/pdd-kit/blob/8c58974a1f6ee5e755383d09bcb7b2e5f66190c9/packages/core/src/progress/metro-rules.ts#L224-L231)

- **Description:** Gives the column where a side track's label starts, centred between its corners.

### Formal Spec

<details>
<summary>Formal spec</summary>

[`metro-rules.ts:224-228`](https://github.com/githubnext/pdd-kit/blob/8c58974a1f6ee5e755383d09bcb7b2e5f66190c9/packages/core/src/progress/metro-rules.ts#L224-L228)

```typescript
export function trackLabelStart(a: number, spare: number): number {
  //@ requires spare >= 0
  // A side track's label stays between its corners, centred, with at most one column more on its right than on its left
  //@ ensures (\result - a - 1) <= spare - (\result - a - 1) && spare - (\result - a - 1) <= (\result - a - 1) + 1
  //@ type empty nat
```

</details>

### Invariants

<details>
<summary>A side track's label stays between its corners, centred, with at most one column more on its right than on its left</summary>

```mermaid
flowchart LR
    a["corner at 14"] --> l1["column 15 empty"] --> lab["label from 16"] --> r1["one column empty"]
```

**Caption:** A label that leaves 2 columns of its gap empty starts at column 16, one empty column on each side. With 1 column to spare, the spare column goes on the right.

**Formal spec**

[`metro-rules.ts:224-228`](https://github.com/githubnext/pdd-kit/blob/8c58974a1f6ee5e755383d09bcb7b2e5f66190c9/packages/core/src/progress/metro-rules.ts#L224-L228)

```typescript
export function trackLabelStart(a: number, spare: number): number {
  //@ requires spare >= 0
  // A side track's label stays between its corners, centred, with at most one column more on its right than on its left
  //@ ensures (\result - a - 1) <= spare - (\result - a - 1) && spare - (\result - a - 1) <= (\result - a - 1) + 1
  //@ type empty nat
```

**Tests**

<details>
<summary>Scenario: a side track's label between columns 14 and 26, leaving 2 columns empty, starts at column 16</summary>

```gherkin
@test @proved @spotTrackLabelCentred
Scenario: a side track's label between columns 14 and 26, leaving 2 columns empty, starts at column 16
  Given a left corner at column 14
  And   a label that leaves 2 columns empty
  When  trackLabelStart places the label
  Then  it returns 16
```

</details>

<details>
<summary>Scenario: a label that fills its gap starts right after the left corner</summary>

```gherkin
@test @proved @spotTrackLabelFillsGap
Scenario: a label that fills its gap starts right after the left corner
  Given a left corner at column 14
  And   a label that leaves no column empty
  When  trackLabelStart places the label
  Then  it returns 15
```

</details>

<details>
<summary>Scenario: a label that leaves one column of its gap empty puts that column on its right</summary>

```gherkin
@test @proved @spotTrackLabelLeansLeft
Scenario: a label that leaves one column of its gap empty puts that column on its right
  Given a left corner at column 14
  And   a label that leaves 1 column empty
  When  trackLabelStart places the label
  Then  it returns 15
```

</details>

<details>
<summary>Scenario: a label with room to spare can't start at the corner's next column</summary>

```gherkin
@test @refuted @refuteTrackLabelCentred
Scenario: a label with room to spare can't start at the corner's next column
  Given a left corner at column 14
  And   a label that leaves 2 columns empty
  When  a test claims trackLabelStart returns 15
  Then  LemmaScript refuses that claim
```

</details>

</details>

## 18. [`cutKeep`](https://github.com/githubnext/pdd-kit/blob/8c58974a1f6ee5e755383d09bcb7b2e5f66190c9/packages/core/src/progress/metro-rules.ts#L237-L243)

- **Description:** Gives how many characters of a text a room keeps, leaving a column for the ellipsis when it cuts the text.

### Formal Spec

<details>
<summary>Formal spec</summary>

[`metro-rules.ts:237-240`](https://github.com/githubnext/pdd-kit/blob/8c58974a1f6ee5e755383d09bcb7b2e5f66190c9/packages/core/src/progress/metro-rules.ts#L237-L240)

```typescript
export function cutKeep(length: number, room: number): number {
  // A cut text and its ellipsis stay within their room
  //@ ensures length <= room ==> \result === length
  //@ ensures length > room ==> \result === (room > 1 ? room - 1 : 0)
```

</details>

### Invariants

<details>
<summary>A cut text and its ellipsis stay within their room</summary>

```mermaid
flowchart LR
    t{"text at most as long as its room?"}
    t -- yes --> w["keeps every character"]
    t -- no --> c["keeps one less than the room, 0 when the room is 1 or less, then the ellipsis"]
```

**Caption:** A text of 20 characters in 10 columns keeps 9 and adds the ellipsis. A text of 10 in 10 columns stays whole.

**Formal spec**

[`metro-rules.ts:237-240`](https://github.com/githubnext/pdd-kit/blob/8c58974a1f6ee5e755383d09bcb7b2e5f66190c9/packages/core/src/progress/metro-rules.ts#L237-L240)

```typescript
export function cutKeep(length: number, room: number): number {
  // A cut text and its ellipsis stay within their room
  //@ ensures length <= room ==> \result === length
  //@ ensures length > room ==> \result === (room > 1 ? room - 1 : 0)
```

**Tests**

<details>
<summary>Scenario: a text 20 characters long, cut to 10 columns, keeps 9 characters and its ellipsis</summary>

```gherkin
@test @proved @spotCutKeepsAllButOne
Scenario: a text 20 characters long, cut to 10 columns, keeps 9 characters and its ellipsis
  Given a text 20 characters long and a room of 10 columns
  When  cutKeep counts what is kept
  Then  it returns 9
```

</details>

<details>
<summary>Scenario: a text exactly as long as its room is kept whole</summary>

```gherkin
@test @proved @spotCutKeepsWhole
Scenario: a text exactly as long as its room is kept whole
  Given a text 10 characters long and a room of 10 columns
  When  cutKeep counts what is kept
  Then  it returns 10
```

</details>

<details>
<summary>Scenario: a cut text can't keep nothing</summary>

```gherkin
@test @refuted @refuteCutKeepsAllButOne
Scenario: a cut text can't keep nothing
  Given a text 20 characters long and a room of 10 columns
  When  a test claims cutKeep returns 0
  Then  LemmaScript refuses that claim
```

</details>

</details>

## 19. [`shownWidth`](https://github.com/githubnext/pdd-kit/blob/8c58974a1f6ee5e755383d09bcb7b2e5f66190c9/packages/core/src/progress/metro-rules.ts#L246-L252)

- **Description:** Gives how many columns of a drawn row show at a width.

### Formal Spec

<details>
<summary>Formal spec</summary>

[`metro-rules.ts:246-249`](https://github.com/githubnext/pdd-kit/blob/8c58974a1f6ee5e755383d09bcb7b2e5f66190c9/packages/core/src/progress/metro-rules.ts#L246-L249)

```typescript
export function shownWidth(natural: number, width: number): number {
  // No row is wider than the width
  //@ ensures natural <= width ==> \result === natural
  //@ ensures natural > width ==> \result === (width > 0 ? width : 0)
```

</details>

### Invariants

<details>
<summary>No row is wider than the width</summary>

```mermaid
flowchart LR
    r{"row at most as wide as the width?"}
    r -- yes --> a["shows the whole row"]
    r -- no --> b["shows the width, 0 when the width is 0 or less"]
```

**Caption:** A row 30 columns wide at a width of 12 shows its first 12 columns.

**Formal spec**

[`metro-rules.ts:246-249`](https://github.com/githubnext/pdd-kit/blob/8c58974a1f6ee5e755383d09bcb7b2e5f66190c9/packages/core/src/progress/metro-rules.ts#L246-L249)

```typescript
export function shownWidth(natural: number, width: number): number {
  // No row is wider than the width
  //@ ensures natural <= width ==> \result === natural
  //@ ensures natural > width ==> \result === (width > 0 ? width : 0)
```

**Tests**

<details>
<summary>Scenario: a row 30 columns wide, shown at 12 columns, shows 12</summary>

```gherkin
@test @proved @spotRowCut
Scenario: a row 30 columns wide, shown at 12 columns, shows 12
  Given a drawn row 30 columns wide and a width of 12
  When  shownWidth counts the columns shown
  Then  it returns 12
```

</details>

<details>
<summary>Scenario: a cut row can't show nothing</summary>

```gherkin
@test @refuted @refuteRowCut
Scenario: a cut row can't show nothing
  Given a drawn row 30 columns wide and a width of 12
  When  a test claims shownWidth returns 0
  Then  LemmaScript refuses that claim
```

</details>

</details>

## 20. `/pdd-graph`, `show --format graph`, `watch` → [`metroMap`](https://github.com/githubnext/pdd-kit/blob/f2c6f4c3c6108fd137136c2a93e606ae44171930/packages/core/src/progress/metro-map.ts#L2408-L2464)

- **Description:** Draws the metro map's cells and tones for the plan's stations, moves back and stage tags, at a width, in Unicode or ASCII.

### Formal Spec

<details>
<summary>Formal spec</summary>

[`metro-map.ts:2408-2464`](https://github.com/githubnext/pdd-kit/blob/f2c6f4c3c6108fd137136c2a93e606ae44171930/packages/core/src/progress/metro-map.ts#L2408-L2464)

```typescript
export function metroMap(stations: MapStation[], moves: MapMove[], tags: MapTag[], width: number, ascii: boolean): MetroDrawing {
  // Note: the moves come in their stations' order, as progressGroups lists them.
  //@ requires forall(k: nat, k + 1 < moves.length ==> moves[k].from <= moves[k + 1].from)
  // Every move leaves a station of the map
  //@ requires forall(k: nat, k < moves.length ==> (moves[k].from >= 0 && moves[k].from < stations.length))
  // Every move that isn't a fold goes back to a station of the map, and every station is one of the eight milestones
  //@ requires forall(k: nat, k < moves.length ==> (moves[k].fold || (moves[k].to >= 0 && moves[k].to < stations.length)))
  //@ requires forall(i: nat, i < stations.length ==> (stations[i].milestone >= 0 && stations[i].milestone < 8))
  // No row is wider than the width, and a plan with no stations draws nothing
  //@ ensures \result.cells.length === \result.tones.length && \result.cells.length === \result.owners.length
  //@ ensures forall(y: nat, y < \result.cells.length ==> (\result.cells[y].length <= (width > 0 ? width : 0) && \result.tones[y].length === \result.cells[y].length && \result.owners[y].length === \result.cells[y].length))
  //@ ensures stations.length === 0 ==> \result.cells.length === 0
  // Each station's mark stands at its column on its row's line, in its status's tone, wherever the map shows that cell and nothing overlaps
  // Each station's line is inside the map, and its column inside the width
  //@ ensures forall(i: nat, i < stations.length ==> (stationLine(\result.layout, i) >= 0 && stationLine(\result.layout, i) + 1 < \result.cells.length))
  //@ ensures width >= 1 ==> forall(i: nat, i < stations.length ==> (numberAt(\result.layout.stationX, i, 0) >= 0 && numberAt(\result.layout.stationX, i, 0) < width))
  // Unless parts overlap, every station is drawn once: its mark stands at its row's line and its column, in its status's tone, owned by its own mark command
  //@ ensures !\result.overlap ==> forall(i: nat, i < stations.length && width >= 1 ==> (cellAt(\result.cells, stationLine(\result.layout, i), numberAt(\result.layout.stationX, i, 0)) === stationMark(stations[i].status, ascii) && cellAt(\result.tones, stationLine(\result.layout, i), numberAt(\result.layout.stationX, i, 0)) === statusTone(stations[i].status) && ownerAt(\result.owners, stationLine(\result.layout, i), numberAt(\result.layout.stationX, i, 0)) === \result.commands.length - stations.length + i))
  // Unless parts overlap, every character a text writes stands in its cell, in its tone, owned by that text alone
  //@ ensures !\result.overlap ==> forall(c: nat, c < \result.commands.length && \result.commands[c].kind === "put" && !\result.commands[c].track && \result.commands[c].y >= 0 && \result.commands[c].y < \result.cells.length && \result.commands[c].x >= 0 ==> forall(k: nat, k < \result.commands[c].text.length && plainCell(\result.commands[c].text.slice(k, k + 1)) !== " " && \result.commands[c].x + k < width ==> (cellAt(\result.cells, \result.commands[c].y, \result.commands[c].x + k) === plainCell(\result.commands[c].text.slice(k, k + 1)) && cellAt(\result.tones, \result.commands[c].y, \result.commands[c].x + k) === paintCode(\result.commands[c], k) && ownerAt(\result.owners, \result.commands[c].y, \result.commands[c].x + k) === c)))
  // One command at most draws the selected item, and only its cells are in the selected tone
  //@ ensures forall(c: nat, c < \result.commands.length ==> (\result.commands[c].selected <==> c === \result.selected))
  //@ ensures forall(y: nat, forall(x: nat, y < \result.tones.length && x < \result.tones[y].length && \result.tones[y][x] === "S" ==> (\result.selected >= 0 && \result.selected < \result.commands.length && \result.commands[\result.selected].y === y && \result.commands[\result.selected].x <= x && x < \result.commands[\result.selected].x + \result.commands[\result.selected].text.length)))
  // The selected item is the first selected station's label, else the first selected move's text on its line
  //@ ensures selectedFrom(stations, 0) >= 0 ==> (\result.selected >= 0 && \result.selected < \result.commands.length && \result.commands[\result.selected].kind === "put" && \result.commands[\result.selected].x === numberAt(\result.layout.stationX, selectedFrom(stations, 0), 0) && \result.commands[\result.selected].y === stationLine(\result.layout, selectedFrom(stations, 0)) + 1 && \result.commands[\result.selected].text === cut(milestoneShortName(stations[selectedFrom(stations, 0)].milestone), labelRoom(width), ascii))
  //@ ensures (selectedFrom(stations, 0) < 0 && \result.selected >= 0) ==> (selectedMoveFrom(moves, 0) >= 0 && \result.commands[\result.selected].kind === "put" && \result.commands[\result.selected].y === numberAt(\result.layout.moveLine, selectedMoveFrom(moves, 0), 0))
  // The selected move's text is its words: a fold's or stub's text, naming where it went back to and when, cut to a stub's room, at its start; or a side track's label, whole, between its stations
  //@ ensures (selectedFrom(stations, 0) < 0 && \result.selected >= 0 && moveIsStub(\result.layout, moves[selectedMoveFrom(moves, 0)], selectedMoveFrom(moves, 0))) ==> (\result.commands[\result.selected].text === cut(moveTextFor(moves[selectedMoveFrom(moves, 0)], moves[selectedMoveFrom(moves, 0)].to >= 0 && moves[selectedMoveFrom(moves, 0)].to < stations.length ? stations[moves[selectedMoveFrom(moves, 0)].to].milestone : noStation, ascii), stubRoom(width), ascii) && \result.commands[\result.selected].x === numberAt(\result.layout.moveStart, selectedMoveFrom(moves, 0), numberAt(\result.layout.stationX, moves[selectedMoveFrom(moves, 0)].from, 0)))
  //@ ensures (selectedFrom(stations, 0) < 0 && \result.selected >= 0 && !moveIsStub(\result.layout, moves[selectedMoveFrom(moves, 0)], selectedMoveFrom(moves, 0))) ==> (\result.commands[\result.selected].text === cut(trackLabel(moves[selectedMoveFrom(moves, 0)].clock, ascii), mapGap - 1, ascii) && \result.commands[\result.selected].x > smaller(numberAt(\result.layout.stationX, moves[selectedMoveFrom(moves, 0)].from, 0), numberAt(\result.layout.stationX, moves[selectedMoveFrom(moves, 0)].to, 0)) && \result.commands[\result.selected].x + \result.commands[\result.selected].text.length <= larger(numberAt(\result.layout.stationX, moves[selectedMoveFrom(moves, 0)].from, 0), numberAt(\result.layout.stationX, moves[selectedMoveFrom(moves, 0)].to, 0)))
  // Whatever is selected shows: unless parts overlap, the first character of its text that isn't a space stands inside the map, in the selected tone
  //@ ensures (\result.selected >= 0 && !\result.overlap && width >= 1) ==> (\result.selected < \result.commands.length && cellAt(\result.cells, \result.commands[\result.selected].y, \result.commands[\result.selected].x + leadOf(\result.commands[\result.selected].text)) !== " " && cellAt(\result.tones, \result.commands[\result.selected].y, \result.commands[\result.selected].x + leadOf(\result.commands[\result.selected].text)) === "S")
  // Something is drawn selected exactly when a station or a move is selected
  //@ ensures \result.selected >= 0 <==> (selectedFrom(stations, 0) >= 0 || selectedMoveFrom(moves, 0) >= 0)
  // No cell holds a control character
  //@ ensures forall(y: nat, forall(x: nat, y < \result.cells.length && x < \result.cells[y].length ==> !isControl(\result.cells[y][x])))
  // Reading the map's rows in snake order visits the stations in milestone order, each at its column on a row that runs its way
  //@ ensures \result.layout.perRow >= 1 && \result.layout.stationRow.length === stations.length && \result.layout.stationSlot.length === stations.length && \result.layout.stationX.length === stations.length
  //@ ensures stations.length > 0 ==> (\result.layout.stationRow[0] === 0 && \result.layout.stationSlot[0] === 0)
  //@ ensures forall(i: nat, i + 1 < \result.layout.stationRow.length && i + 1 < \result.layout.stationSlot.length ==> ((\result.layout.stationRow[i + 1] === \result.layout.stationRow[i] && \result.layout.stationSlot[i + 1] === \result.layout.stationSlot[i] + 1) || (\result.layout.stationRow[i + 1] === \result.layout.stationRow[i] + 1 && \result.layout.stationSlot[i + 1] === 0)))
  //@ ensures forall(i: nat, i < \result.layout.stationSlot.length ==> (\result.layout.stationSlot[i] >= 0 && \result.layout.stationSlot[i] < \result.layout.perRow))
  //@ ensures forall(i: nat, i + 1 < \result.layout.stationRow.length && i + 1 < \result.layout.stationSlot.length ==> (\result.layout.stationRow[i + 1] === \result.layout.stationRow[i] + 1 ==> \result.layout.stationSlot[i] === \result.layout.perRow - 1))
  //@ ensures forall(i: nat, i < \result.layout.stationX.length && i < \result.layout.stationRow.length && i < \result.layout.stationSlot.length ==> \result.layout.stationX[i] === (\result.layout.narrow ? 0 : (\result.layout.stationRow[i] % 2 === 1 ? 2 + 12 * (\result.layout.perRow - 1 - \result.layout.stationSlot[i]) : 2 + 12 * \result.layout.stationSlot[i])))
  // A map narrower than 5 columns puts one station on each row; a wider one takes the choice its layout's flags pick
  //@ ensures \result.layout.narrow <==> width < 5
  //@ ensures \result.layout.narrow ==> \result.layout.perRow === 1
  //@ ensures \result.layout.fits.length === 7 && \result.layout.perRow === (\result.layout.narrow ? 1 : stationsPerRow(\result.layout.fits))
  //@ ensures (!\result.layout.narrow && \result.layout.perRow > 1) ==> \result.layout.turn + 1 <= width
  // Every station's notes, in order, one a line under its label: note k of station i is command 4 × i + k of the notes, at the station's column, k + 2 lines under its row's line, inside the map
  //@ ensures \result.commands.length >= 5 * stations.length
  //@ ensures forall(i: nat, forall(k: nat, i < stations.length && k < notesUnder(stations[i]) ==> (commandAt(\result.commands, \result.commands.length - 5 * stations.length + 4 * i + k).kind === "put" && !commandAt(\result.commands, \result.commands.length - 5 * stations.length + 4 * i + k).track && commandAt(\result.commands, \result.commands.length - 5 * stations.length + 4 * i + k).x === numberAt(\result.layout.stationX, i, 0) && commandAt(\result.commands, \result.commands.length - 5 * stations.length + 4 * i + k).y === stationLine(\result.layout, i) + 2 + k && stationLine(\result.layout, i) + 2 + k < \result.cells.length && commandAt(\result.commands, \result.commands.length - 5 * stations.length + 4 * i + k).text === noteShown(stations[i], k, labelRoom(width), ascii))))
  // Unless parts overlap, each note's characters stand in their cells, in the note's tone
  //@ ensures !\result.overlap ==> forall(i: nat, forall(k: nat, forall(j: nat, i < stations.length && k < notesUnder(stations[i]) && j < noteShown(stations[i], k, labelRoom(width), ascii).length && plainCell(noteShown(stations[i], k, labelRoom(width), ascii).slice(j, j + 1)) !== " " && numberAt(\result.layout.stationX, i, 0) + j < width ==> (cellAt(\result.cells, stationLine(\result.layout, i) + 2 + k, numberAt(\result.layout.stationX, i, 0) + j) === plainCell(noteShown(stations[i], k, labelRoom(width), ascii).slice(j, j + 1)) && cellAt(\result.tones, stationLine(\result.layout, i) + 2 + k, numberAt(\result.layout.stationX, i, 0) + j) === noteTone(stations[i], k)))))
  // Each row's lines exist: its segments, each into the next station on the row's line, solid and in the done tone exactly when the run reached it; the turn into the row; and the turn out of it
  //@ ensures \result.rowLineStart.length === \result.layout.rowStart.length && \result.rowEnd.length === \result.layout.rowStart.length
  //@ ensures forall(r: nat, forall(c: nat, r < \result.layout.rowStart.length && c < (numberAt(\result.layout.rowSize, r, 0) >= 1 ? numberAt(\result.layout.rowSize, r, 0) - 1 : 0) ==> (commandAt(\result.commands, numberAt(\result.rowLineStart, r, 0) + c).kind === "put" && commandAt(\result.commands, numberAt(\result.rowLineStart, r, 0) + c).track && commandAt(\result.commands, numberAt(\result.rowLineStart, r, 0) + c).y === numberAt(\result.layout.rowLine, r, 0) && commandAt(\result.commands, numberAt(\result.rowLineStart, r, 0) + c).x === smaller(numberAt(\result.layout.stationX, numberAt(\result.layout.rowStart, r, 0) + c, 0), numberAt(\result.layout.stationX, numberAt(\result.layout.rowStart, r, 0) + c + 1, 0)) + 1 && commandAt(\result.commands, numberAt(\result.rowLineStart, r, 0) + c).text === segmentText(reachedAt(stations, numberAt(\result.layout.rowStart, r, 0) + c + 1), r % 2 === 1, ascii) && commandAt(\result.commands, numberAt(\result.rowLineStart, r, 0) + c).tones === repeated(reachedAt(stations, numberAt(\result.layout.rowStart, r, 0) + c + 1) ? "d" : "m", commandAt(\result.commands, numberAt(\result.rowLineStart, r, 0) + c).text.length))))
  //@ ensures forall(r: nat, r < \result.layout.rowStart.length && r >= 1 && !\result.layout.narrow ==> (commandAt(\result.commands, numberAt(\result.rowLineStart, r, 0) + (numberAt(\result.layout.rowSize, r, 0) >= 1 ? numberAt(\result.layout.rowSize, r, 0) - 1 : 0)).kind === "put" && commandAt(\result.commands, numberAt(\result.rowLineStart, r, 0) + (numberAt(\result.layout.rowSize, r, 0) >= 1 ? numberAt(\result.layout.rowSize, r, 0) - 1 : 0)).track && commandAt(\result.commands, numberAt(\result.rowLineStart, r, 0) + (numberAt(\result.layout.rowSize, r, 0) >= 1 ? numberAt(\result.layout.rowSize, r, 0) - 1 : 0)).y === numberAt(\result.layout.rowLine, r, 0) && commandAt(\result.commands, numberAt(\result.rowLineStart, r, 0) + (numberAt(\result.layout.rowSize, r, 0) >= 1 ? numberAt(\result.layout.rowSize, r, 0) - 1 : 0)).tones === repeated(reachedAt(stations, numberAt(\result.layout.rowStart, r, 0)) ? "d" : "m", commandAt(\result.commands, numberAt(\result.rowLineStart, r, 0) + (numberAt(\result.layout.rowSize, r, 0) >= 1 ? numberAt(\result.layout.rowSize, r, 0) - 1 : 0)).text.length)))
  //@ ensures forall(r: nat, r + 1 < \result.layout.rowStart.length && !\result.layout.narrow ==> (commandAt(\result.commands, numberAt(\result.rowEnd, r, 0)).kind === "put" && commandAt(\result.commands, numberAt(\result.rowEnd, r, 0)).track && commandAt(\result.commands, numberAt(\result.rowEnd, r, 0)).y === numberAt(\result.layout.rowLine, r, 0) && commandAt(\result.commands, numberAt(\result.rowEnd, r, 0)).tones === repeated(reachedAt(stations, numberAt(\result.layout.rowStart, r + 1, 0)) ? "d" : "m", commandAt(\result.commands, numberAt(\result.rowEnd, r, 0)).text.length)))
```

</details>

### Invariants

<details>
<summary>No row is wider than the width, and a plan with no stations draws nothing</summary>

```mermaid
flowchart LR
  s{"any station?"} -- no --> e["no row"]
  s -- yes --> r["rows, each at most the width"]
```

**Caption:** The map's rows never pass the width; a width of 0 or less gives empty rows. Every row's tones and owners have one entry per cell.

**Formal spec**

[`metro-map.ts:2408-2464`](https://github.com/githubnext/pdd-kit/blob/f2c6f4c3c6108fd137136c2a93e606ae44171930/packages/core/src/progress/metro-map.ts#L2408-L2464)

```typescript
export function metroMap(stations: MapStation[], moves: MapMove[], tags: MapTag[], width: number, ascii: boolean): MetroDrawing {
  // Note: the moves come in their stations' order, as progressGroups lists them.
  //@ requires forall(k: nat, k + 1 < moves.length ==> moves[k].from <= moves[k + 1].from)
  // Every move leaves a station of the map
  //@ requires forall(k: nat, k < moves.length ==> (moves[k].from >= 0 && moves[k].from < stations.length))
  // Every move that isn't a fold goes back to a station of the map, and every station is one of the eight milestones
  //@ requires forall(k: nat, k < moves.length ==> (moves[k].fold || (moves[k].to >= 0 && moves[k].to < stations.length)))
  //@ requires forall(i: nat, i < stations.length ==> (stations[i].milestone >= 0 && stations[i].milestone < 8))
  // No row is wider than the width, and a plan with no stations draws nothing
  //@ ensures \result.cells.length === \result.tones.length && \result.cells.length === \result.owners.length
  //@ ensures forall(y: nat, y < \result.cells.length ==> (\result.cells[y].length <= (width > 0 ? width : 0) && \result.tones[y].length === \result.cells[y].length && \result.owners[y].length === \result.cells[y].length))
  //@ ensures stations.length === 0 ==> \result.cells.length === 0
  //@ ensures forall(i: nat, i < stations.length ==> (stationLine(\result.layout, i) >= 0 && stationLine(\result.layout, i) + 1 < \result.cells.length))
  //@ ensures width >= 1 ==> forall(i: nat, i < stations.length ==> (numberAt(\result.layout.stationX, i, 0) >= 0 && numberAt(\result.layout.stationX, i, 0) < width))
  //@ ensures !\result.overlap ==> forall(i: nat, i < stations.length && width >= 1 ==> (cellAt(\result.cells, stationLine(\result.layout, i), numberAt(\result.layout.stationX, i, 0)) === stationMark(stations[i].status, ascii) && cellAt(\result.tones, stationLine(\result.layout, i), numberAt(\result.layout.stationX, i, 0)) === statusTone(stations[i].status) && ownerAt(\result.owners, stationLine(\result.layout, i), numberAt(\result.layout.stationX, i, 0)) === \result.commands.length - stations.length + i))
  //@ ensures !\result.overlap ==> forall(c: nat, c < \result.commands.length && \result.commands[c].kind === "put" && !\result.commands[c].track && \result.commands[c].y >= 0 && \result.commands[c].y < \result.cells.length && \result.commands[c].x >= 0 ==> forall(k: nat, k < \result.commands[c].text.length && plainCell(\result.commands[c].text.slice(k, k + 1)) !== " " && \result.commands[c].x + k < width ==> (cellAt(\result.cells, \result.commands[c].y, \result.commands[c].x + k) === plainCell(\result.commands[c].text.slice(k, k + 1)) && cellAt(\result.tones, \result.commands[c].y, \result.commands[c].x + k) === paintCode(\result.commands[c], k) && ownerAt(\result.owners, \result.commands[c].y, \result.commands[c].x + k) === c)))
  //@ ensures forall(c: nat, c < \result.commands.length ==> (\result.commands[c].selected <==> c === \result.selected))
  //@ ensures forall(y: nat, forall(x: nat, y < \result.tones.length && x < \result.tones[y].length && \result.tones[y][x] === "S" ==> (\result.selected >= 0 && \result.selected < \result.commands.length && \result.commands[\result.selected].y === y && \result.commands[\result.selected].x <= x && x < \result.commands[\result.selected].x + \result.commands[\result.selected].text.length)))
  //@ ensures selectedFrom(stations, 0) >= 0 ==> (\result.selected >= 0 && \result.selected < \result.commands.length && \result.commands[\result.selected].kind === "put" && \result.commands[\result.selected].x === numberAt(\result.layout.stationX, selectedFrom(stations, 0), 0) && \result.commands[\result.selected].y === stationLine(\result.layout, selectedFrom(stations, 0)) + 1 && \result.commands[\result.selected].text === cut(milestoneShortName(stations[selectedFrom(stations, 0)].milestone), labelRoom(width), ascii))
  //@ ensures (selectedFrom(stations, 0) < 0 && \result.selected >= 0) ==> (selectedMoveFrom(moves, 0) >= 0 && \result.commands[\result.selected].kind === "put" && \result.commands[\result.selected].y === numberAt(\result.layout.moveLine, selectedMoveFrom(moves, 0), 0))
  //@ ensures (selectedFrom(stations, 0) < 0 && \result.selected >= 0 && moveIsStub(\result.layout, moves[selectedMoveFrom(moves, 0)], selectedMoveFrom(moves, 0))) ==> (\result.commands[\result.selected].text === cut(moveTextFor(moves[selectedMoveFrom(moves, 0)], moves[selectedMoveFrom(moves, 0)].to >= 0 && moves[selectedMoveFrom(moves, 0)].to < stations.length ? stations[moves[selectedMoveFrom(moves, 0)].to].milestone : noStation, ascii), stubRoom(width), ascii) && \result.commands[\result.selected].x === numberAt(\result.layout.moveStart, selectedMoveFrom(moves, 0), numberAt(\result.layout.stationX, moves[selectedMoveFrom(moves, 0)].from, 0)))
  //@ ensures (selectedFrom(stations, 0) < 0 && \result.selected >= 0 && !moveIsStub(\result.layout, moves[selectedMoveFrom(moves, 0)], selectedMoveFrom(moves, 0))) ==> (\result.commands[\result.selected].text === cut(trackLabel(moves[selectedMoveFrom(moves, 0)].clock, ascii), mapGap - 1, ascii) && \result.commands[\result.selected].x > smaller(numberAt(\result.layout.stationX, moves[selectedMoveFrom(moves, 0)].from, 0), numberAt(\result.layout.stationX, moves[selectedMoveFrom(moves, 0)].to, 0)) && \result.commands[\result.selected].x + \result.commands[\result.selected].text.length <= larger(numberAt(\result.layout.stationX, moves[selectedMoveFrom(moves, 0)].from, 0), numberAt(\result.layout.stationX, moves[selectedMoveFrom(moves, 0)].to, 0)))
  //@ ensures (\result.selected >= 0 && !\result.overlap && width >= 1) ==> (\result.selected < \result.commands.length && cellAt(\result.cells, \result.commands[\result.selected].y, \result.commands[\result.selected].x + leadOf(\result.commands[\result.selected].text)) !== " " && cellAt(\result.tones, \result.commands[\result.selected].y, \result.commands[\result.selected].x + leadOf(\result.commands[\result.selected].text)) === "S")
  //@ ensures \result.selected >= 0 <==> (selectedFrom(stations, 0) >= 0 || selectedMoveFrom(moves, 0) >= 0)
  //@ ensures forall(y: nat, forall(x: nat, y < \result.cells.length && x < \result.cells[y].length ==> !isControl(\result.cells[y][x])))
  //@ ensures \result.layout.perRow >= 1 && \result.layout.stationRow.length === stations.length && \result.layout.stationSlot.length === stations.length && \result.layout.stationX.length === stations.length
  //@ ensures stations.length > 0 ==> (\result.layout.stationRow[0] === 0 && \result.layout.stationSlot[0] === 0)
  //@ ensures forall(i: nat, i + 1 < \result.layout.stationRow.length && i + 1 < \result.layout.stationSlot.length ==> ((\result.layout.stationRow[i + 1] === \result.layout.stationRow[i] && \result.layout.stationSlot[i + 1] === \result.layout.stationSlot[i] + 1) || (\result.layout.stationRow[i + 1] === \result.layout.stationRow[i] + 1 && \result.layout.stationSlot[i + 1] === 0)))
  //@ ensures forall(i: nat, i < \result.layout.stationSlot.length ==> (\result.layout.stationSlot[i] >= 0 && \result.layout.stationSlot[i] < \result.layout.perRow))
  //@ ensures forall(i: nat, i + 1 < \result.layout.stationRow.length && i + 1 < \result.layout.stationSlot.length ==> (\result.layout.stationRow[i + 1] === \result.layout.stationRow[i] + 1 ==> \result.layout.stationSlot[i] === \result.layout.perRow - 1))
  //@ ensures forall(i: nat, i < \result.layout.stationX.length && i < \result.layout.stationRow.length && i < \result.layout.stationSlot.length ==> \result.layout.stationX[i] === (\result.layout.narrow ? 0 : (\result.layout.stationRow[i] % 2 === 1 ? 2 + 12 * (\result.layout.perRow - 1 - \result.layout.stationSlot[i]) : 2 + 12 * \result.layout.stationSlot[i])))
  //@ ensures \result.layout.narrow <==> width < 5
  //@ ensures \result.layout.narrow ==> \result.layout.perRow === 1
  //@ ensures \result.layout.fits.length === 7 && \result.layout.perRow === (\result.layout.narrow ? 1 : stationsPerRow(\result.layout.fits))
  //@ ensures (!\result.layout.narrow && \result.layout.perRow > 1) ==> \result.layout.turn + 1 <= width
  //@ ensures \result.commands.length >= 5 * stations.length
  //@ ensures forall(i: nat, forall(k: nat, i < stations.length && k < notesUnder(stations[i]) ==> (commandAt(\result.commands, \result.commands.length - 5 * stations.length + 4 * i + k).kind === "put" && !commandAt(\result.commands, \result.commands.length - 5 * stations.length + 4 * i + k).track && commandAt(\result.commands, \result.commands.length - 5 * stations.length + 4 * i + k).x === numberAt(\result.layout.stationX, i, 0) && commandAt(\result.commands, \result.commands.length - 5 * stations.length + 4 * i + k).y === stationLine(\result.layout, i) + 2 + k && stationLine(\result.layout, i) + 2 + k < \result.cells.length && commandAt(\result.commands, \result.commands.length - 5 * stations.length + 4 * i + k).text === noteShown(stations[i], k, labelRoom(width), ascii))))
  //@ ensures !\result.overlap ==> forall(i: nat, forall(k: nat, forall(j: nat, i < stations.length && k < notesUnder(stations[i]) && j < noteShown(stations[i], k, labelRoom(width), ascii).length && plainCell(noteShown(stations[i], k, labelRoom(width), ascii).slice(j, j + 1)) !== " " && numberAt(\result.layout.stationX, i, 0) + j < width ==> (cellAt(\result.cells, stationLine(\result.layout, i) + 2 + k, numberAt(\result.layout.stationX, i, 0) + j) === plainCell(noteShown(stations[i], k, labelRoom(width), ascii).slice(j, j + 1)) && cellAt(\result.tones, stationLine(\result.layout, i) + 2 + k, numberAt(\result.layout.stationX, i, 0) + j) === noteTone(stations[i], k)))))
  //@ ensures \result.rowLineStart.length === \result.layout.rowStart.length && \result.rowEnd.length === \result.layout.rowStart.length
  //@ ensures forall(r: nat, forall(c: nat, r < \result.layout.rowStart.length && c < (numberAt(\result.layout.rowSize, r, 0) >= 1 ? numberAt(\result.layout.rowSize, r, 0) - 1 : 0) ==> (commandAt(\result.commands, numberAt(\result.rowLineStart, r, 0) + c).kind === "put" && commandAt(\result.commands, numberAt(\result.rowLineStart, r, 0) + c).track && commandAt(\result.commands, numberAt(\result.rowLineStart, r, 0) + c).y === numberAt(\result.layout.rowLine, r, 0) && commandAt(\result.commands, numberAt(\result.rowLineStart, r, 0) + c).x === smaller(numberAt(\result.layout.stationX, numberAt(\result.layout.rowStart, r, 0) + c, 0), numberAt(\result.layout.stationX, numberAt(\result.layout.rowStart, r, 0) + c + 1, 0)) + 1 && commandAt(\result.commands, numberAt(\result.rowLineStart, r, 0) + c).text === segmentText(reachedAt(stations, numberAt(\result.layout.rowStart, r, 0) + c + 1), r % 2 === 1, ascii) && commandAt(\result.commands, numberAt(\result.rowLineStart, r, 0) + c).tones === repeated(reachedAt(stations, numberAt(\result.layout.rowStart, r, 0) + c + 1) ? "d" : "m", commandAt(\result.commands, numberAt(\result.rowLineStart, r, 0) + c).text.length))))
  //@ ensures forall(r: nat, r < \result.layout.rowStart.length && r >= 1 && !\result.layout.narrow ==> (commandAt(\result.commands, numberAt(\result.rowLineStart, r, 0) + (numberAt(\result.layout.rowSize, r, 0) >= 1 ? numberAt(\result.layout.rowSize, r, 0) - 1 : 0)).kind === "put" && commandAt(\result.commands, numberAt(\result.rowLineStart, r, 0) + (numberAt(\result.layout.rowSize, r, 0) >= 1 ? numberAt(\result.layout.rowSize, r, 0) - 1 : 0)).track && commandAt(\result.commands, numberAt(\result.rowLineStart, r, 0) + (numberAt(\result.layout.rowSize, r, 0) >= 1 ? numberAt(\result.layout.rowSize, r, 0) - 1 : 0)).y === numberAt(\result.layout.rowLine, r, 0) && commandAt(\result.commands, numberAt(\result.rowLineStart, r, 0) + (numberAt(\result.layout.rowSize, r, 0) >= 1 ? numberAt(\result.layout.rowSize, r, 0) - 1 : 0)).tones === repeated(reachedAt(stations, numberAt(\result.layout.rowStart, r, 0)) ? "d" : "m", commandAt(\result.commands, numberAt(\result.rowLineStart, r, 0) + (numberAt(\result.layout.rowSize, r, 0) >= 1 ? numberAt(\result.layout.rowSize, r, 0) - 1 : 0)).text.length)))
  //@ ensures forall(r: nat, r + 1 < \result.layout.rowStart.length && !\result.layout.narrow ==> (commandAt(\result.commands, numberAt(\result.rowEnd, r, 0)).kind === "put" && commandAt(\result.commands, numberAt(\result.rowEnd, r, 0)).track && commandAt(\result.commands, numberAt(\result.rowEnd, r, 0)).y === numberAt(\result.layout.rowLine, r, 0) && commandAt(\result.commands, numberAt(\result.rowEnd, r, 0)).tones === repeated(reachedAt(stations, numberAt(\result.layout.rowStart, r + 1, 0)) ? "d" : "m", commandAt(\result.commands, numberAt(\result.rowEnd, r, 0)).text.length)))
```

**Tests**

<details>
<summary>Scenario: a plan with no stations draws no lines</summary>

```gherkin
@test @proved @spotEmptyMap
Scenario: a plan with no stations draws no lines
  Given no station, at 40 columns
  When  metroMap draws the map
  Then  it returns 0 rows
```

</details>

<details>
<summary>Scenario: an empty plan never draws a line</summary>

```gherkin
@test @refuted @refuteEmptyMap
Scenario: an empty plan never draws a line
  Given no station, at 40 columns
  When  a test claims it returns 1 row
  Then  LemmaScript refuses that claim
```

</details>

<details>
<summary>Scenario: every line of the map fits its width, at every width from 1 to 120, in Unicode and ASCII</summary>

```gherkin
@unit @passed
Scenario: every line of the map fits its width, at every width from 1 to 120, in Unicode and ASCII
  Given the fixture runs
  When  metroRows draws each at every width from 1 to 120, in both styles
  Then  no line is wider than its width
```

</details>

Still open: does this contract survive the fourth review of metro-map.ts, which is in review and may change its contracts? Until someone answers, the plan assumes it stays as written here

</details>

<details>
<summary>Each station's mark stands at its column on its row's line, in its status's tone, wherever the map shows that cell and nothing overlaps</summary>

```mermaid
flowchart LR
  a["✓ intent"] === b["● contracts"] === c["○ reviewers"] -.- d["○ plan"]
```

**Caption:** Each mark stands at its station's column on its row's line: ✓ done in green, ● now in orange, ○ to do dimmed, ✗ stopped in red. The tone repeats what the mark says.

**Formal spec**

[`metro-map.ts:2408-2464`](https://github.com/githubnext/pdd-kit/blob/f2c6f4c3c6108fd137136c2a93e606ae44171930/packages/core/src/progress/metro-map.ts#L2408-L2464)

```typescript
export function metroMap(stations: MapStation[], moves: MapMove[], tags: MapTag[], width: number, ascii: boolean): MetroDrawing {
  // Note: the moves come in their stations' order, as progressGroups lists them.
  //@ requires forall(k: nat, k + 1 < moves.length ==> moves[k].from <= moves[k + 1].from)
  // Every move leaves a station of the map
  //@ requires forall(k: nat, k < moves.length ==> (moves[k].from >= 0 && moves[k].from < stations.length))
  // Every move that isn't a fold goes back to a station of the map, and every station is one of the eight milestones
  //@ requires forall(k: nat, k < moves.length ==> (moves[k].fold || (moves[k].to >= 0 && moves[k].to < stations.length)))
  //@ requires forall(i: nat, i < stations.length ==> (stations[i].milestone >= 0 && stations[i].milestone < 8))
  //@ ensures \result.cells.length === \result.tones.length && \result.cells.length === \result.owners.length
  //@ ensures forall(y: nat, y < \result.cells.length ==> (\result.cells[y].length <= (width > 0 ? width : 0) && \result.tones[y].length === \result.cells[y].length && \result.owners[y].length === \result.cells[y].length))
  //@ ensures stations.length === 0 ==> \result.cells.length === 0
  // Each station's mark stands at its column on its row's line, in its status's tone, wherever the map shows that cell and nothing overlaps
  //@ ensures forall(i: nat, i < stations.length ==> (stationLine(\result.layout, i) >= 0 && stationLine(\result.layout, i) + 1 < \result.cells.length))
  //@ ensures width >= 1 ==> forall(i: nat, i < stations.length ==> (numberAt(\result.layout.stationX, i, 0) >= 0 && numberAt(\result.layout.stationX, i, 0) < width))
  //@ ensures !\result.overlap ==> forall(i: nat, i < stations.length && width >= 1 ==> (cellAt(\result.cells, stationLine(\result.layout, i), numberAt(\result.layout.stationX, i, 0)) === stationMark(stations[i].status, ascii) && cellAt(\result.tones, stationLine(\result.layout, i), numberAt(\result.layout.stationX, i, 0)) === statusTone(stations[i].status) && ownerAt(\result.owners, stationLine(\result.layout, i), numberAt(\result.layout.stationX, i, 0)) === \result.commands.length - stations.length + i))
  //@ ensures !\result.overlap ==> forall(c: nat, c < \result.commands.length && \result.commands[c].kind === "put" && !\result.commands[c].track && \result.commands[c].y >= 0 && \result.commands[c].y < \result.cells.length && \result.commands[c].x >= 0 ==> forall(k: nat, k < \result.commands[c].text.length && plainCell(\result.commands[c].text.slice(k, k + 1)) !== " " && \result.commands[c].x + k < width ==> (cellAt(\result.cells, \result.commands[c].y, \result.commands[c].x + k) === plainCell(\result.commands[c].text.slice(k, k + 1)) && cellAt(\result.tones, \result.commands[c].y, \result.commands[c].x + k) === paintCode(\result.commands[c], k) && ownerAt(\result.owners, \result.commands[c].y, \result.commands[c].x + k) === c)))
  //@ ensures forall(c: nat, c < \result.commands.length ==> (\result.commands[c].selected <==> c === \result.selected))
  //@ ensures forall(y: nat, forall(x: nat, y < \result.tones.length && x < \result.tones[y].length && \result.tones[y][x] === "S" ==> (\result.selected >= 0 && \result.selected < \result.commands.length && \result.commands[\result.selected].y === y && \result.commands[\result.selected].x <= x && x < \result.commands[\result.selected].x + \result.commands[\result.selected].text.length)))
  //@ ensures selectedFrom(stations, 0) >= 0 ==> (\result.selected >= 0 && \result.selected < \result.commands.length && \result.commands[\result.selected].kind === "put" && \result.commands[\result.selected].x === numberAt(\result.layout.stationX, selectedFrom(stations, 0), 0) && \result.commands[\result.selected].y === stationLine(\result.layout, selectedFrom(stations, 0)) + 1 && \result.commands[\result.selected].text === cut(milestoneShortName(stations[selectedFrom(stations, 0)].milestone), labelRoom(width), ascii))
  //@ ensures (selectedFrom(stations, 0) < 0 && \result.selected >= 0) ==> (selectedMoveFrom(moves, 0) >= 0 && \result.commands[\result.selected].kind === "put" && \result.commands[\result.selected].y === numberAt(\result.layout.moveLine, selectedMoveFrom(moves, 0), 0))
  //@ ensures (selectedFrom(stations, 0) < 0 && \result.selected >= 0 && moveIsStub(\result.layout, moves[selectedMoveFrom(moves, 0)], selectedMoveFrom(moves, 0))) ==> (\result.commands[\result.selected].text === cut(moveTextFor(moves[selectedMoveFrom(moves, 0)], moves[selectedMoveFrom(moves, 0)].to >= 0 && moves[selectedMoveFrom(moves, 0)].to < stations.length ? stations[moves[selectedMoveFrom(moves, 0)].to].milestone : noStation, ascii), stubRoom(width), ascii) && \result.commands[\result.selected].x === numberAt(\result.layout.moveStart, selectedMoveFrom(moves, 0), numberAt(\result.layout.stationX, moves[selectedMoveFrom(moves, 0)].from, 0)))
  //@ ensures (selectedFrom(stations, 0) < 0 && \result.selected >= 0 && !moveIsStub(\result.layout, moves[selectedMoveFrom(moves, 0)], selectedMoveFrom(moves, 0))) ==> (\result.commands[\result.selected].text === cut(trackLabel(moves[selectedMoveFrom(moves, 0)].clock, ascii), mapGap - 1, ascii) && \result.commands[\result.selected].x > smaller(numberAt(\result.layout.stationX, moves[selectedMoveFrom(moves, 0)].from, 0), numberAt(\result.layout.stationX, moves[selectedMoveFrom(moves, 0)].to, 0)) && \result.commands[\result.selected].x + \result.commands[\result.selected].text.length <= larger(numberAt(\result.layout.stationX, moves[selectedMoveFrom(moves, 0)].from, 0), numberAt(\result.layout.stationX, moves[selectedMoveFrom(moves, 0)].to, 0)))
  //@ ensures (\result.selected >= 0 && !\result.overlap && width >= 1) ==> (\result.selected < \result.commands.length && cellAt(\result.cells, \result.commands[\result.selected].y, \result.commands[\result.selected].x + leadOf(\result.commands[\result.selected].text)) !== " " && cellAt(\result.tones, \result.commands[\result.selected].y, \result.commands[\result.selected].x + leadOf(\result.commands[\result.selected].text)) === "S")
  //@ ensures \result.selected >= 0 <==> (selectedFrom(stations, 0) >= 0 || selectedMoveFrom(moves, 0) >= 0)
  //@ ensures forall(y: nat, forall(x: nat, y < \result.cells.length && x < \result.cells[y].length ==> !isControl(\result.cells[y][x])))
  //@ ensures \result.layout.perRow >= 1 && \result.layout.stationRow.length === stations.length && \result.layout.stationSlot.length === stations.length && \result.layout.stationX.length === stations.length
  //@ ensures stations.length > 0 ==> (\result.layout.stationRow[0] === 0 && \result.layout.stationSlot[0] === 0)
  //@ ensures forall(i: nat, i + 1 < \result.layout.stationRow.length && i + 1 < \result.layout.stationSlot.length ==> ((\result.layout.stationRow[i + 1] === \result.layout.stationRow[i] && \result.layout.stationSlot[i + 1] === \result.layout.stationSlot[i] + 1) || (\result.layout.stationRow[i + 1] === \result.layout.stationRow[i] + 1 && \result.layout.stationSlot[i + 1] === 0)))
  //@ ensures forall(i: nat, i < \result.layout.stationSlot.length ==> (\result.layout.stationSlot[i] >= 0 && \result.layout.stationSlot[i] < \result.layout.perRow))
  //@ ensures forall(i: nat, i + 1 < \result.layout.stationRow.length && i + 1 < \result.layout.stationSlot.length ==> (\result.layout.stationRow[i + 1] === \result.layout.stationRow[i] + 1 ==> \result.layout.stationSlot[i] === \result.layout.perRow - 1))
  //@ ensures forall(i: nat, i < \result.layout.stationX.length && i < \result.layout.stationRow.length && i < \result.layout.stationSlot.length ==> \result.layout.stationX[i] === (\result.layout.narrow ? 0 : (\result.layout.stationRow[i] % 2 === 1 ? 2 + 12 * (\result.layout.perRow - 1 - \result.layout.stationSlot[i]) : 2 + 12 * \result.layout.stationSlot[i])))
  //@ ensures \result.layout.narrow <==> width < 5
  //@ ensures \result.layout.narrow ==> \result.layout.perRow === 1
  //@ ensures \result.layout.fits.length === 7 && \result.layout.perRow === (\result.layout.narrow ? 1 : stationsPerRow(\result.layout.fits))
  //@ ensures (!\result.layout.narrow && \result.layout.perRow > 1) ==> \result.layout.turn + 1 <= width
  //@ ensures \result.commands.length >= 5 * stations.length
  //@ ensures forall(i: nat, forall(k: nat, i < stations.length && k < notesUnder(stations[i]) ==> (commandAt(\result.commands, \result.commands.length - 5 * stations.length + 4 * i + k).kind === "put" && !commandAt(\result.commands, \result.commands.length - 5 * stations.length + 4 * i + k).track && commandAt(\result.commands, \result.commands.length - 5 * stations.length + 4 * i + k).x === numberAt(\result.layout.stationX, i, 0) && commandAt(\result.commands, \result.commands.length - 5 * stations.length + 4 * i + k).y === stationLine(\result.layout, i) + 2 + k && stationLine(\result.layout, i) + 2 + k < \result.cells.length && commandAt(\result.commands, \result.commands.length - 5 * stations.length + 4 * i + k).text === noteShown(stations[i], k, labelRoom(width), ascii))))
  //@ ensures !\result.overlap ==> forall(i: nat, forall(k: nat, forall(j: nat, i < stations.length && k < notesUnder(stations[i]) && j < noteShown(stations[i], k, labelRoom(width), ascii).length && plainCell(noteShown(stations[i], k, labelRoom(width), ascii).slice(j, j + 1)) !== " " && numberAt(\result.layout.stationX, i, 0) + j < width ==> (cellAt(\result.cells, stationLine(\result.layout, i) + 2 + k, numberAt(\result.layout.stationX, i, 0) + j) === plainCell(noteShown(stations[i], k, labelRoom(width), ascii).slice(j, j + 1)) && cellAt(\result.tones, stationLine(\result.layout, i) + 2 + k, numberAt(\result.layout.stationX, i, 0) + j) === noteTone(stations[i], k)))))
  //@ ensures \result.rowLineStart.length === \result.layout.rowStart.length && \result.rowEnd.length === \result.layout.rowStart.length
  //@ ensures forall(r: nat, forall(c: nat, r < \result.layout.rowStart.length && c < (numberAt(\result.layout.rowSize, r, 0) >= 1 ? numberAt(\result.layout.rowSize, r, 0) - 1 : 0) ==> (commandAt(\result.commands, numberAt(\result.rowLineStart, r, 0) + c).kind === "put" && commandAt(\result.commands, numberAt(\result.rowLineStart, r, 0) + c).track && commandAt(\result.commands, numberAt(\result.rowLineStart, r, 0) + c).y === numberAt(\result.layout.rowLine, r, 0) && commandAt(\result.commands, numberAt(\result.rowLineStart, r, 0) + c).x === smaller(numberAt(\result.layout.stationX, numberAt(\result.layout.rowStart, r, 0) + c, 0), numberAt(\result.layout.stationX, numberAt(\result.layout.rowStart, r, 0) + c + 1, 0)) + 1 && commandAt(\result.commands, numberAt(\result.rowLineStart, r, 0) + c).text === segmentText(reachedAt(stations, numberAt(\result.layout.rowStart, r, 0) + c + 1), r % 2 === 1, ascii) && commandAt(\result.commands, numberAt(\result.rowLineStart, r, 0) + c).tones === repeated(reachedAt(stations, numberAt(\result.layout.rowStart, r, 0) + c + 1) ? "d" : "m", commandAt(\result.commands, numberAt(\result.rowLineStart, r, 0) + c).text.length))))
  //@ ensures forall(r: nat, r < \result.layout.rowStart.length && r >= 1 && !\result.layout.narrow ==> (commandAt(\result.commands, numberAt(\result.rowLineStart, r, 0) + (numberAt(\result.layout.rowSize, r, 0) >= 1 ? numberAt(\result.layout.rowSize, r, 0) - 1 : 0)).kind === "put" && commandAt(\result.commands, numberAt(\result.rowLineStart, r, 0) + (numberAt(\result.layout.rowSize, r, 0) >= 1 ? numberAt(\result.layout.rowSize, r, 0) - 1 : 0)).track && commandAt(\result.commands, numberAt(\result.rowLineStart, r, 0) + (numberAt(\result.layout.rowSize, r, 0) >= 1 ? numberAt(\result.layout.rowSize, r, 0) - 1 : 0)).y === numberAt(\result.layout.rowLine, r, 0) && commandAt(\result.commands, numberAt(\result.rowLineStart, r, 0) + (numberAt(\result.layout.rowSize, r, 0) >= 1 ? numberAt(\result.layout.rowSize, r, 0) - 1 : 0)).tones === repeated(reachedAt(stations, numberAt(\result.layout.rowStart, r, 0)) ? "d" : "m", commandAt(\result.commands, numberAt(\result.rowLineStart, r, 0) + (numberAt(\result.layout.rowSize, r, 0) >= 1 ? numberAt(\result.layout.rowSize, r, 0) - 1 : 0)).text.length)))
  //@ ensures forall(r: nat, r + 1 < \result.layout.rowStart.length && !\result.layout.narrow ==> (commandAt(\result.commands, numberAt(\result.rowEnd, r, 0)).kind === "put" && commandAt(\result.commands, numberAt(\result.rowEnd, r, 0)).track && commandAt(\result.commands, numberAt(\result.rowEnd, r, 0)).y === numberAt(\result.layout.rowLine, r, 0) && commandAt(\result.commands, numberAt(\result.rowEnd, r, 0)).tones === repeated(reachedAt(stations, numberAt(\result.layout.rowStart, r + 1, 0)) ? "d" : "m", commandAt(\result.commands, numberAt(\result.rowEnd, r, 0)).text.length)))
```

**Tests**

<details>
<summary>Scenario: the map draws the second station's mark at its row and column</summary>

```gherkin
@test @proved @spotMapMark
Scenario: the map draws the second station's mark at its row and column
  Given intent done and the contracts now, at 40 columns
  When  metroMap draws the map
  Then  the contracts' cell holds ●, unless parts overlap
```

</details>

<details>
<summary>Scenario: the map never drops a mark</summary>

```gherkin
@test @refuted @refuteMapMark
Scenario: the map never drops a mark
  Given intent done and the contracts now, at 40 columns
  When  a test claims the check returns 0
  Then  LemmaScript refuses that claim
```

</details>

<details>
<summary>Scenario: at the narrowest widths every station keeps its mark in a column the width shows</summary>

```gherkin
@unit @passed
Scenario: at the narrowest widths every station keeps its mark in a column the width shows
  Given the fixture runs at widths 1 to 4
  When  metroRows draws them
  Then  every station's mark shows
```

</details>

Still open: does this contract survive the fourth review of metro-map.ts, which is in review and may change its contracts? Until someone answers, the plan assumes it stays as written here

</details>

<details>
<summary>Each station's line is inside the map, and its column inside the width</summary>

```mermaid
flowchart LR
  s["station i"] --> l["its line: 0 up to the map's height"]
  s --> c["its column: 0 up to the width"]
```

**Caption:** Every station's mark has a cell the map shows, so the mark clause needs no condition on the row or the column.

**Formal spec**

[`metro-map.ts:2408-2464`](https://github.com/githubnext/pdd-kit/blob/f2c6f4c3c6108fd137136c2a93e606ae44171930/packages/core/src/progress/metro-map.ts#L2408-L2464)

```typescript
export function metroMap(stations: MapStation[], moves: MapMove[], tags: MapTag[], width: number, ascii: boolean): MetroDrawing {
  // Note: the moves come in their stations' order, as progressGroups lists them.
  //@ requires forall(k: nat, k + 1 < moves.length ==> moves[k].from <= moves[k + 1].from)
  // Every move leaves a station of the map
  //@ requires forall(k: nat, k < moves.length ==> (moves[k].from >= 0 && moves[k].from < stations.length))
  // Every move that isn't a fold goes back to a station of the map, and every station is one of the eight milestones
  //@ requires forall(k: nat, k < moves.length ==> (moves[k].fold || (moves[k].to >= 0 && moves[k].to < stations.length)))
  //@ requires forall(i: nat, i < stations.length ==> (stations[i].milestone >= 0 && stations[i].milestone < 8))
  //@ ensures \result.cells.length === \result.tones.length && \result.cells.length === \result.owners.length
  //@ ensures forall(y: nat, y < \result.cells.length ==> (\result.cells[y].length <= (width > 0 ? width : 0) && \result.tones[y].length === \result.cells[y].length && \result.owners[y].length === \result.cells[y].length))
  //@ ensures stations.length === 0 ==> \result.cells.length === 0
  // Each station's line is inside the map, and its column inside the width
  //@ ensures forall(i: nat, i < stations.length ==> (stationLine(\result.layout, i) >= 0 && stationLine(\result.layout, i) + 1 < \result.cells.length))
  //@ ensures width >= 1 ==> forall(i: nat, i < stations.length ==> (numberAt(\result.layout.stationX, i, 0) >= 0 && numberAt(\result.layout.stationX, i, 0) < width))
  //@ ensures !\result.overlap ==> forall(i: nat, i < stations.length && width >= 1 ==> (cellAt(\result.cells, stationLine(\result.layout, i), numberAt(\result.layout.stationX, i, 0)) === stationMark(stations[i].status, ascii) && cellAt(\result.tones, stationLine(\result.layout, i), numberAt(\result.layout.stationX, i, 0)) === statusTone(stations[i].status) && ownerAt(\result.owners, stationLine(\result.layout, i), numberAt(\result.layout.stationX, i, 0)) === \result.commands.length - stations.length + i))
  //@ ensures !\result.overlap ==> forall(c: nat, c < \result.commands.length && \result.commands[c].kind === "put" && !\result.commands[c].track && \result.commands[c].y >= 0 && \result.commands[c].y < \result.cells.length && \result.commands[c].x >= 0 ==> forall(k: nat, k < \result.commands[c].text.length && plainCell(\result.commands[c].text.slice(k, k + 1)) !== " " && \result.commands[c].x + k < width ==> (cellAt(\result.cells, \result.commands[c].y, \result.commands[c].x + k) === plainCell(\result.commands[c].text.slice(k, k + 1)) && cellAt(\result.tones, \result.commands[c].y, \result.commands[c].x + k) === paintCode(\result.commands[c], k) && ownerAt(\result.owners, \result.commands[c].y, \result.commands[c].x + k) === c)))
  //@ ensures forall(c: nat, c < \result.commands.length ==> (\result.commands[c].selected <==> c === \result.selected))
  //@ ensures forall(y: nat, forall(x: nat, y < \result.tones.length && x < \result.tones[y].length && \result.tones[y][x] === "S" ==> (\result.selected >= 0 && \result.selected < \result.commands.length && \result.commands[\result.selected].y === y && \result.commands[\result.selected].x <= x && x < \result.commands[\result.selected].x + \result.commands[\result.selected].text.length)))
  //@ ensures selectedFrom(stations, 0) >= 0 ==> (\result.selected >= 0 && \result.selected < \result.commands.length && \result.commands[\result.selected].kind === "put" && \result.commands[\result.selected].x === numberAt(\result.layout.stationX, selectedFrom(stations, 0), 0) && \result.commands[\result.selected].y === stationLine(\result.layout, selectedFrom(stations, 0)) + 1 && \result.commands[\result.selected].text === cut(milestoneShortName(stations[selectedFrom(stations, 0)].milestone), labelRoom(width), ascii))
  //@ ensures (selectedFrom(stations, 0) < 0 && \result.selected >= 0) ==> (selectedMoveFrom(moves, 0) >= 0 && \result.commands[\result.selected].kind === "put" && \result.commands[\result.selected].y === numberAt(\result.layout.moveLine, selectedMoveFrom(moves, 0), 0))
  //@ ensures (selectedFrom(stations, 0) < 0 && \result.selected >= 0 && moveIsStub(\result.layout, moves[selectedMoveFrom(moves, 0)], selectedMoveFrom(moves, 0))) ==> (\result.commands[\result.selected].text === cut(moveTextFor(moves[selectedMoveFrom(moves, 0)], moves[selectedMoveFrom(moves, 0)].to >= 0 && moves[selectedMoveFrom(moves, 0)].to < stations.length ? stations[moves[selectedMoveFrom(moves, 0)].to].milestone : noStation, ascii), stubRoom(width), ascii) && \result.commands[\result.selected].x === numberAt(\result.layout.moveStart, selectedMoveFrom(moves, 0), numberAt(\result.layout.stationX, moves[selectedMoveFrom(moves, 0)].from, 0)))
  //@ ensures (selectedFrom(stations, 0) < 0 && \result.selected >= 0 && !moveIsStub(\result.layout, moves[selectedMoveFrom(moves, 0)], selectedMoveFrom(moves, 0))) ==> (\result.commands[\result.selected].text === cut(trackLabel(moves[selectedMoveFrom(moves, 0)].clock, ascii), mapGap - 1, ascii) && \result.commands[\result.selected].x > smaller(numberAt(\result.layout.stationX, moves[selectedMoveFrom(moves, 0)].from, 0), numberAt(\result.layout.stationX, moves[selectedMoveFrom(moves, 0)].to, 0)) && \result.commands[\result.selected].x + \result.commands[\result.selected].text.length <= larger(numberAt(\result.layout.stationX, moves[selectedMoveFrom(moves, 0)].from, 0), numberAt(\result.layout.stationX, moves[selectedMoveFrom(moves, 0)].to, 0)))
  //@ ensures (\result.selected >= 0 && !\result.overlap && width >= 1) ==> (\result.selected < \result.commands.length && cellAt(\result.cells, \result.commands[\result.selected].y, \result.commands[\result.selected].x + leadOf(\result.commands[\result.selected].text)) !== " " && cellAt(\result.tones, \result.commands[\result.selected].y, \result.commands[\result.selected].x + leadOf(\result.commands[\result.selected].text)) === "S")
  //@ ensures \result.selected >= 0 <==> (selectedFrom(stations, 0) >= 0 || selectedMoveFrom(moves, 0) >= 0)
  //@ ensures forall(y: nat, forall(x: nat, y < \result.cells.length && x < \result.cells[y].length ==> !isControl(\result.cells[y][x])))
  //@ ensures \result.layout.perRow >= 1 && \result.layout.stationRow.length === stations.length && \result.layout.stationSlot.length === stations.length && \result.layout.stationX.length === stations.length
  //@ ensures stations.length > 0 ==> (\result.layout.stationRow[0] === 0 && \result.layout.stationSlot[0] === 0)
  //@ ensures forall(i: nat, i + 1 < \result.layout.stationRow.length && i + 1 < \result.layout.stationSlot.length ==> ((\result.layout.stationRow[i + 1] === \result.layout.stationRow[i] && \result.layout.stationSlot[i + 1] === \result.layout.stationSlot[i] + 1) || (\result.layout.stationRow[i + 1] === \result.layout.stationRow[i] + 1 && \result.layout.stationSlot[i + 1] === 0)))
  //@ ensures forall(i: nat, i < \result.layout.stationSlot.length ==> (\result.layout.stationSlot[i] >= 0 && \result.layout.stationSlot[i] < \result.layout.perRow))
  //@ ensures forall(i: nat, i + 1 < \result.layout.stationRow.length && i + 1 < \result.layout.stationSlot.length ==> (\result.layout.stationRow[i + 1] === \result.layout.stationRow[i] + 1 ==> \result.layout.stationSlot[i] === \result.layout.perRow - 1))
  //@ ensures forall(i: nat, i < \result.layout.stationX.length && i < \result.layout.stationRow.length && i < \result.layout.stationSlot.length ==> \result.layout.stationX[i] === (\result.layout.narrow ? 0 : (\result.layout.stationRow[i] % 2 === 1 ? 2 + 12 * (\result.layout.perRow - 1 - \result.layout.stationSlot[i]) : 2 + 12 * \result.layout.stationSlot[i])))
  //@ ensures \result.layout.narrow <==> width < 5
  //@ ensures \result.layout.narrow ==> \result.layout.perRow === 1
  //@ ensures \result.layout.fits.length === 7 && \result.layout.perRow === (\result.layout.narrow ? 1 : stationsPerRow(\result.layout.fits))
  //@ ensures (!\result.layout.narrow && \result.layout.perRow > 1) ==> \result.layout.turn + 1 <= width
  //@ ensures \result.commands.length >= 5 * stations.length
  //@ ensures forall(i: nat, forall(k: nat, i < stations.length && k < notesUnder(stations[i]) ==> (commandAt(\result.commands, \result.commands.length - 5 * stations.length + 4 * i + k).kind === "put" && !commandAt(\result.commands, \result.commands.length - 5 * stations.length + 4 * i + k).track && commandAt(\result.commands, \result.commands.length - 5 * stations.length + 4 * i + k).x === numberAt(\result.layout.stationX, i, 0) && commandAt(\result.commands, \result.commands.length - 5 * stations.length + 4 * i + k).y === stationLine(\result.layout, i) + 2 + k && stationLine(\result.layout, i) + 2 + k < \result.cells.length && commandAt(\result.commands, \result.commands.length - 5 * stations.length + 4 * i + k).text === noteShown(stations[i], k, labelRoom(width), ascii))))
  //@ ensures !\result.overlap ==> forall(i: nat, forall(k: nat, forall(j: nat, i < stations.length && k < notesUnder(stations[i]) && j < noteShown(stations[i], k, labelRoom(width), ascii).length && plainCell(noteShown(stations[i], k, labelRoom(width), ascii).slice(j, j + 1)) !== " " && numberAt(\result.layout.stationX, i, 0) + j < width ==> (cellAt(\result.cells, stationLine(\result.layout, i) + 2 + k, numberAt(\result.layout.stationX, i, 0) + j) === plainCell(noteShown(stations[i], k, labelRoom(width), ascii).slice(j, j + 1)) && cellAt(\result.tones, stationLine(\result.layout, i) + 2 + k, numberAt(\result.layout.stationX, i, 0) + j) === noteTone(stations[i], k)))))
  //@ ensures \result.rowLineStart.length === \result.layout.rowStart.length && \result.rowEnd.length === \result.layout.rowStart.length
  //@ ensures forall(r: nat, forall(c: nat, r < \result.layout.rowStart.length && c < (numberAt(\result.layout.rowSize, r, 0) >= 1 ? numberAt(\result.layout.rowSize, r, 0) - 1 : 0) ==> (commandAt(\result.commands, numberAt(\result.rowLineStart, r, 0) + c).kind === "put" && commandAt(\result.commands, numberAt(\result.rowLineStart, r, 0) + c).track && commandAt(\result.commands, numberAt(\result.rowLineStart, r, 0) + c).y === numberAt(\result.layout.rowLine, r, 0) && commandAt(\result.commands, numberAt(\result.rowLineStart, r, 0) + c).x === smaller(numberAt(\result.layout.stationX, numberAt(\result.layout.rowStart, r, 0) + c, 0), numberAt(\result.layout.stationX, numberAt(\result.layout.rowStart, r, 0) + c + 1, 0)) + 1 && commandAt(\result.commands, numberAt(\result.rowLineStart, r, 0) + c).text === segmentText(reachedAt(stations, numberAt(\result.layout.rowStart, r, 0) + c + 1), r % 2 === 1, ascii) && commandAt(\result.commands, numberAt(\result.rowLineStart, r, 0) + c).tones === repeated(reachedAt(stations, numberAt(\result.layout.rowStart, r, 0) + c + 1) ? "d" : "m", commandAt(\result.commands, numberAt(\result.rowLineStart, r, 0) + c).text.length))))
  //@ ensures forall(r: nat, r < \result.layout.rowStart.length && r >= 1 && !\result.layout.narrow ==> (commandAt(\result.commands, numberAt(\result.rowLineStart, r, 0) + (numberAt(\result.layout.rowSize, r, 0) >= 1 ? numberAt(\result.layout.rowSize, r, 0) - 1 : 0)).kind === "put" && commandAt(\result.commands, numberAt(\result.rowLineStart, r, 0) + (numberAt(\result.layout.rowSize, r, 0) >= 1 ? numberAt(\result.layout.rowSize, r, 0) - 1 : 0)).track && commandAt(\result.commands, numberAt(\result.rowLineStart, r, 0) + (numberAt(\result.layout.rowSize, r, 0) >= 1 ? numberAt(\result.layout.rowSize, r, 0) - 1 : 0)).y === numberAt(\result.layout.rowLine, r, 0) && commandAt(\result.commands, numberAt(\result.rowLineStart, r, 0) + (numberAt(\result.layout.rowSize, r, 0) >= 1 ? numberAt(\result.layout.rowSize, r, 0) - 1 : 0)).tones === repeated(reachedAt(stations, numberAt(\result.layout.rowStart, r, 0)) ? "d" : "m", commandAt(\result.commands, numberAt(\result.rowLineStart, r, 0) + (numberAt(\result.layout.rowSize, r, 0) >= 1 ? numberAt(\result.layout.rowSize, r, 0) - 1 : 0)).text.length)))
  //@ ensures forall(r: nat, r + 1 < \result.layout.rowStart.length && !\result.layout.narrow ==> (commandAt(\result.commands, numberAt(\result.rowEnd, r, 0)).kind === "put" && commandAt(\result.commands, numberAt(\result.rowEnd, r, 0)).track && commandAt(\result.commands, numberAt(\result.rowEnd, r, 0)).y === numberAt(\result.layout.rowLine, r, 0) && commandAt(\result.commands, numberAt(\result.rowEnd, r, 0)).tones === repeated(reachedAt(stations, numberAt(\result.layout.rowStart, r + 1, 0)) ? "d" : "m", commandAt(\result.commands, numberAt(\result.rowEnd, r, 0)).text.length)))
```

**Tests**

<details>
<summary>Scenario: the second station's line and column are in the map, so its mark shows</summary>

```gherkin
@test @proved @spotMapMark
Scenario: the second station's line and column are in the map, so its mark shows
  Given intent done and the contracts now, at 40 columns
  When  metroMap draws the map
  Then  the contracts' cell holds ●, unless parts overlap
```

</details>

Still open: does this contract survive the fourth review of metro-map.ts, which is in review and may change its contracts? Until someone answers, the plan assumes it stays as written here

</details>

<details>
<summary>Unless parts overlap, every station is drawn once: its mark stands at its row's line and its column, in its status's tone, owned by its own mark command</summary>

```mermaid
flowchart LR
  m["mark command i"] --> c["the cell at station i's line and column, owned by it"]
```

**Caption:** Each station's mark is drawn by its own command, once, unless two parts overlap.

**Formal spec**

[`metro-map.ts:2408-2464`](https://github.com/githubnext/pdd-kit/blob/f2c6f4c3c6108fd137136c2a93e606ae44171930/packages/core/src/progress/metro-map.ts#L2408-L2464)

```typescript
export function metroMap(stations: MapStation[], moves: MapMove[], tags: MapTag[], width: number, ascii: boolean): MetroDrawing {
  // Note: the moves come in their stations' order, as progressGroups lists them.
  //@ requires forall(k: nat, k + 1 < moves.length ==> moves[k].from <= moves[k + 1].from)
  // Every move leaves a station of the map
  //@ requires forall(k: nat, k < moves.length ==> (moves[k].from >= 0 && moves[k].from < stations.length))
  // Every move that isn't a fold goes back to a station of the map, and every station is one of the eight milestones
  //@ requires forall(k: nat, k < moves.length ==> (moves[k].fold || (moves[k].to >= 0 && moves[k].to < stations.length)))
  //@ requires forall(i: nat, i < stations.length ==> (stations[i].milestone >= 0 && stations[i].milestone < 8))
  //@ ensures \result.cells.length === \result.tones.length && \result.cells.length === \result.owners.length
  //@ ensures forall(y: nat, y < \result.cells.length ==> (\result.cells[y].length <= (width > 0 ? width : 0) && \result.tones[y].length === \result.cells[y].length && \result.owners[y].length === \result.cells[y].length))
  //@ ensures stations.length === 0 ==> \result.cells.length === 0
  //@ ensures forall(i: nat, i < stations.length ==> (stationLine(\result.layout, i) >= 0 && stationLine(\result.layout, i) + 1 < \result.cells.length))
  //@ ensures width >= 1 ==> forall(i: nat, i < stations.length ==> (numberAt(\result.layout.stationX, i, 0) >= 0 && numberAt(\result.layout.stationX, i, 0) < width))
  // Unless parts overlap, every station is drawn once: its mark stands at its row's line and its column, in its status's tone, owned by its own mark command
  //@ ensures !\result.overlap ==> forall(i: nat, i < stations.length && width >= 1 ==> (cellAt(\result.cells, stationLine(\result.layout, i), numberAt(\result.layout.stationX, i, 0)) === stationMark(stations[i].status, ascii) && cellAt(\result.tones, stationLine(\result.layout, i), numberAt(\result.layout.stationX, i, 0)) === statusTone(stations[i].status) && ownerAt(\result.owners, stationLine(\result.layout, i), numberAt(\result.layout.stationX, i, 0)) === \result.commands.length - stations.length + i))
  //@ ensures !\result.overlap ==> forall(c: nat, c < \result.commands.length && \result.commands[c].kind === "put" && !\result.commands[c].track && \result.commands[c].y >= 0 && \result.commands[c].y < \result.cells.length && \result.commands[c].x >= 0 ==> forall(k: nat, k < \result.commands[c].text.length && plainCell(\result.commands[c].text.slice(k, k + 1)) !== " " && \result.commands[c].x + k < width ==> (cellAt(\result.cells, \result.commands[c].y, \result.commands[c].x + k) === plainCell(\result.commands[c].text.slice(k, k + 1)) && cellAt(\result.tones, \result.commands[c].y, \result.commands[c].x + k) === paintCode(\result.commands[c], k) && ownerAt(\result.owners, \result.commands[c].y, \result.commands[c].x + k) === c)))
  //@ ensures forall(c: nat, c < \result.commands.length ==> (\result.commands[c].selected <==> c === \result.selected))
  //@ ensures forall(y: nat, forall(x: nat, y < \result.tones.length && x < \result.tones[y].length && \result.tones[y][x] === "S" ==> (\result.selected >= 0 && \result.selected < \result.commands.length && \result.commands[\result.selected].y === y && \result.commands[\result.selected].x <= x && x < \result.commands[\result.selected].x + \result.commands[\result.selected].text.length)))
  //@ ensures selectedFrom(stations, 0) >= 0 ==> (\result.selected >= 0 && \result.selected < \result.commands.length && \result.commands[\result.selected].kind === "put" && \result.commands[\result.selected].x === numberAt(\result.layout.stationX, selectedFrom(stations, 0), 0) && \result.commands[\result.selected].y === stationLine(\result.layout, selectedFrom(stations, 0)) + 1 && \result.commands[\result.selected].text === cut(milestoneShortName(stations[selectedFrom(stations, 0)].milestone), labelRoom(width), ascii))
  //@ ensures (selectedFrom(stations, 0) < 0 && \result.selected >= 0) ==> (selectedMoveFrom(moves, 0) >= 0 && \result.commands[\result.selected].kind === "put" && \result.commands[\result.selected].y === numberAt(\result.layout.moveLine, selectedMoveFrom(moves, 0), 0))
  //@ ensures (selectedFrom(stations, 0) < 0 && \result.selected >= 0 && moveIsStub(\result.layout, moves[selectedMoveFrom(moves, 0)], selectedMoveFrom(moves, 0))) ==> (\result.commands[\result.selected].text === cut(moveTextFor(moves[selectedMoveFrom(moves, 0)], moves[selectedMoveFrom(moves, 0)].to >= 0 && moves[selectedMoveFrom(moves, 0)].to < stations.length ? stations[moves[selectedMoveFrom(moves, 0)].to].milestone : noStation, ascii), stubRoom(width), ascii) && \result.commands[\result.selected].x === numberAt(\result.layout.moveStart, selectedMoveFrom(moves, 0), numberAt(\result.layout.stationX, moves[selectedMoveFrom(moves, 0)].from, 0)))
  //@ ensures (selectedFrom(stations, 0) < 0 && \result.selected >= 0 && !moveIsStub(\result.layout, moves[selectedMoveFrom(moves, 0)], selectedMoveFrom(moves, 0))) ==> (\result.commands[\result.selected].text === cut(trackLabel(moves[selectedMoveFrom(moves, 0)].clock, ascii), mapGap - 1, ascii) && \result.commands[\result.selected].x > smaller(numberAt(\result.layout.stationX, moves[selectedMoveFrom(moves, 0)].from, 0), numberAt(\result.layout.stationX, moves[selectedMoveFrom(moves, 0)].to, 0)) && \result.commands[\result.selected].x + \result.commands[\result.selected].text.length <= larger(numberAt(\result.layout.stationX, moves[selectedMoveFrom(moves, 0)].from, 0), numberAt(\result.layout.stationX, moves[selectedMoveFrom(moves, 0)].to, 0)))
  //@ ensures (\result.selected >= 0 && !\result.overlap && width >= 1) ==> (\result.selected < \result.commands.length && cellAt(\result.cells, \result.commands[\result.selected].y, \result.commands[\result.selected].x + leadOf(\result.commands[\result.selected].text)) !== " " && cellAt(\result.tones, \result.commands[\result.selected].y, \result.commands[\result.selected].x + leadOf(\result.commands[\result.selected].text)) === "S")
  //@ ensures \result.selected >= 0 <==> (selectedFrom(stations, 0) >= 0 || selectedMoveFrom(moves, 0) >= 0)
  //@ ensures forall(y: nat, forall(x: nat, y < \result.cells.length && x < \result.cells[y].length ==> !isControl(\result.cells[y][x])))
  //@ ensures \result.layout.perRow >= 1 && \result.layout.stationRow.length === stations.length && \result.layout.stationSlot.length === stations.length && \result.layout.stationX.length === stations.length
  //@ ensures stations.length > 0 ==> (\result.layout.stationRow[0] === 0 && \result.layout.stationSlot[0] === 0)
  //@ ensures forall(i: nat, i + 1 < \result.layout.stationRow.length && i + 1 < \result.layout.stationSlot.length ==> ((\result.layout.stationRow[i + 1] === \result.layout.stationRow[i] && \result.layout.stationSlot[i + 1] === \result.layout.stationSlot[i] + 1) || (\result.layout.stationRow[i + 1] === \result.layout.stationRow[i] + 1 && \result.layout.stationSlot[i + 1] === 0)))
  //@ ensures forall(i: nat, i < \result.layout.stationSlot.length ==> (\result.layout.stationSlot[i] >= 0 && \result.layout.stationSlot[i] < \result.layout.perRow))
  //@ ensures forall(i: nat, i + 1 < \result.layout.stationRow.length && i + 1 < \result.layout.stationSlot.length ==> (\result.layout.stationRow[i + 1] === \result.layout.stationRow[i] + 1 ==> \result.layout.stationSlot[i] === \result.layout.perRow - 1))
  //@ ensures forall(i: nat, i < \result.layout.stationX.length && i < \result.layout.stationRow.length && i < \result.layout.stationSlot.length ==> \result.layout.stationX[i] === (\result.layout.narrow ? 0 : (\result.layout.stationRow[i] % 2 === 1 ? 2 + 12 * (\result.layout.perRow - 1 - \result.layout.stationSlot[i]) : 2 + 12 * \result.layout.stationSlot[i])))
  //@ ensures \result.layout.narrow <==> width < 5
  //@ ensures \result.layout.narrow ==> \result.layout.perRow === 1
  //@ ensures \result.layout.fits.length === 7 && \result.layout.perRow === (\result.layout.narrow ? 1 : stationsPerRow(\result.layout.fits))
  //@ ensures (!\result.layout.narrow && \result.layout.perRow > 1) ==> \result.layout.turn + 1 <= width
  //@ ensures \result.commands.length >= 5 * stations.length
  //@ ensures forall(i: nat, forall(k: nat, i < stations.length && k < notesUnder(stations[i]) ==> (commandAt(\result.commands, \result.commands.length - 5 * stations.length + 4 * i + k).kind === "put" && !commandAt(\result.commands, \result.commands.length - 5 * stations.length + 4 * i + k).track && commandAt(\result.commands, \result.commands.length - 5 * stations.length + 4 * i + k).x === numberAt(\result.layout.stationX, i, 0) && commandAt(\result.commands, \result.commands.length - 5 * stations.length + 4 * i + k).y === stationLine(\result.layout, i) + 2 + k && stationLine(\result.layout, i) + 2 + k < \result.cells.length && commandAt(\result.commands, \result.commands.length - 5 * stations.length + 4 * i + k).text === noteShown(stations[i], k, labelRoom(width), ascii))))
  //@ ensures !\result.overlap ==> forall(i: nat, forall(k: nat, forall(j: nat, i < stations.length && k < notesUnder(stations[i]) && j < noteShown(stations[i], k, labelRoom(width), ascii).length && plainCell(noteShown(stations[i], k, labelRoom(width), ascii).slice(j, j + 1)) !== " " && numberAt(\result.layout.stationX, i, 0) + j < width ==> (cellAt(\result.cells, stationLine(\result.layout, i) + 2 + k, numberAt(\result.layout.stationX, i, 0) + j) === plainCell(noteShown(stations[i], k, labelRoom(width), ascii).slice(j, j + 1)) && cellAt(\result.tones, stationLine(\result.layout, i) + 2 + k, numberAt(\result.layout.stationX, i, 0) + j) === noteTone(stations[i], k)))))
  //@ ensures \result.rowLineStart.length === \result.layout.rowStart.length && \result.rowEnd.length === \result.layout.rowStart.length
  //@ ensures forall(r: nat, forall(c: nat, r < \result.layout.rowStart.length && c < (numberAt(\result.layout.rowSize, r, 0) >= 1 ? numberAt(\result.layout.rowSize, r, 0) - 1 : 0) ==> (commandAt(\result.commands, numberAt(\result.rowLineStart, r, 0) + c).kind === "put" && commandAt(\result.commands, numberAt(\result.rowLineStart, r, 0) + c).track && commandAt(\result.commands, numberAt(\result.rowLineStart, r, 0) + c).y === numberAt(\result.layout.rowLine, r, 0) && commandAt(\result.commands, numberAt(\result.rowLineStart, r, 0) + c).x === smaller(numberAt(\result.layout.stationX, numberAt(\result.layout.rowStart, r, 0) + c, 0), numberAt(\result.layout.stationX, numberAt(\result.layout.rowStart, r, 0) + c + 1, 0)) + 1 && commandAt(\result.commands, numberAt(\result.rowLineStart, r, 0) + c).text === segmentText(reachedAt(stations, numberAt(\result.layout.rowStart, r, 0) + c + 1), r % 2 === 1, ascii) && commandAt(\result.commands, numberAt(\result.rowLineStart, r, 0) + c).tones === repeated(reachedAt(stations, numberAt(\result.layout.rowStart, r, 0) + c + 1) ? "d" : "m", commandAt(\result.commands, numberAt(\result.rowLineStart, r, 0) + c).text.length))))
  //@ ensures forall(r: nat, r < \result.layout.rowStart.length && r >= 1 && !\result.layout.narrow ==> (commandAt(\result.commands, numberAt(\result.rowLineStart, r, 0) + (numberAt(\result.layout.rowSize, r, 0) >= 1 ? numberAt(\result.layout.rowSize, r, 0) - 1 : 0)).kind === "put" && commandAt(\result.commands, numberAt(\result.rowLineStart, r, 0) + (numberAt(\result.layout.rowSize, r, 0) >= 1 ? numberAt(\result.layout.rowSize, r, 0) - 1 : 0)).track && commandAt(\result.commands, numberAt(\result.rowLineStart, r, 0) + (numberAt(\result.layout.rowSize, r, 0) >= 1 ? numberAt(\result.layout.rowSize, r, 0) - 1 : 0)).y === numberAt(\result.layout.rowLine, r, 0) && commandAt(\result.commands, numberAt(\result.rowLineStart, r, 0) + (numberAt(\result.layout.rowSize, r, 0) >= 1 ? numberAt(\result.layout.rowSize, r, 0) - 1 : 0)).tones === repeated(reachedAt(stations, numberAt(\result.layout.rowStart, r, 0)) ? "d" : "m", commandAt(\result.commands, numberAt(\result.rowLineStart, r, 0) + (numberAt(\result.layout.rowSize, r, 0) >= 1 ? numberAt(\result.layout.rowSize, r, 0) - 1 : 0)).text.length)))
  //@ ensures forall(r: nat, r + 1 < \result.layout.rowStart.length && !\result.layout.narrow ==> (commandAt(\result.commands, numberAt(\result.rowEnd, r, 0)).kind === "put" && commandAt(\result.commands, numberAt(\result.rowEnd, r, 0)).track && commandAt(\result.commands, numberAt(\result.rowEnd, r, 0)).y === numberAt(\result.layout.rowLine, r, 0) && commandAt(\result.commands, numberAt(\result.rowEnd, r, 0)).tones === repeated(reachedAt(stations, numberAt(\result.layout.rowStart, r + 1, 0)) ? "d" : "m", commandAt(\result.commands, numberAt(\result.rowEnd, r, 0)).text.length)))
```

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

Still open: does this contract survive the fourth review of metro-map.ts, which is in review and may change its contracts? Until someone answers, the plan assumes it stays as written here

</details>

<details>
<summary>Unless parts overlap, every character a text writes stands in its cell, in its tone, owned by that text alone</summary>

```mermaid
flowchart LR
  t["a text put at column x"] --> c["character k in cell x + k, its tone, its owner"]
  o{"two parts on one cell?"} -- yes --> f["overlap: metro.ts throws, the panel shows the checklist"]
```

**Caption:** The cells hold each text as written only when no two parts overlap. The proof doesn't rule out an overlap: the map reports it, metro.ts throws, and the panel shows the checklist in its place.

**Formal spec**

[`metro-map.ts:2408-2464`](https://github.com/githubnext/pdd-kit/blob/f2c6f4c3c6108fd137136c2a93e606ae44171930/packages/core/src/progress/metro-map.ts#L2408-L2464)

```typescript
export function metroMap(stations: MapStation[], moves: MapMove[], tags: MapTag[], width: number, ascii: boolean): MetroDrawing {
  // Note: the moves come in their stations' order, as progressGroups lists them.
  //@ requires forall(k: nat, k + 1 < moves.length ==> moves[k].from <= moves[k + 1].from)
  // Every move leaves a station of the map
  //@ requires forall(k: nat, k < moves.length ==> (moves[k].from >= 0 && moves[k].from < stations.length))
  // Every move that isn't a fold goes back to a station of the map, and every station is one of the eight milestones
  //@ requires forall(k: nat, k < moves.length ==> (moves[k].fold || (moves[k].to >= 0 && moves[k].to < stations.length)))
  //@ requires forall(i: nat, i < stations.length ==> (stations[i].milestone >= 0 && stations[i].milestone < 8))
  //@ ensures \result.cells.length === \result.tones.length && \result.cells.length === \result.owners.length
  //@ ensures forall(y: nat, y < \result.cells.length ==> (\result.cells[y].length <= (width > 0 ? width : 0) && \result.tones[y].length === \result.cells[y].length && \result.owners[y].length === \result.cells[y].length))
  //@ ensures stations.length === 0 ==> \result.cells.length === 0
  //@ ensures forall(i: nat, i < stations.length ==> (stationLine(\result.layout, i) >= 0 && stationLine(\result.layout, i) + 1 < \result.cells.length))
  //@ ensures width >= 1 ==> forall(i: nat, i < stations.length ==> (numberAt(\result.layout.stationX, i, 0) >= 0 && numberAt(\result.layout.stationX, i, 0) < width))
  //@ ensures !\result.overlap ==> forall(i: nat, i < stations.length && width >= 1 ==> (cellAt(\result.cells, stationLine(\result.layout, i), numberAt(\result.layout.stationX, i, 0)) === stationMark(stations[i].status, ascii) && cellAt(\result.tones, stationLine(\result.layout, i), numberAt(\result.layout.stationX, i, 0)) === statusTone(stations[i].status) && ownerAt(\result.owners, stationLine(\result.layout, i), numberAt(\result.layout.stationX, i, 0)) === \result.commands.length - stations.length + i))
  // Unless parts overlap, every character a text writes stands in its cell, in its tone, owned by that text alone
  //@ ensures !\result.overlap ==> forall(c: nat, c < \result.commands.length && \result.commands[c].kind === "put" && !\result.commands[c].track && \result.commands[c].y >= 0 && \result.commands[c].y < \result.cells.length && \result.commands[c].x >= 0 ==> forall(k: nat, k < \result.commands[c].text.length && plainCell(\result.commands[c].text.slice(k, k + 1)) !== " " && \result.commands[c].x + k < width ==> (cellAt(\result.cells, \result.commands[c].y, \result.commands[c].x + k) === plainCell(\result.commands[c].text.slice(k, k + 1)) && cellAt(\result.tones, \result.commands[c].y, \result.commands[c].x + k) === paintCode(\result.commands[c], k) && ownerAt(\result.owners, \result.commands[c].y, \result.commands[c].x + k) === c)))
  //@ ensures forall(c: nat, c < \result.commands.length ==> (\result.commands[c].selected <==> c === \result.selected))
  //@ ensures forall(y: nat, forall(x: nat, y < \result.tones.length && x < \result.tones[y].length && \result.tones[y][x] === "S" ==> (\result.selected >= 0 && \result.selected < \result.commands.length && \result.commands[\result.selected].y === y && \result.commands[\result.selected].x <= x && x < \result.commands[\result.selected].x + \result.commands[\result.selected].text.length)))
  //@ ensures selectedFrom(stations, 0) >= 0 ==> (\result.selected >= 0 && \result.selected < \result.commands.length && \result.commands[\result.selected].kind === "put" && \result.commands[\result.selected].x === numberAt(\result.layout.stationX, selectedFrom(stations, 0), 0) && \result.commands[\result.selected].y === stationLine(\result.layout, selectedFrom(stations, 0)) + 1 && \result.commands[\result.selected].text === cut(milestoneShortName(stations[selectedFrom(stations, 0)].milestone), labelRoom(width), ascii))
  //@ ensures (selectedFrom(stations, 0) < 0 && \result.selected >= 0) ==> (selectedMoveFrom(moves, 0) >= 0 && \result.commands[\result.selected].kind === "put" && \result.commands[\result.selected].y === numberAt(\result.layout.moveLine, selectedMoveFrom(moves, 0), 0))
  //@ ensures (selectedFrom(stations, 0) < 0 && \result.selected >= 0 && moveIsStub(\result.layout, moves[selectedMoveFrom(moves, 0)], selectedMoveFrom(moves, 0))) ==> (\result.commands[\result.selected].text === cut(moveTextFor(moves[selectedMoveFrom(moves, 0)], moves[selectedMoveFrom(moves, 0)].to >= 0 && moves[selectedMoveFrom(moves, 0)].to < stations.length ? stations[moves[selectedMoveFrom(moves, 0)].to].milestone : noStation, ascii), stubRoom(width), ascii) && \result.commands[\result.selected].x === numberAt(\result.layout.moveStart, selectedMoveFrom(moves, 0), numberAt(\result.layout.stationX, moves[selectedMoveFrom(moves, 0)].from, 0)))
  //@ ensures (selectedFrom(stations, 0) < 0 && \result.selected >= 0 && !moveIsStub(\result.layout, moves[selectedMoveFrom(moves, 0)], selectedMoveFrom(moves, 0))) ==> (\result.commands[\result.selected].text === cut(trackLabel(moves[selectedMoveFrom(moves, 0)].clock, ascii), mapGap - 1, ascii) && \result.commands[\result.selected].x > smaller(numberAt(\result.layout.stationX, moves[selectedMoveFrom(moves, 0)].from, 0), numberAt(\result.layout.stationX, moves[selectedMoveFrom(moves, 0)].to, 0)) && \result.commands[\result.selected].x + \result.commands[\result.selected].text.length <= larger(numberAt(\result.layout.stationX, moves[selectedMoveFrom(moves, 0)].from, 0), numberAt(\result.layout.stationX, moves[selectedMoveFrom(moves, 0)].to, 0)))
  //@ ensures (\result.selected >= 0 && !\result.overlap && width >= 1) ==> (\result.selected < \result.commands.length && cellAt(\result.cells, \result.commands[\result.selected].y, \result.commands[\result.selected].x + leadOf(\result.commands[\result.selected].text)) !== " " && cellAt(\result.tones, \result.commands[\result.selected].y, \result.commands[\result.selected].x + leadOf(\result.commands[\result.selected].text)) === "S")
  //@ ensures \result.selected >= 0 <==> (selectedFrom(stations, 0) >= 0 || selectedMoveFrom(moves, 0) >= 0)
  //@ ensures forall(y: nat, forall(x: nat, y < \result.cells.length && x < \result.cells[y].length ==> !isControl(\result.cells[y][x])))
  //@ ensures \result.layout.perRow >= 1 && \result.layout.stationRow.length === stations.length && \result.layout.stationSlot.length === stations.length && \result.layout.stationX.length === stations.length
  //@ ensures stations.length > 0 ==> (\result.layout.stationRow[0] === 0 && \result.layout.stationSlot[0] === 0)
  //@ ensures forall(i: nat, i + 1 < \result.layout.stationRow.length && i + 1 < \result.layout.stationSlot.length ==> ((\result.layout.stationRow[i + 1] === \result.layout.stationRow[i] && \result.layout.stationSlot[i + 1] === \result.layout.stationSlot[i] + 1) || (\result.layout.stationRow[i + 1] === \result.layout.stationRow[i] + 1 && \result.layout.stationSlot[i + 1] === 0)))
  //@ ensures forall(i: nat, i < \result.layout.stationSlot.length ==> (\result.layout.stationSlot[i] >= 0 && \result.layout.stationSlot[i] < \result.layout.perRow))
  //@ ensures forall(i: nat, i + 1 < \result.layout.stationRow.length && i + 1 < \result.layout.stationSlot.length ==> (\result.layout.stationRow[i + 1] === \result.layout.stationRow[i] + 1 ==> \result.layout.stationSlot[i] === \result.layout.perRow - 1))
  //@ ensures forall(i: nat, i < \result.layout.stationX.length && i < \result.layout.stationRow.length && i < \result.layout.stationSlot.length ==> \result.layout.stationX[i] === (\result.layout.narrow ? 0 : (\result.layout.stationRow[i] % 2 === 1 ? 2 + 12 * (\result.layout.perRow - 1 - \result.layout.stationSlot[i]) : 2 + 12 * \result.layout.stationSlot[i])))
  //@ ensures \result.layout.narrow <==> width < 5
  //@ ensures \result.layout.narrow ==> \result.layout.perRow === 1
  //@ ensures \result.layout.fits.length === 7 && \result.layout.perRow === (\result.layout.narrow ? 1 : stationsPerRow(\result.layout.fits))
  //@ ensures (!\result.layout.narrow && \result.layout.perRow > 1) ==> \result.layout.turn + 1 <= width
  //@ ensures \result.commands.length >= 5 * stations.length
  //@ ensures forall(i: nat, forall(k: nat, i < stations.length && k < notesUnder(stations[i]) ==> (commandAt(\result.commands, \result.commands.length - 5 * stations.length + 4 * i + k).kind === "put" && !commandAt(\result.commands, \result.commands.length - 5 * stations.length + 4 * i + k).track && commandAt(\result.commands, \result.commands.length - 5 * stations.length + 4 * i + k).x === numberAt(\result.layout.stationX, i, 0) && commandAt(\result.commands, \result.commands.length - 5 * stations.length + 4 * i + k).y === stationLine(\result.layout, i) + 2 + k && stationLine(\result.layout, i) + 2 + k < \result.cells.length && commandAt(\result.commands, \result.commands.length - 5 * stations.length + 4 * i + k).text === noteShown(stations[i], k, labelRoom(width), ascii))))
  //@ ensures !\result.overlap ==> forall(i: nat, forall(k: nat, forall(j: nat, i < stations.length && k < notesUnder(stations[i]) && j < noteShown(stations[i], k, labelRoom(width), ascii).length && plainCell(noteShown(stations[i], k, labelRoom(width), ascii).slice(j, j + 1)) !== " " && numberAt(\result.layout.stationX, i, 0) + j < width ==> (cellAt(\result.cells, stationLine(\result.layout, i) + 2 + k, numberAt(\result.layout.stationX, i, 0) + j) === plainCell(noteShown(stations[i], k, labelRoom(width), ascii).slice(j, j + 1)) && cellAt(\result.tones, stationLine(\result.layout, i) + 2 + k, numberAt(\result.layout.stationX, i, 0) + j) === noteTone(stations[i], k)))))
  //@ ensures \result.rowLineStart.length === \result.layout.rowStart.length && \result.rowEnd.length === \result.layout.rowStart.length
  //@ ensures forall(r: nat, forall(c: nat, r < \result.layout.rowStart.length && c < (numberAt(\result.layout.rowSize, r, 0) >= 1 ? numberAt(\result.layout.rowSize, r, 0) - 1 : 0) ==> (commandAt(\result.commands, numberAt(\result.rowLineStart, r, 0) + c).kind === "put" && commandAt(\result.commands, numberAt(\result.rowLineStart, r, 0) + c).track && commandAt(\result.commands, numberAt(\result.rowLineStart, r, 0) + c).y === numberAt(\result.layout.rowLine, r, 0) && commandAt(\result.commands, numberAt(\result.rowLineStart, r, 0) + c).x === smaller(numberAt(\result.layout.stationX, numberAt(\result.layout.rowStart, r, 0) + c, 0), numberAt(\result.layout.stationX, numberAt(\result.layout.rowStart, r, 0) + c + 1, 0)) + 1 && commandAt(\result.commands, numberAt(\result.rowLineStart, r, 0) + c).text === segmentText(reachedAt(stations, numberAt(\result.layout.rowStart, r, 0) + c + 1), r % 2 === 1, ascii) && commandAt(\result.commands, numberAt(\result.rowLineStart, r, 0) + c).tones === repeated(reachedAt(stations, numberAt(\result.layout.rowStart, r, 0) + c + 1) ? "d" : "m", commandAt(\result.commands, numberAt(\result.rowLineStart, r, 0) + c).text.length))))
  //@ ensures forall(r: nat, r < \result.layout.rowStart.length && r >= 1 && !\result.layout.narrow ==> (commandAt(\result.commands, numberAt(\result.rowLineStart, r, 0) + (numberAt(\result.layout.rowSize, r, 0) >= 1 ? numberAt(\result.layout.rowSize, r, 0) - 1 : 0)).kind === "put" && commandAt(\result.commands, numberAt(\result.rowLineStart, r, 0) + (numberAt(\result.layout.rowSize, r, 0) >= 1 ? numberAt(\result.layout.rowSize, r, 0) - 1 : 0)).track && commandAt(\result.commands, numberAt(\result.rowLineStart, r, 0) + (numberAt(\result.layout.rowSize, r, 0) >= 1 ? numberAt(\result.layout.rowSize, r, 0) - 1 : 0)).y === numberAt(\result.layout.rowLine, r, 0) && commandAt(\result.commands, numberAt(\result.rowLineStart, r, 0) + (numberAt(\result.layout.rowSize, r, 0) >= 1 ? numberAt(\result.layout.rowSize, r, 0) - 1 : 0)).tones === repeated(reachedAt(stations, numberAt(\result.layout.rowStart, r, 0)) ? "d" : "m", commandAt(\result.commands, numberAt(\result.rowLineStart, r, 0) + (numberAt(\result.layout.rowSize, r, 0) >= 1 ? numberAt(\result.layout.rowSize, r, 0) - 1 : 0)).text.length)))
  //@ ensures forall(r: nat, r + 1 < \result.layout.rowStart.length && !\result.layout.narrow ==> (commandAt(\result.commands, numberAt(\result.rowEnd, r, 0)).kind === "put" && commandAt(\result.commands, numberAt(\result.rowEnd, r, 0)).track && commandAt(\result.commands, numberAt(\result.rowEnd, r, 0)).y === numberAt(\result.layout.rowLine, r, 0) && commandAt(\result.commands, numberAt(\result.rowEnd, r, 0)).tones === repeated(reachedAt(stations, numberAt(\result.layout.rowStart, r + 1, 0)) ? "d" : "m", commandAt(\result.commands, numberAt(\result.rowEnd, r, 0)).text.length)))
```

**Tests**

<details>
<summary>Scenario: no label, note, tag, stub or line is drawn over another, and no line runs into text, at any width in either style</summary>

```gherkin
@unit @passed
Scenario: no label, note, tag, stub or line is drawn over another, and no line runs into text, at any width in either style
  Given the fixture runs
  When  metroRows draws each at every width from 1 to 120, in both styles
  Then  no draw reports an overlap
```

</details>

<details>
<summary>Scenario: two texts on the same cells overlap, even when their characters are the same</summary>

```gherkin
@unit @passed
Scenario: two texts on the same cells overlap, even when their characters are the same
  Given two texts "a" at the same cell
  When  the map composes them
  Then  it reports an overlap
```

</details>

Still open: should a proof also rule out overlaps, an estimated 20 to 30 hours, or do the run-time check in metro.ts and the tests suffice? Until someone answers, the plan assumes the run-time check and the tests stand in for that proof

Still open: does this contract survive the fourth review of metro-map.ts, which is in review and may change its contracts? Until someone answers, the plan assumes it stays as written here

</details>

<details>
<summary>One command at most draws the selected item, and only its cells are in the selected tone</summary>

```mermaid
flowchart LR
  c["commands"] --> s{"selected?"}
  s -- "one at most" --> t["its cells in the selected tone"]
  s -- "every other" --> n["no selected tone"]
```

**Caption:** At most one command is selected, and only its own cells carry the selected tone.

**Formal spec**

[`metro-map.ts:2408-2464`](https://github.com/githubnext/pdd-kit/blob/f2c6f4c3c6108fd137136c2a93e606ae44171930/packages/core/src/progress/metro-map.ts#L2408-L2464)

```typescript
export function metroMap(stations: MapStation[], moves: MapMove[], tags: MapTag[], width: number, ascii: boolean): MetroDrawing {
  // Note: the moves come in their stations' order, as progressGroups lists them.
  //@ requires forall(k: nat, k + 1 < moves.length ==> moves[k].from <= moves[k + 1].from)
  // Every move leaves a station of the map
  //@ requires forall(k: nat, k < moves.length ==> (moves[k].from >= 0 && moves[k].from < stations.length))
  // Every move that isn't a fold goes back to a station of the map, and every station is one of the eight milestones
  //@ requires forall(k: nat, k < moves.length ==> (moves[k].fold || (moves[k].to >= 0 && moves[k].to < stations.length)))
  //@ requires forall(i: nat, i < stations.length ==> (stations[i].milestone >= 0 && stations[i].milestone < 8))
  //@ ensures \result.cells.length === \result.tones.length && \result.cells.length === \result.owners.length
  //@ ensures forall(y: nat, y < \result.cells.length ==> (\result.cells[y].length <= (width > 0 ? width : 0) && \result.tones[y].length === \result.cells[y].length && \result.owners[y].length === \result.cells[y].length))
  //@ ensures stations.length === 0 ==> \result.cells.length === 0
  //@ ensures forall(i: nat, i < stations.length ==> (stationLine(\result.layout, i) >= 0 && stationLine(\result.layout, i) + 1 < \result.cells.length))
  //@ ensures width >= 1 ==> forall(i: nat, i < stations.length ==> (numberAt(\result.layout.stationX, i, 0) >= 0 && numberAt(\result.layout.stationX, i, 0) < width))
  //@ ensures !\result.overlap ==> forall(i: nat, i < stations.length && width >= 1 ==> (cellAt(\result.cells, stationLine(\result.layout, i), numberAt(\result.layout.stationX, i, 0)) === stationMark(stations[i].status, ascii) && cellAt(\result.tones, stationLine(\result.layout, i), numberAt(\result.layout.stationX, i, 0)) === statusTone(stations[i].status) && ownerAt(\result.owners, stationLine(\result.layout, i), numberAt(\result.layout.stationX, i, 0)) === \result.commands.length - stations.length + i))
  //@ ensures !\result.overlap ==> forall(c: nat, c < \result.commands.length && \result.commands[c].kind === "put" && !\result.commands[c].track && \result.commands[c].y >= 0 && \result.commands[c].y < \result.cells.length && \result.commands[c].x >= 0 ==> forall(k: nat, k < \result.commands[c].text.length && plainCell(\result.commands[c].text.slice(k, k + 1)) !== " " && \result.commands[c].x + k < width ==> (cellAt(\result.cells, \result.commands[c].y, \result.commands[c].x + k) === plainCell(\result.commands[c].text.slice(k, k + 1)) && cellAt(\result.tones, \result.commands[c].y, \result.commands[c].x + k) === paintCode(\result.commands[c], k) && ownerAt(\result.owners, \result.commands[c].y, \result.commands[c].x + k) === c)))
  // One command at most draws the selected item, and only its cells are in the selected tone
  //@ ensures forall(c: nat, c < \result.commands.length ==> (\result.commands[c].selected <==> c === \result.selected))
  //@ ensures forall(y: nat, forall(x: nat, y < \result.tones.length && x < \result.tones[y].length && \result.tones[y][x] === "S" ==> (\result.selected >= 0 && \result.selected < \result.commands.length && \result.commands[\result.selected].y === y && \result.commands[\result.selected].x <= x && x < \result.commands[\result.selected].x + \result.commands[\result.selected].text.length)))
  //@ ensures selectedFrom(stations, 0) >= 0 ==> (\result.selected >= 0 && \result.selected < \result.commands.length && \result.commands[\result.selected].kind === "put" && \result.commands[\result.selected].x === numberAt(\result.layout.stationX, selectedFrom(stations, 0), 0) && \result.commands[\result.selected].y === stationLine(\result.layout, selectedFrom(stations, 0)) + 1 && \result.commands[\result.selected].text === cut(milestoneShortName(stations[selectedFrom(stations, 0)].milestone), labelRoom(width), ascii))
  //@ ensures (selectedFrom(stations, 0) < 0 && \result.selected >= 0) ==> (selectedMoveFrom(moves, 0) >= 0 && \result.commands[\result.selected].kind === "put" && \result.commands[\result.selected].y === numberAt(\result.layout.moveLine, selectedMoveFrom(moves, 0), 0))
  //@ ensures (selectedFrom(stations, 0) < 0 && \result.selected >= 0 && moveIsStub(\result.layout, moves[selectedMoveFrom(moves, 0)], selectedMoveFrom(moves, 0))) ==> (\result.commands[\result.selected].text === cut(moveTextFor(moves[selectedMoveFrom(moves, 0)], moves[selectedMoveFrom(moves, 0)].to >= 0 && moves[selectedMoveFrom(moves, 0)].to < stations.length ? stations[moves[selectedMoveFrom(moves, 0)].to].milestone : noStation, ascii), stubRoom(width), ascii) && \result.commands[\result.selected].x === numberAt(\result.layout.moveStart, selectedMoveFrom(moves, 0), numberAt(\result.layout.stationX, moves[selectedMoveFrom(moves, 0)].from, 0)))
  //@ ensures (selectedFrom(stations, 0) < 0 && \result.selected >= 0 && !moveIsStub(\result.layout, moves[selectedMoveFrom(moves, 0)], selectedMoveFrom(moves, 0))) ==> (\result.commands[\result.selected].text === cut(trackLabel(moves[selectedMoveFrom(moves, 0)].clock, ascii), mapGap - 1, ascii) && \result.commands[\result.selected].x > smaller(numberAt(\result.layout.stationX, moves[selectedMoveFrom(moves, 0)].from, 0), numberAt(\result.layout.stationX, moves[selectedMoveFrom(moves, 0)].to, 0)) && \result.commands[\result.selected].x + \result.commands[\result.selected].text.length <= larger(numberAt(\result.layout.stationX, moves[selectedMoveFrom(moves, 0)].from, 0), numberAt(\result.layout.stationX, moves[selectedMoveFrom(moves, 0)].to, 0)))
  //@ ensures (\result.selected >= 0 && !\result.overlap && width >= 1) ==> (\result.selected < \result.commands.length && cellAt(\result.cells, \result.commands[\result.selected].y, \result.commands[\result.selected].x + leadOf(\result.commands[\result.selected].text)) !== " " && cellAt(\result.tones, \result.commands[\result.selected].y, \result.commands[\result.selected].x + leadOf(\result.commands[\result.selected].text)) === "S")
  //@ ensures \result.selected >= 0 <==> (selectedFrom(stations, 0) >= 0 || selectedMoveFrom(moves, 0) >= 0)
  //@ ensures forall(y: nat, forall(x: nat, y < \result.cells.length && x < \result.cells[y].length ==> !isControl(\result.cells[y][x])))
  //@ ensures \result.layout.perRow >= 1 && \result.layout.stationRow.length === stations.length && \result.layout.stationSlot.length === stations.length && \result.layout.stationX.length === stations.length
  //@ ensures stations.length > 0 ==> (\result.layout.stationRow[0] === 0 && \result.layout.stationSlot[0] === 0)
  //@ ensures forall(i: nat, i + 1 < \result.layout.stationRow.length && i + 1 < \result.layout.stationSlot.length ==> ((\result.layout.stationRow[i + 1] === \result.layout.stationRow[i] && \result.layout.stationSlot[i + 1] === \result.layout.stationSlot[i] + 1) || (\result.layout.stationRow[i + 1] === \result.layout.stationRow[i] + 1 && \result.layout.stationSlot[i + 1] === 0)))
  //@ ensures forall(i: nat, i < \result.layout.stationSlot.length ==> (\result.layout.stationSlot[i] >= 0 && \result.layout.stationSlot[i] < \result.layout.perRow))
  //@ ensures forall(i: nat, i + 1 < \result.layout.stationRow.length && i + 1 < \result.layout.stationSlot.length ==> (\result.layout.stationRow[i + 1] === \result.layout.stationRow[i] + 1 ==> \result.layout.stationSlot[i] === \result.layout.perRow - 1))
  //@ ensures forall(i: nat, i < \result.layout.stationX.length && i < \result.layout.stationRow.length && i < \result.layout.stationSlot.length ==> \result.layout.stationX[i] === (\result.layout.narrow ? 0 : (\result.layout.stationRow[i] % 2 === 1 ? 2 + 12 * (\result.layout.perRow - 1 - \result.layout.stationSlot[i]) : 2 + 12 * \result.layout.stationSlot[i])))
  //@ ensures \result.layout.narrow <==> width < 5
  //@ ensures \result.layout.narrow ==> \result.layout.perRow === 1
  //@ ensures \result.layout.fits.length === 7 && \result.layout.perRow === (\result.layout.narrow ? 1 : stationsPerRow(\result.layout.fits))
  //@ ensures (!\result.layout.narrow && \result.layout.perRow > 1) ==> \result.layout.turn + 1 <= width
  //@ ensures \result.commands.length >= 5 * stations.length
  //@ ensures forall(i: nat, forall(k: nat, i < stations.length && k < notesUnder(stations[i]) ==> (commandAt(\result.commands, \result.commands.length - 5 * stations.length + 4 * i + k).kind === "put" && !commandAt(\result.commands, \result.commands.length - 5 * stations.length + 4 * i + k).track && commandAt(\result.commands, \result.commands.length - 5 * stations.length + 4 * i + k).x === numberAt(\result.layout.stationX, i, 0) && commandAt(\result.commands, \result.commands.length - 5 * stations.length + 4 * i + k).y === stationLine(\result.layout, i) + 2 + k && stationLine(\result.layout, i) + 2 + k < \result.cells.length && commandAt(\result.commands, \result.commands.length - 5 * stations.length + 4 * i + k).text === noteShown(stations[i], k, labelRoom(width), ascii))))
  //@ ensures !\result.overlap ==> forall(i: nat, forall(k: nat, forall(j: nat, i < stations.length && k < notesUnder(stations[i]) && j < noteShown(stations[i], k, labelRoom(width), ascii).length && plainCell(noteShown(stations[i], k, labelRoom(width), ascii).slice(j, j + 1)) !== " " && numberAt(\result.layout.stationX, i, 0) + j < width ==> (cellAt(\result.cells, stationLine(\result.layout, i) + 2 + k, numberAt(\result.layout.stationX, i, 0) + j) === plainCell(noteShown(stations[i], k, labelRoom(width), ascii).slice(j, j + 1)) && cellAt(\result.tones, stationLine(\result.layout, i) + 2 + k, numberAt(\result.layout.stationX, i, 0) + j) === noteTone(stations[i], k)))))
  //@ ensures \result.rowLineStart.length === \result.layout.rowStart.length && \result.rowEnd.length === \result.layout.rowStart.length
  //@ ensures forall(r: nat, forall(c: nat, r < \result.layout.rowStart.length && c < (numberAt(\result.layout.rowSize, r, 0) >= 1 ? numberAt(\result.layout.rowSize, r, 0) - 1 : 0) ==> (commandAt(\result.commands, numberAt(\result.rowLineStart, r, 0) + c).kind === "put" && commandAt(\result.commands, numberAt(\result.rowLineStart, r, 0) + c).track && commandAt(\result.commands, numberAt(\result.rowLineStart, r, 0) + c).y === numberAt(\result.layout.rowLine, r, 0) && commandAt(\result.commands, numberAt(\result.rowLineStart, r, 0) + c).x === smaller(numberAt(\result.layout.stationX, numberAt(\result.layout.rowStart, r, 0) + c, 0), numberAt(\result.layout.stationX, numberAt(\result.layout.rowStart, r, 0) + c + 1, 0)) + 1 && commandAt(\result.commands, numberAt(\result.rowLineStart, r, 0) + c).text === segmentText(reachedAt(stations, numberAt(\result.layout.rowStart, r, 0) + c + 1), r % 2 === 1, ascii) && commandAt(\result.commands, numberAt(\result.rowLineStart, r, 0) + c).tones === repeated(reachedAt(stations, numberAt(\result.layout.rowStart, r, 0) + c + 1) ? "d" : "m", commandAt(\result.commands, numberAt(\result.rowLineStart, r, 0) + c).text.length))))
  //@ ensures forall(r: nat, r < \result.layout.rowStart.length && r >= 1 && !\result.layout.narrow ==> (commandAt(\result.commands, numberAt(\result.rowLineStart, r, 0) + (numberAt(\result.layout.rowSize, r, 0) >= 1 ? numberAt(\result.layout.rowSize, r, 0) - 1 : 0)).kind === "put" && commandAt(\result.commands, numberAt(\result.rowLineStart, r, 0) + (numberAt(\result.layout.rowSize, r, 0) >= 1 ? numberAt(\result.layout.rowSize, r, 0) - 1 : 0)).track && commandAt(\result.commands, numberAt(\result.rowLineStart, r, 0) + (numberAt(\result.layout.rowSize, r, 0) >= 1 ? numberAt(\result.layout.rowSize, r, 0) - 1 : 0)).y === numberAt(\result.layout.rowLine, r, 0) && commandAt(\result.commands, numberAt(\result.rowLineStart, r, 0) + (numberAt(\result.layout.rowSize, r, 0) >= 1 ? numberAt(\result.layout.rowSize, r, 0) - 1 : 0)).tones === repeated(reachedAt(stations, numberAt(\result.layout.rowStart, r, 0)) ? "d" : "m", commandAt(\result.commands, numberAt(\result.rowLineStart, r, 0) + (numberAt(\result.layout.rowSize, r, 0) >= 1 ? numberAt(\result.layout.rowSize, r, 0) - 1 : 0)).text.length)))
  //@ ensures forall(r: nat, r + 1 < \result.layout.rowStart.length && !\result.layout.narrow ==> (commandAt(\result.commands, numberAt(\result.rowEnd, r, 0)).kind === "put" && commandAt(\result.commands, numberAt(\result.rowEnd, r, 0)).track && commandAt(\result.commands, numberAt(\result.rowEnd, r, 0)).y === numberAt(\result.layout.rowLine, r, 0) && commandAt(\result.commands, numberAt(\result.rowEnd, r, 0)).tones === repeated(reachedAt(stations, numberAt(\result.layout.rowStart, r + 1, 0)) ? "d" : "m", commandAt(\result.commands, numberAt(\result.rowEnd, r, 0)).text.length)))
```

**Tests**

<details>
<summary>Scenario: each selectable item is drawn exactly once, and only the selected one has the selected tone</summary>

```gherkin
@unit @passed
Scenario: each selectable item is drawn exactly once, and only the selected one has the selected tone
  Given the fixture runs, with each item selected in turn
  When  metroRows draws them
  Then  each item's key shows once, and the selected tone falls only on the selected item
```

</details>

<details>
<summary>Scenario: when two items share the selected key, only the first is drawn selected</summary>

```gherkin
@unit @passed
Scenario: when two items share the selected key, only the first is drawn selected
  Given two items with the same key, that key selected
  When  metroRows draws them
  Then  only the first is in the selected tone
```

</details>

Still open: does this contract survive the fourth review of metro-map.ts, which is in review and may change its contracts? Until someone answers, the plan assumes it stays as written here

</details>

<details>
<summary>The selected item is the first selected station's label, else the first selected move's text on its line</summary>

```mermaid
flowchart LR
  a{"a station selected?"} -- yes --> l["its label, under its mark"]
  a -- no --> m{"a move selected?"}
  m -- yes --> t["its text on its line"]
  m -- no --> n["nothing"]
```

**Caption:** The selection lands on the first selected station's label, else on the first selected move's text.

**Formal spec**

[`metro-map.ts:2408-2464`](https://github.com/githubnext/pdd-kit/blob/f2c6f4c3c6108fd137136c2a93e606ae44171930/packages/core/src/progress/metro-map.ts#L2408-L2464)

```typescript
export function metroMap(stations: MapStation[], moves: MapMove[], tags: MapTag[], width: number, ascii: boolean): MetroDrawing {
  // Note: the moves come in their stations' order, as progressGroups lists them.
  //@ requires forall(k: nat, k + 1 < moves.length ==> moves[k].from <= moves[k + 1].from)
  // Every move leaves a station of the map
  //@ requires forall(k: nat, k < moves.length ==> (moves[k].from >= 0 && moves[k].from < stations.length))
  // Every move that isn't a fold goes back to a station of the map, and every station is one of the eight milestones
  //@ requires forall(k: nat, k < moves.length ==> (moves[k].fold || (moves[k].to >= 0 && moves[k].to < stations.length)))
  //@ requires forall(i: nat, i < stations.length ==> (stations[i].milestone >= 0 && stations[i].milestone < 8))
  //@ ensures \result.cells.length === \result.tones.length && \result.cells.length === \result.owners.length
  //@ ensures forall(y: nat, y < \result.cells.length ==> (\result.cells[y].length <= (width > 0 ? width : 0) && \result.tones[y].length === \result.cells[y].length && \result.owners[y].length === \result.cells[y].length))
  //@ ensures stations.length === 0 ==> \result.cells.length === 0
  //@ ensures forall(i: nat, i < stations.length ==> (stationLine(\result.layout, i) >= 0 && stationLine(\result.layout, i) + 1 < \result.cells.length))
  //@ ensures width >= 1 ==> forall(i: nat, i < stations.length ==> (numberAt(\result.layout.stationX, i, 0) >= 0 && numberAt(\result.layout.stationX, i, 0) < width))
  //@ ensures !\result.overlap ==> forall(i: nat, i < stations.length && width >= 1 ==> (cellAt(\result.cells, stationLine(\result.layout, i), numberAt(\result.layout.stationX, i, 0)) === stationMark(stations[i].status, ascii) && cellAt(\result.tones, stationLine(\result.layout, i), numberAt(\result.layout.stationX, i, 0)) === statusTone(stations[i].status) && ownerAt(\result.owners, stationLine(\result.layout, i), numberAt(\result.layout.stationX, i, 0)) === \result.commands.length - stations.length + i))
  //@ ensures !\result.overlap ==> forall(c: nat, c < \result.commands.length && \result.commands[c].kind === "put" && !\result.commands[c].track && \result.commands[c].y >= 0 && \result.commands[c].y < \result.cells.length && \result.commands[c].x >= 0 ==> forall(k: nat, k < \result.commands[c].text.length && plainCell(\result.commands[c].text.slice(k, k + 1)) !== " " && \result.commands[c].x + k < width ==> (cellAt(\result.cells, \result.commands[c].y, \result.commands[c].x + k) === plainCell(\result.commands[c].text.slice(k, k + 1)) && cellAt(\result.tones, \result.commands[c].y, \result.commands[c].x + k) === paintCode(\result.commands[c], k) && ownerAt(\result.owners, \result.commands[c].y, \result.commands[c].x + k) === c)))
  //@ ensures forall(c: nat, c < \result.commands.length ==> (\result.commands[c].selected <==> c === \result.selected))
  //@ ensures forall(y: nat, forall(x: nat, y < \result.tones.length && x < \result.tones[y].length && \result.tones[y][x] === "S" ==> (\result.selected >= 0 && \result.selected < \result.commands.length && \result.commands[\result.selected].y === y && \result.commands[\result.selected].x <= x && x < \result.commands[\result.selected].x + \result.commands[\result.selected].text.length)))
  // The selected item is the first selected station's label, else the first selected move's text on its line
  //@ ensures selectedFrom(stations, 0) >= 0 ==> (\result.selected >= 0 && \result.selected < \result.commands.length && \result.commands[\result.selected].kind === "put" && \result.commands[\result.selected].x === numberAt(\result.layout.stationX, selectedFrom(stations, 0), 0) && \result.commands[\result.selected].y === stationLine(\result.layout, selectedFrom(stations, 0)) + 1 && \result.commands[\result.selected].text === cut(milestoneShortName(stations[selectedFrom(stations, 0)].milestone), labelRoom(width), ascii))
  //@ ensures (selectedFrom(stations, 0) < 0 && \result.selected >= 0) ==> (selectedMoveFrom(moves, 0) >= 0 && \result.commands[\result.selected].kind === "put" && \result.commands[\result.selected].y === numberAt(\result.layout.moveLine, selectedMoveFrom(moves, 0), 0))
  //@ ensures (selectedFrom(stations, 0) < 0 && \result.selected >= 0 && moveIsStub(\result.layout, moves[selectedMoveFrom(moves, 0)], selectedMoveFrom(moves, 0))) ==> (\result.commands[\result.selected].text === cut(moveTextFor(moves[selectedMoveFrom(moves, 0)], moves[selectedMoveFrom(moves, 0)].to >= 0 && moves[selectedMoveFrom(moves, 0)].to < stations.length ? stations[moves[selectedMoveFrom(moves, 0)].to].milestone : noStation, ascii), stubRoom(width), ascii) && \result.commands[\result.selected].x === numberAt(\result.layout.moveStart, selectedMoveFrom(moves, 0), numberAt(\result.layout.stationX, moves[selectedMoveFrom(moves, 0)].from, 0)))
  //@ ensures (selectedFrom(stations, 0) < 0 && \result.selected >= 0 && !moveIsStub(\result.layout, moves[selectedMoveFrom(moves, 0)], selectedMoveFrom(moves, 0))) ==> (\result.commands[\result.selected].text === cut(trackLabel(moves[selectedMoveFrom(moves, 0)].clock, ascii), mapGap - 1, ascii) && \result.commands[\result.selected].x > smaller(numberAt(\result.layout.stationX, moves[selectedMoveFrom(moves, 0)].from, 0), numberAt(\result.layout.stationX, moves[selectedMoveFrom(moves, 0)].to, 0)) && \result.commands[\result.selected].x + \result.commands[\result.selected].text.length <= larger(numberAt(\result.layout.stationX, moves[selectedMoveFrom(moves, 0)].from, 0), numberAt(\result.layout.stationX, moves[selectedMoveFrom(moves, 0)].to, 0)))
  //@ ensures (\result.selected >= 0 && !\result.overlap && width >= 1) ==> (\result.selected < \result.commands.length && cellAt(\result.cells, \result.commands[\result.selected].y, \result.commands[\result.selected].x + leadOf(\result.commands[\result.selected].text)) !== " " && cellAt(\result.tones, \result.commands[\result.selected].y, \result.commands[\result.selected].x + leadOf(\result.commands[\result.selected].text)) === "S")
  //@ ensures \result.selected >= 0 <==> (selectedFrom(stations, 0) >= 0 || selectedMoveFrom(moves, 0) >= 0)
  //@ ensures forall(y: nat, forall(x: nat, y < \result.cells.length && x < \result.cells[y].length ==> !isControl(\result.cells[y][x])))
  //@ ensures \result.layout.perRow >= 1 && \result.layout.stationRow.length === stations.length && \result.layout.stationSlot.length === stations.length && \result.layout.stationX.length === stations.length
  //@ ensures stations.length > 0 ==> (\result.layout.stationRow[0] === 0 && \result.layout.stationSlot[0] === 0)
  //@ ensures forall(i: nat, i + 1 < \result.layout.stationRow.length && i + 1 < \result.layout.stationSlot.length ==> ((\result.layout.stationRow[i + 1] === \result.layout.stationRow[i] && \result.layout.stationSlot[i + 1] === \result.layout.stationSlot[i] + 1) || (\result.layout.stationRow[i + 1] === \result.layout.stationRow[i] + 1 && \result.layout.stationSlot[i + 1] === 0)))
  //@ ensures forall(i: nat, i < \result.layout.stationSlot.length ==> (\result.layout.stationSlot[i] >= 0 && \result.layout.stationSlot[i] < \result.layout.perRow))
  //@ ensures forall(i: nat, i + 1 < \result.layout.stationRow.length && i + 1 < \result.layout.stationSlot.length ==> (\result.layout.stationRow[i + 1] === \result.layout.stationRow[i] + 1 ==> \result.layout.stationSlot[i] === \result.layout.perRow - 1))
  //@ ensures forall(i: nat, i < \result.layout.stationX.length && i < \result.layout.stationRow.length && i < \result.layout.stationSlot.length ==> \result.layout.stationX[i] === (\result.layout.narrow ? 0 : (\result.layout.stationRow[i] % 2 === 1 ? 2 + 12 * (\result.layout.perRow - 1 - \result.layout.stationSlot[i]) : 2 + 12 * \result.layout.stationSlot[i])))
  //@ ensures \result.layout.narrow <==> width < 5
  //@ ensures \result.layout.narrow ==> \result.layout.perRow === 1
  //@ ensures \result.layout.fits.length === 7 && \result.layout.perRow === (\result.layout.narrow ? 1 : stationsPerRow(\result.layout.fits))
  //@ ensures (!\result.layout.narrow && \result.layout.perRow > 1) ==> \result.layout.turn + 1 <= width
  //@ ensures \result.commands.length >= 5 * stations.length
  //@ ensures forall(i: nat, forall(k: nat, i < stations.length && k < notesUnder(stations[i]) ==> (commandAt(\result.commands, \result.commands.length - 5 * stations.length + 4 * i + k).kind === "put" && !commandAt(\result.commands, \result.commands.length - 5 * stations.length + 4 * i + k).track && commandAt(\result.commands, \result.commands.length - 5 * stations.length + 4 * i + k).x === numberAt(\result.layout.stationX, i, 0) && commandAt(\result.commands, \result.commands.length - 5 * stations.length + 4 * i + k).y === stationLine(\result.layout, i) + 2 + k && stationLine(\result.layout, i) + 2 + k < \result.cells.length && commandAt(\result.commands, \result.commands.length - 5 * stations.length + 4 * i + k).text === noteShown(stations[i], k, labelRoom(width), ascii))))
  //@ ensures !\result.overlap ==> forall(i: nat, forall(k: nat, forall(j: nat, i < stations.length && k < notesUnder(stations[i]) && j < noteShown(stations[i], k, labelRoom(width), ascii).length && plainCell(noteShown(stations[i], k, labelRoom(width), ascii).slice(j, j + 1)) !== " " && numberAt(\result.layout.stationX, i, 0) + j < width ==> (cellAt(\result.cells, stationLine(\result.layout, i) + 2 + k, numberAt(\result.layout.stationX, i, 0) + j) === plainCell(noteShown(stations[i], k, labelRoom(width), ascii).slice(j, j + 1)) && cellAt(\result.tones, stationLine(\result.layout, i) + 2 + k, numberAt(\result.layout.stationX, i, 0) + j) === noteTone(stations[i], k)))))
  //@ ensures \result.rowLineStart.length === \result.layout.rowStart.length && \result.rowEnd.length === \result.layout.rowStart.length
  //@ ensures forall(r: nat, forall(c: nat, r < \result.layout.rowStart.length && c < (numberAt(\result.layout.rowSize, r, 0) >= 1 ? numberAt(\result.layout.rowSize, r, 0) - 1 : 0) ==> (commandAt(\result.commands, numberAt(\result.rowLineStart, r, 0) + c).kind === "put" && commandAt(\result.commands, numberAt(\result.rowLineStart, r, 0) + c).track && commandAt(\result.commands, numberAt(\result.rowLineStart, r, 0) + c).y === numberAt(\result.layout.rowLine, r, 0) && commandAt(\result.commands, numberAt(\result.rowLineStart, r, 0) + c).x === smaller(numberAt(\result.layout.stationX, numberAt(\result.layout.rowStart, r, 0) + c, 0), numberAt(\result.layout.stationX, numberAt(\result.layout.rowStart, r, 0) + c + 1, 0)) + 1 && commandAt(\result.commands, numberAt(\result.rowLineStart, r, 0) + c).text === segmentText(reachedAt(stations, numberAt(\result.layout.rowStart, r, 0) + c + 1), r % 2 === 1, ascii) && commandAt(\result.commands, numberAt(\result.rowLineStart, r, 0) + c).tones === repeated(reachedAt(stations, numberAt(\result.layout.rowStart, r, 0) + c + 1) ? "d" : "m", commandAt(\result.commands, numberAt(\result.rowLineStart, r, 0) + c).text.length))))
  //@ ensures forall(r: nat, r < \result.layout.rowStart.length && r >= 1 && !\result.layout.narrow ==> (commandAt(\result.commands, numberAt(\result.rowLineStart, r, 0) + (numberAt(\result.layout.rowSize, r, 0) >= 1 ? numberAt(\result.layout.rowSize, r, 0) - 1 : 0)).kind === "put" && commandAt(\result.commands, numberAt(\result.rowLineStart, r, 0) + (numberAt(\result.layout.rowSize, r, 0) >= 1 ? numberAt(\result.layout.rowSize, r, 0) - 1 : 0)).track && commandAt(\result.commands, numberAt(\result.rowLineStart, r, 0) + (numberAt(\result.layout.rowSize, r, 0) >= 1 ? numberAt(\result.layout.rowSize, r, 0) - 1 : 0)).y === numberAt(\result.layout.rowLine, r, 0) && commandAt(\result.commands, numberAt(\result.rowLineStart, r, 0) + (numberAt(\result.layout.rowSize, r, 0) >= 1 ? numberAt(\result.layout.rowSize, r, 0) - 1 : 0)).tones === repeated(reachedAt(stations, numberAt(\result.layout.rowStart, r, 0)) ? "d" : "m", commandAt(\result.commands, numberAt(\result.rowLineStart, r, 0) + (numberAt(\result.layout.rowSize, r, 0) >= 1 ? numberAt(\result.layout.rowSize, r, 0) - 1 : 0)).text.length)))
  //@ ensures forall(r: nat, r + 1 < \result.layout.rowStart.length && !\result.layout.narrow ==> (commandAt(\result.commands, numberAt(\result.rowEnd, r, 0)).kind === "put" && commandAt(\result.commands, numberAt(\result.rowEnd, r, 0)).track && commandAt(\result.commands, numberAt(\result.rowEnd, r, 0)).y === numberAt(\result.layout.rowLine, r, 0) && commandAt(\result.commands, numberAt(\result.rowEnd, r, 0)).tones === repeated(reachedAt(stations, numberAt(\result.layout.rowStart, r + 1, 0)) ? "d" : "m", commandAt(\result.commands, numberAt(\result.rowEnd, r, 0)).text.length)))
```

**Tests**

<details>
<summary>Scenario: the map draws one command as its selected item when a station is selected</summary>

```gherkin
@test @proved @spotMapSelection
Scenario: the map draws one command as its selected item when a station is selected
  Given intent done and the contracts now and selected, at 40 columns
  When  metroMap draws the map
  Then  its selected command is one of its commands
```

</details>

<details>
<summary>Scenario: the map never draws no selection when a station is selected</summary>

```gherkin
@test @refuted @refuteMapSelection
Scenario: the map never draws no selection when a station is selected
  Given the same stations
  When  a test claims the check returns 0
  Then  LemmaScript refuses that claim
```

</details>

Still open: does this contract survive the fourth review of metro-map.ts, which is in review and may change its contracts? Until someone answers, the plan assumes it stays as written here

</details>

<details>
<summary>Something is drawn selected exactly when a station or a move is selected</summary>

```mermaid
flowchart LR
  p{"a station or a move selected?"} -- yes --> s["one command selected"]
  p -- no --> n["nothing selected"]
```

**Caption:** metroMap requires every move to leave a station of the map, so a selected move always has a command that draws it.

**Formal spec**

[`metro-map.ts:2408-2464`](https://github.com/githubnext/pdd-kit/blob/f2c6f4c3c6108fd137136c2a93e606ae44171930/packages/core/src/progress/metro-map.ts#L2408-L2464)

```typescript
export function metroMap(stations: MapStation[], moves: MapMove[], tags: MapTag[], width: number, ascii: boolean): MetroDrawing {
  // Note: the moves come in their stations' order, as progressGroups lists them.
  //@ requires forall(k: nat, k + 1 < moves.length ==> moves[k].from <= moves[k + 1].from)
  // Every move leaves a station of the map
  //@ requires forall(k: nat, k < moves.length ==> (moves[k].from >= 0 && moves[k].from < stations.length))
  // Every move that isn't a fold goes back to a station of the map, and every station is one of the eight milestones
  //@ requires forall(k: nat, k < moves.length ==> (moves[k].fold || (moves[k].to >= 0 && moves[k].to < stations.length)))
  //@ requires forall(i: nat, i < stations.length ==> (stations[i].milestone >= 0 && stations[i].milestone < 8))
  //@ ensures \result.cells.length === \result.tones.length && \result.cells.length === \result.owners.length
  //@ ensures forall(y: nat, y < \result.cells.length ==> (\result.cells[y].length <= (width > 0 ? width : 0) && \result.tones[y].length === \result.cells[y].length && \result.owners[y].length === \result.cells[y].length))
  //@ ensures stations.length === 0 ==> \result.cells.length === 0
  //@ ensures forall(i: nat, i < stations.length ==> (stationLine(\result.layout, i) >= 0 && stationLine(\result.layout, i) + 1 < \result.cells.length))
  //@ ensures width >= 1 ==> forall(i: nat, i < stations.length ==> (numberAt(\result.layout.stationX, i, 0) >= 0 && numberAt(\result.layout.stationX, i, 0) < width))
  //@ ensures !\result.overlap ==> forall(i: nat, i < stations.length && width >= 1 ==> (cellAt(\result.cells, stationLine(\result.layout, i), numberAt(\result.layout.stationX, i, 0)) === stationMark(stations[i].status, ascii) && cellAt(\result.tones, stationLine(\result.layout, i), numberAt(\result.layout.stationX, i, 0)) === statusTone(stations[i].status) && ownerAt(\result.owners, stationLine(\result.layout, i), numberAt(\result.layout.stationX, i, 0)) === \result.commands.length - stations.length + i))
  //@ ensures !\result.overlap ==> forall(c: nat, c < \result.commands.length && \result.commands[c].kind === "put" && !\result.commands[c].track && \result.commands[c].y >= 0 && \result.commands[c].y < \result.cells.length && \result.commands[c].x >= 0 ==> forall(k: nat, k < \result.commands[c].text.length && plainCell(\result.commands[c].text.slice(k, k + 1)) !== " " && \result.commands[c].x + k < width ==> (cellAt(\result.cells, \result.commands[c].y, \result.commands[c].x + k) === plainCell(\result.commands[c].text.slice(k, k + 1)) && cellAt(\result.tones, \result.commands[c].y, \result.commands[c].x + k) === paintCode(\result.commands[c], k) && ownerAt(\result.owners, \result.commands[c].y, \result.commands[c].x + k) === c)))
  //@ ensures forall(c: nat, c < \result.commands.length ==> (\result.commands[c].selected <==> c === \result.selected))
  //@ ensures forall(y: nat, forall(x: nat, y < \result.tones.length && x < \result.tones[y].length && \result.tones[y][x] === "S" ==> (\result.selected >= 0 && \result.selected < \result.commands.length && \result.commands[\result.selected].y === y && \result.commands[\result.selected].x <= x && x < \result.commands[\result.selected].x + \result.commands[\result.selected].text.length)))
  //@ ensures selectedFrom(stations, 0) >= 0 ==> (\result.selected >= 0 && \result.selected < \result.commands.length && \result.commands[\result.selected].kind === "put" && \result.commands[\result.selected].x === numberAt(\result.layout.stationX, selectedFrom(stations, 0), 0) && \result.commands[\result.selected].y === stationLine(\result.layout, selectedFrom(stations, 0)) + 1 && \result.commands[\result.selected].text === cut(milestoneShortName(stations[selectedFrom(stations, 0)].milestone), labelRoom(width), ascii))
  //@ ensures (selectedFrom(stations, 0) < 0 && \result.selected >= 0) ==> (selectedMoveFrom(moves, 0) >= 0 && \result.commands[\result.selected].kind === "put" && \result.commands[\result.selected].y === numberAt(\result.layout.moveLine, selectedMoveFrom(moves, 0), 0))
  //@ ensures (selectedFrom(stations, 0) < 0 && \result.selected >= 0 && moveIsStub(\result.layout, moves[selectedMoveFrom(moves, 0)], selectedMoveFrom(moves, 0))) ==> (\result.commands[\result.selected].text === cut(moveTextFor(moves[selectedMoveFrom(moves, 0)], moves[selectedMoveFrom(moves, 0)].to >= 0 && moves[selectedMoveFrom(moves, 0)].to < stations.length ? stations[moves[selectedMoveFrom(moves, 0)].to].milestone : noStation, ascii), stubRoom(width), ascii) && \result.commands[\result.selected].x === numberAt(\result.layout.moveStart, selectedMoveFrom(moves, 0), numberAt(\result.layout.stationX, moves[selectedMoveFrom(moves, 0)].from, 0)))
  //@ ensures (selectedFrom(stations, 0) < 0 && \result.selected >= 0 && !moveIsStub(\result.layout, moves[selectedMoveFrom(moves, 0)], selectedMoveFrom(moves, 0))) ==> (\result.commands[\result.selected].text === cut(trackLabel(moves[selectedMoveFrom(moves, 0)].clock, ascii), mapGap - 1, ascii) && \result.commands[\result.selected].x > smaller(numberAt(\result.layout.stationX, moves[selectedMoveFrom(moves, 0)].from, 0), numberAt(\result.layout.stationX, moves[selectedMoveFrom(moves, 0)].to, 0)) && \result.commands[\result.selected].x + \result.commands[\result.selected].text.length <= larger(numberAt(\result.layout.stationX, moves[selectedMoveFrom(moves, 0)].from, 0), numberAt(\result.layout.stationX, moves[selectedMoveFrom(moves, 0)].to, 0)))
  //@ ensures (\result.selected >= 0 && !\result.overlap && width >= 1) ==> (\result.selected < \result.commands.length && cellAt(\result.cells, \result.commands[\result.selected].y, \result.commands[\result.selected].x + leadOf(\result.commands[\result.selected].text)) !== " " && cellAt(\result.tones, \result.commands[\result.selected].y, \result.commands[\result.selected].x + leadOf(\result.commands[\result.selected].text)) === "S")
  // Something is drawn selected exactly when a station or a move is selected
  //@ ensures \result.selected >= 0 <==> (selectedFrom(stations, 0) >= 0 || selectedMoveFrom(moves, 0) >= 0)
  //@ ensures forall(y: nat, forall(x: nat, y < \result.cells.length && x < \result.cells[y].length ==> !isControl(\result.cells[y][x])))
  //@ ensures \result.layout.perRow >= 1 && \result.layout.stationRow.length === stations.length && \result.layout.stationSlot.length === stations.length && \result.layout.stationX.length === stations.length
  //@ ensures stations.length > 0 ==> (\result.layout.stationRow[0] === 0 && \result.layout.stationSlot[0] === 0)
  //@ ensures forall(i: nat, i + 1 < \result.layout.stationRow.length && i + 1 < \result.layout.stationSlot.length ==> ((\result.layout.stationRow[i + 1] === \result.layout.stationRow[i] && \result.layout.stationSlot[i + 1] === \result.layout.stationSlot[i] + 1) || (\result.layout.stationRow[i + 1] === \result.layout.stationRow[i] + 1 && \result.layout.stationSlot[i + 1] === 0)))
  //@ ensures forall(i: nat, i < \result.layout.stationSlot.length ==> (\result.layout.stationSlot[i] >= 0 && \result.layout.stationSlot[i] < \result.layout.perRow))
  //@ ensures forall(i: nat, i + 1 < \result.layout.stationRow.length && i + 1 < \result.layout.stationSlot.length ==> (\result.layout.stationRow[i + 1] === \result.layout.stationRow[i] + 1 ==> \result.layout.stationSlot[i] === \result.layout.perRow - 1))
  //@ ensures forall(i: nat, i < \result.layout.stationX.length && i < \result.layout.stationRow.length && i < \result.layout.stationSlot.length ==> \result.layout.stationX[i] === (\result.layout.narrow ? 0 : (\result.layout.stationRow[i] % 2 === 1 ? 2 + 12 * (\result.layout.perRow - 1 - \result.layout.stationSlot[i]) : 2 + 12 * \result.layout.stationSlot[i])))
  //@ ensures \result.layout.narrow <==> width < 5
  //@ ensures \result.layout.narrow ==> \result.layout.perRow === 1
  //@ ensures \result.layout.fits.length === 7 && \result.layout.perRow === (\result.layout.narrow ? 1 : stationsPerRow(\result.layout.fits))
  //@ ensures (!\result.layout.narrow && \result.layout.perRow > 1) ==> \result.layout.turn + 1 <= width
  //@ ensures \result.commands.length >= 5 * stations.length
  //@ ensures forall(i: nat, forall(k: nat, i < stations.length && k < notesUnder(stations[i]) ==> (commandAt(\result.commands, \result.commands.length - 5 * stations.length + 4 * i + k).kind === "put" && !commandAt(\result.commands, \result.commands.length - 5 * stations.length + 4 * i + k).track && commandAt(\result.commands, \result.commands.length - 5 * stations.length + 4 * i + k).x === numberAt(\result.layout.stationX, i, 0) && commandAt(\result.commands, \result.commands.length - 5 * stations.length + 4 * i + k).y === stationLine(\result.layout, i) + 2 + k && stationLine(\result.layout, i) + 2 + k < \result.cells.length && commandAt(\result.commands, \result.commands.length - 5 * stations.length + 4 * i + k).text === noteShown(stations[i], k, labelRoom(width), ascii))))
  //@ ensures !\result.overlap ==> forall(i: nat, forall(k: nat, forall(j: nat, i < stations.length && k < notesUnder(stations[i]) && j < noteShown(stations[i], k, labelRoom(width), ascii).length && plainCell(noteShown(stations[i], k, labelRoom(width), ascii).slice(j, j + 1)) !== " " && numberAt(\result.layout.stationX, i, 0) + j < width ==> (cellAt(\result.cells, stationLine(\result.layout, i) + 2 + k, numberAt(\result.layout.stationX, i, 0) + j) === plainCell(noteShown(stations[i], k, labelRoom(width), ascii).slice(j, j + 1)) && cellAt(\result.tones, stationLine(\result.layout, i) + 2 + k, numberAt(\result.layout.stationX, i, 0) + j) === noteTone(stations[i], k)))))
  //@ ensures \result.rowLineStart.length === \result.layout.rowStart.length && \result.rowEnd.length === \result.layout.rowStart.length
  //@ ensures forall(r: nat, forall(c: nat, r < \result.layout.rowStart.length && c < (numberAt(\result.layout.rowSize, r, 0) >= 1 ? numberAt(\result.layout.rowSize, r, 0) - 1 : 0) ==> (commandAt(\result.commands, numberAt(\result.rowLineStart, r, 0) + c).kind === "put" && commandAt(\result.commands, numberAt(\result.rowLineStart, r, 0) + c).track && commandAt(\result.commands, numberAt(\result.rowLineStart, r, 0) + c).y === numberAt(\result.layout.rowLine, r, 0) && commandAt(\result.commands, numberAt(\result.rowLineStart, r, 0) + c).x === smaller(numberAt(\result.layout.stationX, numberAt(\result.layout.rowStart, r, 0) + c, 0), numberAt(\result.layout.stationX, numberAt(\result.layout.rowStart, r, 0) + c + 1, 0)) + 1 && commandAt(\result.commands, numberAt(\result.rowLineStart, r, 0) + c).text === segmentText(reachedAt(stations, numberAt(\result.layout.rowStart, r, 0) + c + 1), r % 2 === 1, ascii) && commandAt(\result.commands, numberAt(\result.rowLineStart, r, 0) + c).tones === repeated(reachedAt(stations, numberAt(\result.layout.rowStart, r, 0) + c + 1) ? "d" : "m", commandAt(\result.commands, numberAt(\result.rowLineStart, r, 0) + c).text.length))))
  //@ ensures forall(r: nat, r < \result.layout.rowStart.length && r >= 1 && !\result.layout.narrow ==> (commandAt(\result.commands, numberAt(\result.rowLineStart, r, 0) + (numberAt(\result.layout.rowSize, r, 0) >= 1 ? numberAt(\result.layout.rowSize, r, 0) - 1 : 0)).kind === "put" && commandAt(\result.commands, numberAt(\result.rowLineStart, r, 0) + (numberAt(\result.layout.rowSize, r, 0) >= 1 ? numberAt(\result.layout.rowSize, r, 0) - 1 : 0)).track && commandAt(\result.commands, numberAt(\result.rowLineStart, r, 0) + (numberAt(\result.layout.rowSize, r, 0) >= 1 ? numberAt(\result.layout.rowSize, r, 0) - 1 : 0)).y === numberAt(\result.layout.rowLine, r, 0) && commandAt(\result.commands, numberAt(\result.rowLineStart, r, 0) + (numberAt(\result.layout.rowSize, r, 0) >= 1 ? numberAt(\result.layout.rowSize, r, 0) - 1 : 0)).tones === repeated(reachedAt(stations, numberAt(\result.layout.rowStart, r, 0)) ? "d" : "m", commandAt(\result.commands, numberAt(\result.rowLineStart, r, 0) + (numberAt(\result.layout.rowSize, r, 0) >= 1 ? numberAt(\result.layout.rowSize, r, 0) - 1 : 0)).text.length)))
  //@ ensures forall(r: nat, r + 1 < \result.layout.rowStart.length && !\result.layout.narrow ==> (commandAt(\result.commands, numberAt(\result.rowEnd, r, 0)).kind === "put" && commandAt(\result.commands, numberAt(\result.rowEnd, r, 0)).track && commandAt(\result.commands, numberAt(\result.rowEnd, r, 0)).y === numberAt(\result.layout.rowLine, r, 0) && commandAt(\result.commands, numberAt(\result.rowEnd, r, 0)).tones === repeated(reachedAt(stations, numberAt(\result.layout.rowStart, r + 1, 0)) ? "d" : "m", commandAt(\result.commands, numberAt(\result.rowEnd, r, 0)).text.length)))
```

**Tests**

<details>
<summary>Scenario: a jump leaves the station its source names, and one whose source has no station is left out with its selection</summary>

```gherkin
@unit @passed
Scenario: a jump leaves the station its source names, and one whose source has no station is left out with its selection
  Given a two-station map with a selected jump from milestone 5
  When  metroRows draws it
  Then  the jump is left out, and nothing is drawn selected
```

</details>

Still open: does this contract survive the fourth review of metro-map.ts, which is in review and may change its contracts? Until someone answers, the plan assumes it stays as written here

</details>

<details>
<summary>No cell holds a control character</summary>

```mermaid
flowchart LR
  t["a text with ESC or a line break"] --> s["a space in its cell"]
```

**Caption:** A control character in a station's or a loop's words reaches no cell, so the map can't drive the terminal.

**Formal spec**

[`metro-map.ts:2408-2464`](https://github.com/githubnext/pdd-kit/blob/f2c6f4c3c6108fd137136c2a93e606ae44171930/packages/core/src/progress/metro-map.ts#L2408-L2464)

```typescript
export function metroMap(stations: MapStation[], moves: MapMove[], tags: MapTag[], width: number, ascii: boolean): MetroDrawing {
  // Note: the moves come in their stations' order, as progressGroups lists them.
  //@ requires forall(k: nat, k + 1 < moves.length ==> moves[k].from <= moves[k + 1].from)
  // Every move leaves a station of the map
  //@ requires forall(k: nat, k < moves.length ==> (moves[k].from >= 0 && moves[k].from < stations.length))
  // Every move that isn't a fold goes back to a station of the map, and every station is one of the eight milestones
  //@ requires forall(k: nat, k < moves.length ==> (moves[k].fold || (moves[k].to >= 0 && moves[k].to < stations.length)))
  //@ requires forall(i: nat, i < stations.length ==> (stations[i].milestone >= 0 && stations[i].milestone < 8))
  //@ ensures \result.cells.length === \result.tones.length && \result.cells.length === \result.owners.length
  //@ ensures forall(y: nat, y < \result.cells.length ==> (\result.cells[y].length <= (width > 0 ? width : 0) && \result.tones[y].length === \result.cells[y].length && \result.owners[y].length === \result.cells[y].length))
  //@ ensures stations.length === 0 ==> \result.cells.length === 0
  //@ ensures forall(i: nat, i < stations.length ==> (stationLine(\result.layout, i) >= 0 && stationLine(\result.layout, i) + 1 < \result.cells.length))
  //@ ensures width >= 1 ==> forall(i: nat, i < stations.length ==> (numberAt(\result.layout.stationX, i, 0) >= 0 && numberAt(\result.layout.stationX, i, 0) < width))
  //@ ensures !\result.overlap ==> forall(i: nat, i < stations.length && width >= 1 ==> (cellAt(\result.cells, stationLine(\result.layout, i), numberAt(\result.layout.stationX, i, 0)) === stationMark(stations[i].status, ascii) && cellAt(\result.tones, stationLine(\result.layout, i), numberAt(\result.layout.stationX, i, 0)) === statusTone(stations[i].status) && ownerAt(\result.owners, stationLine(\result.layout, i), numberAt(\result.layout.stationX, i, 0)) === \result.commands.length - stations.length + i))
  //@ ensures !\result.overlap ==> forall(c: nat, c < \result.commands.length && \result.commands[c].kind === "put" && !\result.commands[c].track && \result.commands[c].y >= 0 && \result.commands[c].y < \result.cells.length && \result.commands[c].x >= 0 ==> forall(k: nat, k < \result.commands[c].text.length && plainCell(\result.commands[c].text.slice(k, k + 1)) !== " " && \result.commands[c].x + k < width ==> (cellAt(\result.cells, \result.commands[c].y, \result.commands[c].x + k) === plainCell(\result.commands[c].text.slice(k, k + 1)) && cellAt(\result.tones, \result.commands[c].y, \result.commands[c].x + k) === paintCode(\result.commands[c], k) && ownerAt(\result.owners, \result.commands[c].y, \result.commands[c].x + k) === c)))
  //@ ensures forall(c: nat, c < \result.commands.length ==> (\result.commands[c].selected <==> c === \result.selected))
  //@ ensures forall(y: nat, forall(x: nat, y < \result.tones.length && x < \result.tones[y].length && \result.tones[y][x] === "S" ==> (\result.selected >= 0 && \result.selected < \result.commands.length && \result.commands[\result.selected].y === y && \result.commands[\result.selected].x <= x && x < \result.commands[\result.selected].x + \result.commands[\result.selected].text.length)))
  //@ ensures selectedFrom(stations, 0) >= 0 ==> (\result.selected >= 0 && \result.selected < \result.commands.length && \result.commands[\result.selected].kind === "put" && \result.commands[\result.selected].x === numberAt(\result.layout.stationX, selectedFrom(stations, 0), 0) && \result.commands[\result.selected].y === stationLine(\result.layout, selectedFrom(stations, 0)) + 1 && \result.commands[\result.selected].text === cut(milestoneShortName(stations[selectedFrom(stations, 0)].milestone), labelRoom(width), ascii))
  //@ ensures (selectedFrom(stations, 0) < 0 && \result.selected >= 0) ==> (selectedMoveFrom(moves, 0) >= 0 && \result.commands[\result.selected].kind === "put" && \result.commands[\result.selected].y === numberAt(\result.layout.moveLine, selectedMoveFrom(moves, 0), 0))
  //@ ensures (selectedFrom(stations, 0) < 0 && \result.selected >= 0 && moveIsStub(\result.layout, moves[selectedMoveFrom(moves, 0)], selectedMoveFrom(moves, 0))) ==> (\result.commands[\result.selected].text === cut(moveTextFor(moves[selectedMoveFrom(moves, 0)], moves[selectedMoveFrom(moves, 0)].to >= 0 && moves[selectedMoveFrom(moves, 0)].to < stations.length ? stations[moves[selectedMoveFrom(moves, 0)].to].milestone : noStation, ascii), stubRoom(width), ascii) && \result.commands[\result.selected].x === numberAt(\result.layout.moveStart, selectedMoveFrom(moves, 0), numberAt(\result.layout.stationX, moves[selectedMoveFrom(moves, 0)].from, 0)))
  //@ ensures (selectedFrom(stations, 0) < 0 && \result.selected >= 0 && !moveIsStub(\result.layout, moves[selectedMoveFrom(moves, 0)], selectedMoveFrom(moves, 0))) ==> (\result.commands[\result.selected].text === cut(trackLabel(moves[selectedMoveFrom(moves, 0)].clock, ascii), mapGap - 1, ascii) && \result.commands[\result.selected].x > smaller(numberAt(\result.layout.stationX, moves[selectedMoveFrom(moves, 0)].from, 0), numberAt(\result.layout.stationX, moves[selectedMoveFrom(moves, 0)].to, 0)) && \result.commands[\result.selected].x + \result.commands[\result.selected].text.length <= larger(numberAt(\result.layout.stationX, moves[selectedMoveFrom(moves, 0)].from, 0), numberAt(\result.layout.stationX, moves[selectedMoveFrom(moves, 0)].to, 0)))
  //@ ensures (\result.selected >= 0 && !\result.overlap && width >= 1) ==> (\result.selected < \result.commands.length && cellAt(\result.cells, \result.commands[\result.selected].y, \result.commands[\result.selected].x + leadOf(\result.commands[\result.selected].text)) !== " " && cellAt(\result.tones, \result.commands[\result.selected].y, \result.commands[\result.selected].x + leadOf(\result.commands[\result.selected].text)) === "S")
  //@ ensures \result.selected >= 0 <==> (selectedFrom(stations, 0) >= 0 || selectedMoveFrom(moves, 0) >= 0)
  // No cell holds a control character
  //@ ensures forall(y: nat, forall(x: nat, y < \result.cells.length && x < \result.cells[y].length ==> !isControl(\result.cells[y][x])))
  //@ ensures \result.layout.perRow >= 1 && \result.layout.stationRow.length === stations.length && \result.layout.stationSlot.length === stations.length && \result.layout.stationX.length === stations.length
  //@ ensures stations.length > 0 ==> (\result.layout.stationRow[0] === 0 && \result.layout.stationSlot[0] === 0)
  //@ ensures forall(i: nat, i + 1 < \result.layout.stationRow.length && i + 1 < \result.layout.stationSlot.length ==> ((\result.layout.stationRow[i + 1] === \result.layout.stationRow[i] && \result.layout.stationSlot[i + 1] === \result.layout.stationSlot[i] + 1) || (\result.layout.stationRow[i + 1] === \result.layout.stationRow[i] + 1 && \result.layout.stationSlot[i + 1] === 0)))
  //@ ensures forall(i: nat, i < \result.layout.stationSlot.length ==> (\result.layout.stationSlot[i] >= 0 && \result.layout.stationSlot[i] < \result.layout.perRow))
  //@ ensures forall(i: nat, i + 1 < \result.layout.stationRow.length && i + 1 < \result.layout.stationSlot.length ==> (\result.layout.stationRow[i + 1] === \result.layout.stationRow[i] + 1 ==> \result.layout.stationSlot[i] === \result.layout.perRow - 1))
  //@ ensures forall(i: nat, i < \result.layout.stationX.length && i < \result.layout.stationRow.length && i < \result.layout.stationSlot.length ==> \result.layout.stationX[i] === (\result.layout.narrow ? 0 : (\result.layout.stationRow[i] % 2 === 1 ? 2 + 12 * (\result.layout.perRow - 1 - \result.layout.stationSlot[i]) : 2 + 12 * \result.layout.stationSlot[i])))
  //@ ensures \result.layout.narrow <==> width < 5
  //@ ensures \result.layout.narrow ==> \result.layout.perRow === 1
  //@ ensures \result.layout.fits.length === 7 && \result.layout.perRow === (\result.layout.narrow ? 1 : stationsPerRow(\result.layout.fits))
  //@ ensures (!\result.layout.narrow && \result.layout.perRow > 1) ==> \result.layout.turn + 1 <= width
  //@ ensures \result.commands.length >= 5 * stations.length
  //@ ensures forall(i: nat, forall(k: nat, i < stations.length && k < notesUnder(stations[i]) ==> (commandAt(\result.commands, \result.commands.length - 5 * stations.length + 4 * i + k).kind === "put" && !commandAt(\result.commands, \result.commands.length - 5 * stations.length + 4 * i + k).track && commandAt(\result.commands, \result.commands.length - 5 * stations.length + 4 * i + k).x === numberAt(\result.layout.stationX, i, 0) && commandAt(\result.commands, \result.commands.length - 5 * stations.length + 4 * i + k).y === stationLine(\result.layout, i) + 2 + k && stationLine(\result.layout, i) + 2 + k < \result.cells.length && commandAt(\result.commands, \result.commands.length - 5 * stations.length + 4 * i + k).text === noteShown(stations[i], k, labelRoom(width), ascii))))
  //@ ensures !\result.overlap ==> forall(i: nat, forall(k: nat, forall(j: nat, i < stations.length && k < notesUnder(stations[i]) && j < noteShown(stations[i], k, labelRoom(width), ascii).length && plainCell(noteShown(stations[i], k, labelRoom(width), ascii).slice(j, j + 1)) !== " " && numberAt(\result.layout.stationX, i, 0) + j < width ==> (cellAt(\result.cells, stationLine(\result.layout, i) + 2 + k, numberAt(\result.layout.stationX, i, 0) + j) === plainCell(noteShown(stations[i], k, labelRoom(width), ascii).slice(j, j + 1)) && cellAt(\result.tones, stationLine(\result.layout, i) + 2 + k, numberAt(\result.layout.stationX, i, 0) + j) === noteTone(stations[i], k)))))
  //@ ensures \result.rowLineStart.length === \result.layout.rowStart.length && \result.rowEnd.length === \result.layout.rowStart.length
  //@ ensures forall(r: nat, forall(c: nat, r < \result.layout.rowStart.length && c < (numberAt(\result.layout.rowSize, r, 0) >= 1 ? numberAt(\result.layout.rowSize, r, 0) - 1 : 0) ==> (commandAt(\result.commands, numberAt(\result.rowLineStart, r, 0) + c).kind === "put" && commandAt(\result.commands, numberAt(\result.rowLineStart, r, 0) + c).track && commandAt(\result.commands, numberAt(\result.rowLineStart, r, 0) + c).y === numberAt(\result.layout.rowLine, r, 0) && commandAt(\result.commands, numberAt(\result.rowLineStart, r, 0) + c).x === smaller(numberAt(\result.layout.stationX, numberAt(\result.layout.rowStart, r, 0) + c, 0), numberAt(\result.layout.stationX, numberAt(\result.layout.rowStart, r, 0) + c + 1, 0)) + 1 && commandAt(\result.commands, numberAt(\result.rowLineStart, r, 0) + c).text === segmentText(reachedAt(stations, numberAt(\result.layout.rowStart, r, 0) + c + 1), r % 2 === 1, ascii) && commandAt(\result.commands, numberAt(\result.rowLineStart, r, 0) + c).tones === repeated(reachedAt(stations, numberAt(\result.layout.rowStart, r, 0) + c + 1) ? "d" : "m", commandAt(\result.commands, numberAt(\result.rowLineStart, r, 0) + c).text.length))))
  //@ ensures forall(r: nat, r < \result.layout.rowStart.length && r >= 1 && !\result.layout.narrow ==> (commandAt(\result.commands, numberAt(\result.rowLineStart, r, 0) + (numberAt(\result.layout.rowSize, r, 0) >= 1 ? numberAt(\result.layout.rowSize, r, 0) - 1 : 0)).kind === "put" && commandAt(\result.commands, numberAt(\result.rowLineStart, r, 0) + (numberAt(\result.layout.rowSize, r, 0) >= 1 ? numberAt(\result.layout.rowSize, r, 0) - 1 : 0)).track && commandAt(\result.commands, numberAt(\result.rowLineStart, r, 0) + (numberAt(\result.layout.rowSize, r, 0) >= 1 ? numberAt(\result.layout.rowSize, r, 0) - 1 : 0)).y === numberAt(\result.layout.rowLine, r, 0) && commandAt(\result.commands, numberAt(\result.rowLineStart, r, 0) + (numberAt(\result.layout.rowSize, r, 0) >= 1 ? numberAt(\result.layout.rowSize, r, 0) - 1 : 0)).tones === repeated(reachedAt(stations, numberAt(\result.layout.rowStart, r, 0)) ? "d" : "m", commandAt(\result.commands, numberAt(\result.rowLineStart, r, 0) + (numberAt(\result.layout.rowSize, r, 0) >= 1 ? numberAt(\result.layout.rowSize, r, 0) - 1 : 0)).text.length)))
  //@ ensures forall(r: nat, r + 1 < \result.layout.rowStart.length && !\result.layout.narrow ==> (commandAt(\result.commands, numberAt(\result.rowEnd, r, 0)).kind === "put" && commandAt(\result.commands, numberAt(\result.rowEnd, r, 0)).track && commandAt(\result.commands, numberAt(\result.rowEnd, r, 0)).y === numberAt(\result.layout.rowLine, r, 0) && commandAt(\result.commands, numberAt(\result.rowEnd, r, 0)).tones === repeated(reachedAt(stations, numberAt(\result.layout.rowStart, r + 1, 0)) ? "d" : "m", commandAt(\result.commands, numberAt(\result.rowEnd, r, 0)).text.length)))
```

**Tests**

<details>
<summary>Scenario: no control character reaches a row: a stage name's and a loop's are drawn as spaces</summary>

```gherkin
@unit @passed
Scenario: no control character reaches a row: a stage name's and a loop's are drawn as spaces
  Given a stage name and a loop's tries holding control characters
  When  metroRows draws the map
  Then  each shows as a space
```

</details>

Still open: does this contract survive the fourth review of metro-map.ts, which is in review and may change its contracts? Until someone answers, the plan assumes it stays as written here

</details>

<details>
<summary>Reading the map's rows in snake order visits the stations in milestone order, each at its column on a row that runs its way</summary>

```mermaid
flowchart LR
  r0["row 0: intent, contracts, reviewers, left to right"] --> r1["row 1: plan, approval, code+proof, right to left"] --> r2["row 2: security, ship, left to right"]
```

**Caption:** With three stations a row, the line snakes down the map; reading each row the way it runs gives the milestones in order.

**Formal spec**

[`metro-map.ts:2408-2464`](https://github.com/githubnext/pdd-kit/blob/f2c6f4c3c6108fd137136c2a93e606ae44171930/packages/core/src/progress/metro-map.ts#L2408-L2464)

```typescript
export function metroMap(stations: MapStation[], moves: MapMove[], tags: MapTag[], width: number, ascii: boolean): MetroDrawing {
  // Note: the moves come in their stations' order, as progressGroups lists them.
  //@ requires forall(k: nat, k + 1 < moves.length ==> moves[k].from <= moves[k + 1].from)
  // Every move leaves a station of the map
  //@ requires forall(k: nat, k < moves.length ==> (moves[k].from >= 0 && moves[k].from < stations.length))
  // Every move that isn't a fold goes back to a station of the map, and every station is one of the eight milestones
  //@ requires forall(k: nat, k < moves.length ==> (moves[k].fold || (moves[k].to >= 0 && moves[k].to < stations.length)))
  //@ requires forall(i: nat, i < stations.length ==> (stations[i].milestone >= 0 && stations[i].milestone < 8))
  //@ ensures \result.cells.length === \result.tones.length && \result.cells.length === \result.owners.length
  //@ ensures forall(y: nat, y < \result.cells.length ==> (\result.cells[y].length <= (width > 0 ? width : 0) && \result.tones[y].length === \result.cells[y].length && \result.owners[y].length === \result.cells[y].length))
  //@ ensures stations.length === 0 ==> \result.cells.length === 0
  //@ ensures forall(i: nat, i < stations.length ==> (stationLine(\result.layout, i) >= 0 && stationLine(\result.layout, i) + 1 < \result.cells.length))
  //@ ensures width >= 1 ==> forall(i: nat, i < stations.length ==> (numberAt(\result.layout.stationX, i, 0) >= 0 && numberAt(\result.layout.stationX, i, 0) < width))
  //@ ensures !\result.overlap ==> forall(i: nat, i < stations.length && width >= 1 ==> (cellAt(\result.cells, stationLine(\result.layout, i), numberAt(\result.layout.stationX, i, 0)) === stationMark(stations[i].status, ascii) && cellAt(\result.tones, stationLine(\result.layout, i), numberAt(\result.layout.stationX, i, 0)) === statusTone(stations[i].status) && ownerAt(\result.owners, stationLine(\result.layout, i), numberAt(\result.layout.stationX, i, 0)) === \result.commands.length - stations.length + i))
  //@ ensures !\result.overlap ==> forall(c: nat, c < \result.commands.length && \result.commands[c].kind === "put" && !\result.commands[c].track && \result.commands[c].y >= 0 && \result.commands[c].y < \result.cells.length && \result.commands[c].x >= 0 ==> forall(k: nat, k < \result.commands[c].text.length && plainCell(\result.commands[c].text.slice(k, k + 1)) !== " " && \result.commands[c].x + k < width ==> (cellAt(\result.cells, \result.commands[c].y, \result.commands[c].x + k) === plainCell(\result.commands[c].text.slice(k, k + 1)) && cellAt(\result.tones, \result.commands[c].y, \result.commands[c].x + k) === paintCode(\result.commands[c], k) && ownerAt(\result.owners, \result.commands[c].y, \result.commands[c].x + k) === c)))
  //@ ensures forall(c: nat, c < \result.commands.length ==> (\result.commands[c].selected <==> c === \result.selected))
  //@ ensures forall(y: nat, forall(x: nat, y < \result.tones.length && x < \result.tones[y].length && \result.tones[y][x] === "S" ==> (\result.selected >= 0 && \result.selected < \result.commands.length && \result.commands[\result.selected].y === y && \result.commands[\result.selected].x <= x && x < \result.commands[\result.selected].x + \result.commands[\result.selected].text.length)))
  //@ ensures selectedFrom(stations, 0) >= 0 ==> (\result.selected >= 0 && \result.selected < \result.commands.length && \result.commands[\result.selected].kind === "put" && \result.commands[\result.selected].x === numberAt(\result.layout.stationX, selectedFrom(stations, 0), 0) && \result.commands[\result.selected].y === stationLine(\result.layout, selectedFrom(stations, 0)) + 1 && \result.commands[\result.selected].text === cut(milestoneShortName(stations[selectedFrom(stations, 0)].milestone), labelRoom(width), ascii))
  //@ ensures (selectedFrom(stations, 0) < 0 && \result.selected >= 0) ==> (selectedMoveFrom(moves, 0) >= 0 && \result.commands[\result.selected].kind === "put" && \result.commands[\result.selected].y === numberAt(\result.layout.moveLine, selectedMoveFrom(moves, 0), 0))
  //@ ensures (selectedFrom(stations, 0) < 0 && \result.selected >= 0 && moveIsStub(\result.layout, moves[selectedMoveFrom(moves, 0)], selectedMoveFrom(moves, 0))) ==> (\result.commands[\result.selected].text === cut(moveTextFor(moves[selectedMoveFrom(moves, 0)], moves[selectedMoveFrom(moves, 0)].to >= 0 && moves[selectedMoveFrom(moves, 0)].to < stations.length ? stations[moves[selectedMoveFrom(moves, 0)].to].milestone : noStation, ascii), stubRoom(width), ascii) && \result.commands[\result.selected].x === numberAt(\result.layout.moveStart, selectedMoveFrom(moves, 0), numberAt(\result.layout.stationX, moves[selectedMoveFrom(moves, 0)].from, 0)))
  //@ ensures (selectedFrom(stations, 0) < 0 && \result.selected >= 0 && !moveIsStub(\result.layout, moves[selectedMoveFrom(moves, 0)], selectedMoveFrom(moves, 0))) ==> (\result.commands[\result.selected].text === cut(trackLabel(moves[selectedMoveFrom(moves, 0)].clock, ascii), mapGap - 1, ascii) && \result.commands[\result.selected].x > smaller(numberAt(\result.layout.stationX, moves[selectedMoveFrom(moves, 0)].from, 0), numberAt(\result.layout.stationX, moves[selectedMoveFrom(moves, 0)].to, 0)) && \result.commands[\result.selected].x + \result.commands[\result.selected].text.length <= larger(numberAt(\result.layout.stationX, moves[selectedMoveFrom(moves, 0)].from, 0), numberAt(\result.layout.stationX, moves[selectedMoveFrom(moves, 0)].to, 0)))
  //@ ensures (\result.selected >= 0 && !\result.overlap && width >= 1) ==> (\result.selected < \result.commands.length && cellAt(\result.cells, \result.commands[\result.selected].y, \result.commands[\result.selected].x + leadOf(\result.commands[\result.selected].text)) !== " " && cellAt(\result.tones, \result.commands[\result.selected].y, \result.commands[\result.selected].x + leadOf(\result.commands[\result.selected].text)) === "S")
  //@ ensures \result.selected >= 0 <==> (selectedFrom(stations, 0) >= 0 || selectedMoveFrom(moves, 0) >= 0)
  //@ ensures forall(y: nat, forall(x: nat, y < \result.cells.length && x < \result.cells[y].length ==> !isControl(\result.cells[y][x])))
  // Reading the map's rows in snake order visits the stations in milestone order, each at its column on a row that runs its way
  //@ ensures \result.layout.perRow >= 1 && \result.layout.stationRow.length === stations.length && \result.layout.stationSlot.length === stations.length && \result.layout.stationX.length === stations.length
  //@ ensures stations.length > 0 ==> (\result.layout.stationRow[0] === 0 && \result.layout.stationSlot[0] === 0)
  //@ ensures forall(i: nat, i + 1 < \result.layout.stationRow.length && i + 1 < \result.layout.stationSlot.length ==> ((\result.layout.stationRow[i + 1] === \result.layout.stationRow[i] && \result.layout.stationSlot[i + 1] === \result.layout.stationSlot[i] + 1) || (\result.layout.stationRow[i + 1] === \result.layout.stationRow[i] + 1 && \result.layout.stationSlot[i + 1] === 0)))
  //@ ensures forall(i: nat, i < \result.layout.stationSlot.length ==> (\result.layout.stationSlot[i] >= 0 && \result.layout.stationSlot[i] < \result.layout.perRow))
  //@ ensures forall(i: nat, i + 1 < \result.layout.stationRow.length && i + 1 < \result.layout.stationSlot.length ==> (\result.layout.stationRow[i + 1] === \result.layout.stationRow[i] + 1 ==> \result.layout.stationSlot[i] === \result.layout.perRow - 1))
  //@ ensures forall(i: nat, i < \result.layout.stationX.length && i < \result.layout.stationRow.length && i < \result.layout.stationSlot.length ==> \result.layout.stationX[i] === (\result.layout.narrow ? 0 : (\result.layout.stationRow[i] % 2 === 1 ? 2 + 12 * (\result.layout.perRow - 1 - \result.layout.stationSlot[i]) : 2 + 12 * \result.layout.stationSlot[i])))
  //@ ensures \result.layout.narrow <==> width < 5
  //@ ensures \result.layout.narrow ==> \result.layout.perRow === 1
  //@ ensures \result.layout.fits.length === 7 && \result.layout.perRow === (\result.layout.narrow ? 1 : stationsPerRow(\result.layout.fits))
  //@ ensures (!\result.layout.narrow && \result.layout.perRow > 1) ==> \result.layout.turn + 1 <= width
  //@ ensures \result.commands.length >= 5 * stations.length
  //@ ensures forall(i: nat, forall(k: nat, i < stations.length && k < notesUnder(stations[i]) ==> (commandAt(\result.commands, \result.commands.length - 5 * stations.length + 4 * i + k).kind === "put" && !commandAt(\result.commands, \result.commands.length - 5 * stations.length + 4 * i + k).track && commandAt(\result.commands, \result.commands.length - 5 * stations.length + 4 * i + k).x === numberAt(\result.layout.stationX, i, 0) && commandAt(\result.commands, \result.commands.length - 5 * stations.length + 4 * i + k).y === stationLine(\result.layout, i) + 2 + k && stationLine(\result.layout, i) + 2 + k < \result.cells.length && commandAt(\result.commands, \result.commands.length - 5 * stations.length + 4 * i + k).text === noteShown(stations[i], k, labelRoom(width), ascii))))
  //@ ensures !\result.overlap ==> forall(i: nat, forall(k: nat, forall(j: nat, i < stations.length && k < notesUnder(stations[i]) && j < noteShown(stations[i], k, labelRoom(width), ascii).length && plainCell(noteShown(stations[i], k, labelRoom(width), ascii).slice(j, j + 1)) !== " " && numberAt(\result.layout.stationX, i, 0) + j < width ==> (cellAt(\result.cells, stationLine(\result.layout, i) + 2 + k, numberAt(\result.layout.stationX, i, 0) + j) === plainCell(noteShown(stations[i], k, labelRoom(width), ascii).slice(j, j + 1)) && cellAt(\result.tones, stationLine(\result.layout, i) + 2 + k, numberAt(\result.layout.stationX, i, 0) + j) === noteTone(stations[i], k)))))
  //@ ensures \result.rowLineStart.length === \result.layout.rowStart.length && \result.rowEnd.length === \result.layout.rowStart.length
  //@ ensures forall(r: nat, forall(c: nat, r < \result.layout.rowStart.length && c < (numberAt(\result.layout.rowSize, r, 0) >= 1 ? numberAt(\result.layout.rowSize, r, 0) - 1 : 0) ==> (commandAt(\result.commands, numberAt(\result.rowLineStart, r, 0) + c).kind === "put" && commandAt(\result.commands, numberAt(\result.rowLineStart, r, 0) + c).track && commandAt(\result.commands, numberAt(\result.rowLineStart, r, 0) + c).y === numberAt(\result.layout.rowLine, r, 0) && commandAt(\result.commands, numberAt(\result.rowLineStart, r, 0) + c).x === smaller(numberAt(\result.layout.stationX, numberAt(\result.layout.rowStart, r, 0) + c, 0), numberAt(\result.layout.stationX, numberAt(\result.layout.rowStart, r, 0) + c + 1, 0)) + 1 && commandAt(\result.commands, numberAt(\result.rowLineStart, r, 0) + c).text === segmentText(reachedAt(stations, numberAt(\result.layout.rowStart, r, 0) + c + 1), r % 2 === 1, ascii) && commandAt(\result.commands, numberAt(\result.rowLineStart, r, 0) + c).tones === repeated(reachedAt(stations, numberAt(\result.layout.rowStart, r, 0) + c + 1) ? "d" : "m", commandAt(\result.commands, numberAt(\result.rowLineStart, r, 0) + c).text.length))))
  //@ ensures forall(r: nat, r < \result.layout.rowStart.length && r >= 1 && !\result.layout.narrow ==> (commandAt(\result.commands, numberAt(\result.rowLineStart, r, 0) + (numberAt(\result.layout.rowSize, r, 0) >= 1 ? numberAt(\result.layout.rowSize, r, 0) - 1 : 0)).kind === "put" && commandAt(\result.commands, numberAt(\result.rowLineStart, r, 0) + (numberAt(\result.layout.rowSize, r, 0) >= 1 ? numberAt(\result.layout.rowSize, r, 0) - 1 : 0)).track && commandAt(\result.commands, numberAt(\result.rowLineStart, r, 0) + (numberAt(\result.layout.rowSize, r, 0) >= 1 ? numberAt(\result.layout.rowSize, r, 0) - 1 : 0)).y === numberAt(\result.layout.rowLine, r, 0) && commandAt(\result.commands, numberAt(\result.rowLineStart, r, 0) + (numberAt(\result.layout.rowSize, r, 0) >= 1 ? numberAt(\result.layout.rowSize, r, 0) - 1 : 0)).tones === repeated(reachedAt(stations, numberAt(\result.layout.rowStart, r, 0)) ? "d" : "m", commandAt(\result.commands, numberAt(\result.rowLineStart, r, 0) + (numberAt(\result.layout.rowSize, r, 0) >= 1 ? numberAt(\result.layout.rowSize, r, 0) - 1 : 0)).text.length)))
  //@ ensures forall(r: nat, r + 1 < \result.layout.rowStart.length && !\result.layout.narrow ==> (commandAt(\result.commands, numberAt(\result.rowEnd, r, 0)).kind === "put" && commandAt(\result.commands, numberAt(\result.rowEnd, r, 0)).track && commandAt(\result.commands, numberAt(\result.rowEnd, r, 0)).y === numberAt(\result.layout.rowLine, r, 0) && commandAt(\result.commands, numberAt(\result.rowEnd, r, 0)).tones === repeated(reachedAt(stations, numberAt(\result.layout.rowStart, r + 1, 0)) ? "d" : "m", commandAt(\result.commands, numberAt(\result.rowEnd, r, 0)).text.length)))
```

**Tests**

<details>
<summary>Scenario: reading the rows in snake order names the stations in milestone order, each once</summary>

```gherkin
@unit @passed
Scenario: reading the rows in snake order names the stations in milestone order, each once
  Given the fixture runs
  When  metroRows draws each at every width
  Then  the stations read in snake order are the milestones in order, each once
```

</details>

<details>
<summary>Scenario: at 44 columns each row holds three stations, and the third row turns at the left edge</summary>

```gherkin
@unit @passed
Scenario: at 44 columns each row holds three stations, and the third row turns at the left edge
  Given a full run
  When  metroRows draws it at 44 columns
  Then  each row holds three stations, and the rows alternate their direction
```

</details>

Still open: does this contract survive the fourth review of metro-map.ts, which is in review and may change its contracts? Until someone answers, the plan assumes it stays as written here

</details>

<details>
<summary>A map narrower than 5 columns puts one station on each row; a wider one takes the choice its layout's flags pick</summary>

```mermaid
flowchart TB
  a["✓ intent, column 0"] --- b["● contracts, column 0"]
```

**Caption:** Below 5 columns each station stands alone on its row at column 0.

**Formal spec**

[`metro-map.ts:2408-2464`](https://github.com/githubnext/pdd-kit/blob/f2c6f4c3c6108fd137136c2a93e606ae44171930/packages/core/src/progress/metro-map.ts#L2408-L2464)

```typescript
export function metroMap(stations: MapStation[], moves: MapMove[], tags: MapTag[], width: number, ascii: boolean): MetroDrawing {
  // Note: the moves come in their stations' order, as progressGroups lists them.
  //@ requires forall(k: nat, k + 1 < moves.length ==> moves[k].from <= moves[k + 1].from)
  // Every move leaves a station of the map
  //@ requires forall(k: nat, k < moves.length ==> (moves[k].from >= 0 && moves[k].from < stations.length))
  // Every move that isn't a fold goes back to a station of the map, and every station is one of the eight milestones
  //@ requires forall(k: nat, k < moves.length ==> (moves[k].fold || (moves[k].to >= 0 && moves[k].to < stations.length)))
  //@ requires forall(i: nat, i < stations.length ==> (stations[i].milestone >= 0 && stations[i].milestone < 8))
  //@ ensures \result.cells.length === \result.tones.length && \result.cells.length === \result.owners.length
  //@ ensures forall(y: nat, y < \result.cells.length ==> (\result.cells[y].length <= (width > 0 ? width : 0) && \result.tones[y].length === \result.cells[y].length && \result.owners[y].length === \result.cells[y].length))
  //@ ensures stations.length === 0 ==> \result.cells.length === 0
  //@ ensures forall(i: nat, i < stations.length ==> (stationLine(\result.layout, i) >= 0 && stationLine(\result.layout, i) + 1 < \result.cells.length))
  //@ ensures width >= 1 ==> forall(i: nat, i < stations.length ==> (numberAt(\result.layout.stationX, i, 0) >= 0 && numberAt(\result.layout.stationX, i, 0) < width))
  //@ ensures !\result.overlap ==> forall(i: nat, i < stations.length && width >= 1 ==> (cellAt(\result.cells, stationLine(\result.layout, i), numberAt(\result.layout.stationX, i, 0)) === stationMark(stations[i].status, ascii) && cellAt(\result.tones, stationLine(\result.layout, i), numberAt(\result.layout.stationX, i, 0)) === statusTone(stations[i].status) && ownerAt(\result.owners, stationLine(\result.layout, i), numberAt(\result.layout.stationX, i, 0)) === \result.commands.length - stations.length + i))
  //@ ensures !\result.overlap ==> forall(c: nat, c < \result.commands.length && \result.commands[c].kind === "put" && !\result.commands[c].track && \result.commands[c].y >= 0 && \result.commands[c].y < \result.cells.length && \result.commands[c].x >= 0 ==> forall(k: nat, k < \result.commands[c].text.length && plainCell(\result.commands[c].text.slice(k, k + 1)) !== " " && \result.commands[c].x + k < width ==> (cellAt(\result.cells, \result.commands[c].y, \result.commands[c].x + k) === plainCell(\result.commands[c].text.slice(k, k + 1)) && cellAt(\result.tones, \result.commands[c].y, \result.commands[c].x + k) === paintCode(\result.commands[c], k) && ownerAt(\result.owners, \result.commands[c].y, \result.commands[c].x + k) === c)))
  //@ ensures forall(c: nat, c < \result.commands.length ==> (\result.commands[c].selected <==> c === \result.selected))
  //@ ensures forall(y: nat, forall(x: nat, y < \result.tones.length && x < \result.tones[y].length && \result.tones[y][x] === "S" ==> (\result.selected >= 0 && \result.selected < \result.commands.length && \result.commands[\result.selected].y === y && \result.commands[\result.selected].x <= x && x < \result.commands[\result.selected].x + \result.commands[\result.selected].text.length)))
  //@ ensures selectedFrom(stations, 0) >= 0 ==> (\result.selected >= 0 && \result.selected < \result.commands.length && \result.commands[\result.selected].kind === "put" && \result.commands[\result.selected].x === numberAt(\result.layout.stationX, selectedFrom(stations, 0), 0) && \result.commands[\result.selected].y === stationLine(\result.layout, selectedFrom(stations, 0)) + 1 && \result.commands[\result.selected].text === cut(milestoneShortName(stations[selectedFrom(stations, 0)].milestone), labelRoom(width), ascii))
  //@ ensures (selectedFrom(stations, 0) < 0 && \result.selected >= 0) ==> (selectedMoveFrom(moves, 0) >= 0 && \result.commands[\result.selected].kind === "put" && \result.commands[\result.selected].y === numberAt(\result.layout.moveLine, selectedMoveFrom(moves, 0), 0))
  //@ ensures (selectedFrom(stations, 0) < 0 && \result.selected >= 0 && moveIsStub(\result.layout, moves[selectedMoveFrom(moves, 0)], selectedMoveFrom(moves, 0))) ==> (\result.commands[\result.selected].text === cut(moveTextFor(moves[selectedMoveFrom(moves, 0)], moves[selectedMoveFrom(moves, 0)].to >= 0 && moves[selectedMoveFrom(moves, 0)].to < stations.length ? stations[moves[selectedMoveFrom(moves, 0)].to].milestone : noStation, ascii), stubRoom(width), ascii) && \result.commands[\result.selected].x === numberAt(\result.layout.moveStart, selectedMoveFrom(moves, 0), numberAt(\result.layout.stationX, moves[selectedMoveFrom(moves, 0)].from, 0)))
  //@ ensures (selectedFrom(stations, 0) < 0 && \result.selected >= 0 && !moveIsStub(\result.layout, moves[selectedMoveFrom(moves, 0)], selectedMoveFrom(moves, 0))) ==> (\result.commands[\result.selected].text === cut(trackLabel(moves[selectedMoveFrom(moves, 0)].clock, ascii), mapGap - 1, ascii) && \result.commands[\result.selected].x > smaller(numberAt(\result.layout.stationX, moves[selectedMoveFrom(moves, 0)].from, 0), numberAt(\result.layout.stationX, moves[selectedMoveFrom(moves, 0)].to, 0)) && \result.commands[\result.selected].x + \result.commands[\result.selected].text.length <= larger(numberAt(\result.layout.stationX, moves[selectedMoveFrom(moves, 0)].from, 0), numberAt(\result.layout.stationX, moves[selectedMoveFrom(moves, 0)].to, 0)))
  //@ ensures (\result.selected >= 0 && !\result.overlap && width >= 1) ==> (\result.selected < \result.commands.length && cellAt(\result.cells, \result.commands[\result.selected].y, \result.commands[\result.selected].x + leadOf(\result.commands[\result.selected].text)) !== " " && cellAt(\result.tones, \result.commands[\result.selected].y, \result.commands[\result.selected].x + leadOf(\result.commands[\result.selected].text)) === "S")
  //@ ensures \result.selected >= 0 <==> (selectedFrom(stations, 0) >= 0 || selectedMoveFrom(moves, 0) >= 0)
  //@ ensures forall(y: nat, forall(x: nat, y < \result.cells.length && x < \result.cells[y].length ==> !isControl(\result.cells[y][x])))
  //@ ensures \result.layout.perRow >= 1 && \result.layout.stationRow.length === stations.length && \result.layout.stationSlot.length === stations.length && \result.layout.stationX.length === stations.length
  //@ ensures stations.length > 0 ==> (\result.layout.stationRow[0] === 0 && \result.layout.stationSlot[0] === 0)
  //@ ensures forall(i: nat, i + 1 < \result.layout.stationRow.length && i + 1 < \result.layout.stationSlot.length ==> ((\result.layout.stationRow[i + 1] === \result.layout.stationRow[i] && \result.layout.stationSlot[i + 1] === \result.layout.stationSlot[i] + 1) || (\result.layout.stationRow[i + 1] === \result.layout.stationRow[i] + 1 && \result.layout.stationSlot[i + 1] === 0)))
  //@ ensures forall(i: nat, i < \result.layout.stationSlot.length ==> (\result.layout.stationSlot[i] >= 0 && \result.layout.stationSlot[i] < \result.layout.perRow))
  //@ ensures forall(i: nat, i + 1 < \result.layout.stationRow.length && i + 1 < \result.layout.stationSlot.length ==> (\result.layout.stationRow[i + 1] === \result.layout.stationRow[i] + 1 ==> \result.layout.stationSlot[i] === \result.layout.perRow - 1))
  //@ ensures forall(i: nat, i < \result.layout.stationX.length && i < \result.layout.stationRow.length && i < \result.layout.stationSlot.length ==> \result.layout.stationX[i] === (\result.layout.narrow ? 0 : (\result.layout.stationRow[i] % 2 === 1 ? 2 + 12 * (\result.layout.perRow - 1 - \result.layout.stationSlot[i]) : 2 + 12 * \result.layout.stationSlot[i])))
  // A map narrower than 5 columns puts one station on each row; a wider one takes the choice its layout's flags pick
  //@ ensures \result.layout.narrow <==> width < 5
  //@ ensures \result.layout.narrow ==> \result.layout.perRow === 1
  //@ ensures \result.layout.fits.length === 7 && \result.layout.perRow === (\result.layout.narrow ? 1 : stationsPerRow(\result.layout.fits))
  //@ ensures (!\result.layout.narrow && \result.layout.perRow > 1) ==> \result.layout.turn + 1 <= width
  //@ ensures \result.commands.length >= 5 * stations.length
  //@ ensures forall(i: nat, forall(k: nat, i < stations.length && k < notesUnder(stations[i]) ==> (commandAt(\result.commands, \result.commands.length - 5 * stations.length + 4 * i + k).kind === "put" && !commandAt(\result.commands, \result.commands.length - 5 * stations.length + 4 * i + k).track && commandAt(\result.commands, \result.commands.length - 5 * stations.length + 4 * i + k).x === numberAt(\result.layout.stationX, i, 0) && commandAt(\result.commands, \result.commands.length - 5 * stations.length + 4 * i + k).y === stationLine(\result.layout, i) + 2 + k && stationLine(\result.layout, i) + 2 + k < \result.cells.length && commandAt(\result.commands, \result.commands.length - 5 * stations.length + 4 * i + k).text === noteShown(stations[i], k, labelRoom(width), ascii))))
  //@ ensures !\result.overlap ==> forall(i: nat, forall(k: nat, forall(j: nat, i < stations.length && k < notesUnder(stations[i]) && j < noteShown(stations[i], k, labelRoom(width), ascii).length && plainCell(noteShown(stations[i], k, labelRoom(width), ascii).slice(j, j + 1)) !== " " && numberAt(\result.layout.stationX, i, 0) + j < width ==> (cellAt(\result.cells, stationLine(\result.layout, i) + 2 + k, numberAt(\result.layout.stationX, i, 0) + j) === plainCell(noteShown(stations[i], k, labelRoom(width), ascii).slice(j, j + 1)) && cellAt(\result.tones, stationLine(\result.layout, i) + 2 + k, numberAt(\result.layout.stationX, i, 0) + j) === noteTone(stations[i], k)))))
  //@ ensures \result.rowLineStart.length === \result.layout.rowStart.length && \result.rowEnd.length === \result.layout.rowStart.length
  //@ ensures forall(r: nat, forall(c: nat, r < \result.layout.rowStart.length && c < (numberAt(\result.layout.rowSize, r, 0) >= 1 ? numberAt(\result.layout.rowSize, r, 0) - 1 : 0) ==> (commandAt(\result.commands, numberAt(\result.rowLineStart, r, 0) + c).kind === "put" && commandAt(\result.commands, numberAt(\result.rowLineStart, r, 0) + c).track && commandAt(\result.commands, numberAt(\result.rowLineStart, r, 0) + c).y === numberAt(\result.layout.rowLine, r, 0) && commandAt(\result.commands, numberAt(\result.rowLineStart, r, 0) + c).x === smaller(numberAt(\result.layout.stationX, numberAt(\result.layout.rowStart, r, 0) + c, 0), numberAt(\result.layout.stationX, numberAt(\result.layout.rowStart, r, 0) + c + 1, 0)) + 1 && commandAt(\result.commands, numberAt(\result.rowLineStart, r, 0) + c).text === segmentText(reachedAt(stations, numberAt(\result.layout.rowStart, r, 0) + c + 1), r % 2 === 1, ascii) && commandAt(\result.commands, numberAt(\result.rowLineStart, r, 0) + c).tones === repeated(reachedAt(stations, numberAt(\result.layout.rowStart, r, 0) + c + 1) ? "d" : "m", commandAt(\result.commands, numberAt(\result.rowLineStart, r, 0) + c).text.length))))
  //@ ensures forall(r: nat, r < \result.layout.rowStart.length && r >= 1 && !\result.layout.narrow ==> (commandAt(\result.commands, numberAt(\result.rowLineStart, r, 0) + (numberAt(\result.layout.rowSize, r, 0) >= 1 ? numberAt(\result.layout.rowSize, r, 0) - 1 : 0)).kind === "put" && commandAt(\result.commands, numberAt(\result.rowLineStart, r, 0) + (numberAt(\result.layout.rowSize, r, 0) >= 1 ? numberAt(\result.layout.rowSize, r, 0) - 1 : 0)).track && commandAt(\result.commands, numberAt(\result.rowLineStart, r, 0) + (numberAt(\result.layout.rowSize, r, 0) >= 1 ? numberAt(\result.layout.rowSize, r, 0) - 1 : 0)).y === numberAt(\result.layout.rowLine, r, 0) && commandAt(\result.commands, numberAt(\result.rowLineStart, r, 0) + (numberAt(\result.layout.rowSize, r, 0) >= 1 ? numberAt(\result.layout.rowSize, r, 0) - 1 : 0)).tones === repeated(reachedAt(stations, numberAt(\result.layout.rowStart, r, 0)) ? "d" : "m", commandAt(\result.commands, numberAt(\result.rowLineStart, r, 0) + (numberAt(\result.layout.rowSize, r, 0) >= 1 ? numberAt(\result.layout.rowSize, r, 0) - 1 : 0)).text.length)))
  //@ ensures forall(r: nat, r + 1 < \result.layout.rowStart.length && !\result.layout.narrow ==> (commandAt(\result.commands, numberAt(\result.rowEnd, r, 0)).kind === "put" && commandAt(\result.commands, numberAt(\result.rowEnd, r, 0)).track && commandAt(\result.commands, numberAt(\result.rowEnd, r, 0)).y === numberAt(\result.layout.rowLine, r, 0) && commandAt(\result.commands, numberAt(\result.rowEnd, r, 0)).tones === repeated(reachedAt(stations, numberAt(\result.layout.rowStart, r + 1, 0)) ? "d" : "m", commandAt(\result.commands, numberAt(\result.rowEnd, r, 0)).text.length)))
```

**Tests**

<details>
<summary>Scenario: below 5 columns each station has its own row, even with no label</summary>

```gherkin
@unit @passed
Scenario: below 5 columns each station has its own row, even with no label
  Given a run at 4 columns
  When  metroRows draws it
  Then  each station has its own row
```

</details>

Still open: does this contract survive the fourth review of metro-map.ts, which is in review and may change its contracts? Until someone answers, the plan assumes it stays as written here

</details>

<details>
<summary>The selected move's text is its words: a fold's or stub's text, naming where it went back to and when, cut to a stub's room, at its start; or a side track's label, whole, between its stations</summary>

```mermaid
flowchart LR
  m{"selected move"} -- "crosses rows, or a fold" --> s["stub: ↩ to contracts · 16:40, at its start"]
  m -- "along its row" --> t["side track: ┏━ ↩ 14:02 ━┓, between its stations"]
```

**Caption:** The selected move is drawn with its own words, never a blank or other text: a stub or fold names where it went and when, and a side track shows its time.

**Formal spec**

[`metro-map.ts:2408-2464`](https://github.com/githubnext/pdd-kit/blob/f2c6f4c3c6108fd137136c2a93e606ae44171930/packages/core/src/progress/metro-map.ts#L2408-L2464)

```typescript
export function metroMap(stations: MapStation[], moves: MapMove[], tags: MapTag[], width: number, ascii: boolean): MetroDrawing {
  // Note: the moves come in their stations' order, as progressGroups lists them.
  //@ requires forall(k: nat, k + 1 < moves.length ==> moves[k].from <= moves[k + 1].from)
  // Every move leaves a station of the map
  //@ requires forall(k: nat, k < moves.length ==> (moves[k].from >= 0 && moves[k].from < stations.length))
  // Every move that isn't a fold goes back to a station of the map, and every station is one of the eight milestones
  //@ requires forall(k: nat, k < moves.length ==> (moves[k].fold || (moves[k].to >= 0 && moves[k].to < stations.length)))
  //@ requires forall(i: nat, i < stations.length ==> (stations[i].milestone >= 0 && stations[i].milestone < 8))
  //@ ensures \result.cells.length === \result.tones.length && \result.cells.length === \result.owners.length
  //@ ensures forall(y: nat, y < \result.cells.length ==> (\result.cells[y].length <= (width > 0 ? width : 0) && \result.tones[y].length === \result.cells[y].length && \result.owners[y].length === \result.cells[y].length))
  //@ ensures stations.length === 0 ==> \result.cells.length === 0
  //@ ensures forall(i: nat, i < stations.length ==> (stationLine(\result.layout, i) >= 0 && stationLine(\result.layout, i) + 1 < \result.cells.length))
  //@ ensures width >= 1 ==> forall(i: nat, i < stations.length ==> (numberAt(\result.layout.stationX, i, 0) >= 0 && numberAt(\result.layout.stationX, i, 0) < width))
  //@ ensures !\result.overlap ==> forall(i: nat, i < stations.length && width >= 1 ==> (cellAt(\result.cells, stationLine(\result.layout, i), numberAt(\result.layout.stationX, i, 0)) === stationMark(stations[i].status, ascii) && cellAt(\result.tones, stationLine(\result.layout, i), numberAt(\result.layout.stationX, i, 0)) === statusTone(stations[i].status) && ownerAt(\result.owners, stationLine(\result.layout, i), numberAt(\result.layout.stationX, i, 0)) === \result.commands.length - stations.length + i))
  //@ ensures !\result.overlap ==> forall(c: nat, c < \result.commands.length && \result.commands[c].kind === "put" && !\result.commands[c].track && \result.commands[c].y >= 0 && \result.commands[c].y < \result.cells.length && \result.commands[c].x >= 0 ==> forall(k: nat, k < \result.commands[c].text.length && plainCell(\result.commands[c].text.slice(k, k + 1)) !== " " && \result.commands[c].x + k < width ==> (cellAt(\result.cells, \result.commands[c].y, \result.commands[c].x + k) === plainCell(\result.commands[c].text.slice(k, k + 1)) && cellAt(\result.tones, \result.commands[c].y, \result.commands[c].x + k) === paintCode(\result.commands[c], k) && ownerAt(\result.owners, \result.commands[c].y, \result.commands[c].x + k) === c)))
  //@ ensures forall(c: nat, c < \result.commands.length ==> (\result.commands[c].selected <==> c === \result.selected))
  //@ ensures forall(y: nat, forall(x: nat, y < \result.tones.length && x < \result.tones[y].length && \result.tones[y][x] === "S" ==> (\result.selected >= 0 && \result.selected < \result.commands.length && \result.commands[\result.selected].y === y && \result.commands[\result.selected].x <= x && x < \result.commands[\result.selected].x + \result.commands[\result.selected].text.length)))
  //@ ensures selectedFrom(stations, 0) >= 0 ==> (\result.selected >= 0 && \result.selected < \result.commands.length && \result.commands[\result.selected].kind === "put" && \result.commands[\result.selected].x === numberAt(\result.layout.stationX, selectedFrom(stations, 0), 0) && \result.commands[\result.selected].y === stationLine(\result.layout, selectedFrom(stations, 0)) + 1 && \result.commands[\result.selected].text === cut(milestoneShortName(stations[selectedFrom(stations, 0)].milestone), labelRoom(width), ascii))
  //@ ensures (selectedFrom(stations, 0) < 0 && \result.selected >= 0) ==> (selectedMoveFrom(moves, 0) >= 0 && \result.commands[\result.selected].kind === "put" && \result.commands[\result.selected].y === numberAt(\result.layout.moveLine, selectedMoveFrom(moves, 0), 0))
  // The selected move's text is its words: a fold's or stub's text, naming where it went back to and when, cut to a stub's room, at its start; or a side track's label, whole, between its stations
  //@ ensures (selectedFrom(stations, 0) < 0 && \result.selected >= 0 && moveIsStub(\result.layout, moves[selectedMoveFrom(moves, 0)], selectedMoveFrom(moves, 0))) ==> (\result.commands[\result.selected].text === cut(moveTextFor(moves[selectedMoveFrom(moves, 0)], moves[selectedMoveFrom(moves, 0)].to >= 0 && moves[selectedMoveFrom(moves, 0)].to < stations.length ? stations[moves[selectedMoveFrom(moves, 0)].to].milestone : noStation, ascii), stubRoom(width), ascii) && \result.commands[\result.selected].x === numberAt(\result.layout.moveStart, selectedMoveFrom(moves, 0), numberAt(\result.layout.stationX, moves[selectedMoveFrom(moves, 0)].from, 0)))
  //@ ensures (selectedFrom(stations, 0) < 0 && \result.selected >= 0 && !moveIsStub(\result.layout, moves[selectedMoveFrom(moves, 0)], selectedMoveFrom(moves, 0))) ==> (\result.commands[\result.selected].text === cut(trackLabel(moves[selectedMoveFrom(moves, 0)].clock, ascii), mapGap - 1, ascii) && \result.commands[\result.selected].x > smaller(numberAt(\result.layout.stationX, moves[selectedMoveFrom(moves, 0)].from, 0), numberAt(\result.layout.stationX, moves[selectedMoveFrom(moves, 0)].to, 0)) && \result.commands[\result.selected].x + \result.commands[\result.selected].text.length <= larger(numberAt(\result.layout.stationX, moves[selectedMoveFrom(moves, 0)].from, 0), numberAt(\result.layout.stationX, moves[selectedMoveFrom(moves, 0)].to, 0)))
  //@ ensures (\result.selected >= 0 && !\result.overlap && width >= 1) ==> (\result.selected < \result.commands.length && cellAt(\result.cells, \result.commands[\result.selected].y, \result.commands[\result.selected].x + leadOf(\result.commands[\result.selected].text)) !== " " && cellAt(\result.tones, \result.commands[\result.selected].y, \result.commands[\result.selected].x + leadOf(\result.commands[\result.selected].text)) === "S")
  //@ ensures \result.selected >= 0 <==> (selectedFrom(stations, 0) >= 0 || selectedMoveFrom(moves, 0) >= 0)
  //@ ensures forall(y: nat, forall(x: nat, y < \result.cells.length && x < \result.cells[y].length ==> !isControl(\result.cells[y][x])))
  //@ ensures \result.layout.perRow >= 1 && \result.layout.stationRow.length === stations.length && \result.layout.stationSlot.length === stations.length && \result.layout.stationX.length === stations.length
  //@ ensures stations.length > 0 ==> (\result.layout.stationRow[0] === 0 && \result.layout.stationSlot[0] === 0)
  //@ ensures forall(i: nat, i + 1 < \result.layout.stationRow.length && i + 1 < \result.layout.stationSlot.length ==> ((\result.layout.stationRow[i + 1] === \result.layout.stationRow[i] && \result.layout.stationSlot[i + 1] === \result.layout.stationSlot[i] + 1) || (\result.layout.stationRow[i + 1] === \result.layout.stationRow[i] + 1 && \result.layout.stationSlot[i + 1] === 0)))
  //@ ensures forall(i: nat, i < \result.layout.stationSlot.length ==> (\result.layout.stationSlot[i] >= 0 && \result.layout.stationSlot[i] < \result.layout.perRow))
  //@ ensures forall(i: nat, i + 1 < \result.layout.stationRow.length && i + 1 < \result.layout.stationSlot.length ==> (\result.layout.stationRow[i + 1] === \result.layout.stationRow[i] + 1 ==> \result.layout.stationSlot[i] === \result.layout.perRow - 1))
  //@ ensures forall(i: nat, i < \result.layout.stationX.length && i < \result.layout.stationRow.length && i < \result.layout.stationSlot.length ==> \result.layout.stationX[i] === (\result.layout.narrow ? 0 : (\result.layout.stationRow[i] % 2 === 1 ? 2 + 12 * (\result.layout.perRow - 1 - \result.layout.stationSlot[i]) : 2 + 12 * \result.layout.stationSlot[i])))
  //@ ensures \result.layout.narrow <==> width < 5
  //@ ensures \result.layout.narrow ==> \result.layout.perRow === 1
  //@ ensures \result.layout.fits.length === 7 && \result.layout.perRow === (\result.layout.narrow ? 1 : stationsPerRow(\result.layout.fits))
  //@ ensures (!\result.layout.narrow && \result.layout.perRow > 1) ==> \result.layout.turn + 1 <= width
  //@ ensures \result.commands.length >= 5 * stations.length
  //@ ensures forall(i: nat, forall(k: nat, i < stations.length && k < notesUnder(stations[i]) ==> (commandAt(\result.commands, \result.commands.length - 5 * stations.length + 4 * i + k).kind === "put" && !commandAt(\result.commands, \result.commands.length - 5 * stations.length + 4 * i + k).track && commandAt(\result.commands, \result.commands.length - 5 * stations.length + 4 * i + k).x === numberAt(\result.layout.stationX, i, 0) && commandAt(\result.commands, \result.commands.length - 5 * stations.length + 4 * i + k).y === stationLine(\result.layout, i) + 2 + k && stationLine(\result.layout, i) + 2 + k < \result.cells.length && commandAt(\result.commands, \result.commands.length - 5 * stations.length + 4 * i + k).text === noteShown(stations[i], k, labelRoom(width), ascii))))
  //@ ensures !\result.overlap ==> forall(i: nat, forall(k: nat, forall(j: nat, i < stations.length && k < notesUnder(stations[i]) && j < noteShown(stations[i], k, labelRoom(width), ascii).length && plainCell(noteShown(stations[i], k, labelRoom(width), ascii).slice(j, j + 1)) !== " " && numberAt(\result.layout.stationX, i, 0) + j < width ==> (cellAt(\result.cells, stationLine(\result.layout, i) + 2 + k, numberAt(\result.layout.stationX, i, 0) + j) === plainCell(noteShown(stations[i], k, labelRoom(width), ascii).slice(j, j + 1)) && cellAt(\result.tones, stationLine(\result.layout, i) + 2 + k, numberAt(\result.layout.stationX, i, 0) + j) === noteTone(stations[i], k)))))
  //@ ensures \result.rowLineStart.length === \result.layout.rowStart.length && \result.rowEnd.length === \result.layout.rowStart.length
  //@ ensures forall(r: nat, forall(c: nat, r < \result.layout.rowStart.length && c < (numberAt(\result.layout.rowSize, r, 0) >= 1 ? numberAt(\result.layout.rowSize, r, 0) - 1 : 0) ==> (commandAt(\result.commands, numberAt(\result.rowLineStart, r, 0) + c).kind === "put" && commandAt(\result.commands, numberAt(\result.rowLineStart, r, 0) + c).track && commandAt(\result.commands, numberAt(\result.rowLineStart, r, 0) + c).y === numberAt(\result.layout.rowLine, r, 0) && commandAt(\result.commands, numberAt(\result.rowLineStart, r, 0) + c).x === smaller(numberAt(\result.layout.stationX, numberAt(\result.layout.rowStart, r, 0) + c, 0), numberAt(\result.layout.stationX, numberAt(\result.layout.rowStart, r, 0) + c + 1, 0)) + 1 && commandAt(\result.commands, numberAt(\result.rowLineStart, r, 0) + c).text === segmentText(reachedAt(stations, numberAt(\result.layout.rowStart, r, 0) + c + 1), r % 2 === 1, ascii) && commandAt(\result.commands, numberAt(\result.rowLineStart, r, 0) + c).tones === repeated(reachedAt(stations, numberAt(\result.layout.rowStart, r, 0) + c + 1) ? "d" : "m", commandAt(\result.commands, numberAt(\result.rowLineStart, r, 0) + c).text.length))))
  //@ ensures forall(r: nat, r < \result.layout.rowStart.length && r >= 1 && !\result.layout.narrow ==> (commandAt(\result.commands, numberAt(\result.rowLineStart, r, 0) + (numberAt(\result.layout.rowSize, r, 0) >= 1 ? numberAt(\result.layout.rowSize, r, 0) - 1 : 0)).kind === "put" && commandAt(\result.commands, numberAt(\result.rowLineStart, r, 0) + (numberAt(\result.layout.rowSize, r, 0) >= 1 ? numberAt(\result.layout.rowSize, r, 0) - 1 : 0)).track && commandAt(\result.commands, numberAt(\result.rowLineStart, r, 0) + (numberAt(\result.layout.rowSize, r, 0) >= 1 ? numberAt(\result.layout.rowSize, r, 0) - 1 : 0)).y === numberAt(\result.layout.rowLine, r, 0) && commandAt(\result.commands, numberAt(\result.rowLineStart, r, 0) + (numberAt(\result.layout.rowSize, r, 0) >= 1 ? numberAt(\result.layout.rowSize, r, 0) - 1 : 0)).tones === repeated(reachedAt(stations, numberAt(\result.layout.rowStart, r, 0)) ? "d" : "m", commandAt(\result.commands, numberAt(\result.rowLineStart, r, 0) + (numberAt(\result.layout.rowSize, r, 0) >= 1 ? numberAt(\result.layout.rowSize, r, 0) - 1 : 0)).text.length)))
  //@ ensures forall(r: nat, r + 1 < \result.layout.rowStart.length && !\result.layout.narrow ==> (commandAt(\result.commands, numberAt(\result.rowEnd, r, 0)).kind === "put" && commandAt(\result.commands, numberAt(\result.rowEnd, r, 0)).track && commandAt(\result.commands, numberAt(\result.rowEnd, r, 0)).y === numberAt(\result.layout.rowLine, r, 0) && commandAt(\result.commands, numberAt(\result.rowEnd, r, 0)).tones === repeated(reachedAt(stations, numberAt(\result.layout.rowStart, r + 1, 0)) ? "d" : "m", commandAt(\result.commands, numberAt(\result.rowEnd, r, 0)).text.length)))
```

**Tests**

<details>
<summary>Scenario: a selected jump whose time doesn't parse still draws its side track's label, in the selected tone</summary>

```gherkin
@unit @passed
Scenario: a selected jump whose time doesn't parse still draws its side track's label, in the selected tone
  Given a selected jump back whose time doesn't parse
  When  metroRows draws it at 100 columns in both styles
  Then  the side track's label is drawn in the selected tone
```

</details>

Still open: does this contract survive the fourth review of metro-map.ts, which is in review and may change its contracts? Until someone answers, the plan assumes it stays as written here

</details>

<details>
<summary>Whatever is selected shows: unless parts overlap, the first character of its text that isn't a space stands inside the map, in the selected tone</summary>

```mermaid
flowchart LR
  s["selected item"] --> c["its first character that isn't a space"] --> v["a cell inside the map, in the selected tone"]
```

**Caption:** A selection is never invisible: at a width of 1 or more, at least one of its cells shows in the selected tone.

**Formal spec**

[`metro-map.ts:2408-2464`](https://github.com/githubnext/pdd-kit/blob/f2c6f4c3c6108fd137136c2a93e606ae44171930/packages/core/src/progress/metro-map.ts#L2408-L2464)

```typescript
export function metroMap(stations: MapStation[], moves: MapMove[], tags: MapTag[], width: number, ascii: boolean): MetroDrawing {
  // Note: the moves come in their stations' order, as progressGroups lists them.
  //@ requires forall(k: nat, k + 1 < moves.length ==> moves[k].from <= moves[k + 1].from)
  // Every move leaves a station of the map
  //@ requires forall(k: nat, k < moves.length ==> (moves[k].from >= 0 && moves[k].from < stations.length))
  // Every move that isn't a fold goes back to a station of the map, and every station is one of the eight milestones
  //@ requires forall(k: nat, k < moves.length ==> (moves[k].fold || (moves[k].to >= 0 && moves[k].to < stations.length)))
  //@ requires forall(i: nat, i < stations.length ==> (stations[i].milestone >= 0 && stations[i].milestone < 8))
  //@ ensures \result.cells.length === \result.tones.length && \result.cells.length === \result.owners.length
  //@ ensures forall(y: nat, y < \result.cells.length ==> (\result.cells[y].length <= (width > 0 ? width : 0) && \result.tones[y].length === \result.cells[y].length && \result.owners[y].length === \result.cells[y].length))
  //@ ensures stations.length === 0 ==> \result.cells.length === 0
  //@ ensures forall(i: nat, i < stations.length ==> (stationLine(\result.layout, i) >= 0 && stationLine(\result.layout, i) + 1 < \result.cells.length))
  //@ ensures width >= 1 ==> forall(i: nat, i < stations.length ==> (numberAt(\result.layout.stationX, i, 0) >= 0 && numberAt(\result.layout.stationX, i, 0) < width))
  //@ ensures !\result.overlap ==> forall(i: nat, i < stations.length && width >= 1 ==> (cellAt(\result.cells, stationLine(\result.layout, i), numberAt(\result.layout.stationX, i, 0)) === stationMark(stations[i].status, ascii) && cellAt(\result.tones, stationLine(\result.layout, i), numberAt(\result.layout.stationX, i, 0)) === statusTone(stations[i].status) && ownerAt(\result.owners, stationLine(\result.layout, i), numberAt(\result.layout.stationX, i, 0)) === \result.commands.length - stations.length + i))
  //@ ensures !\result.overlap ==> forall(c: nat, c < \result.commands.length && \result.commands[c].kind === "put" && !\result.commands[c].track && \result.commands[c].y >= 0 && \result.commands[c].y < \result.cells.length && \result.commands[c].x >= 0 ==> forall(k: nat, k < \result.commands[c].text.length && plainCell(\result.commands[c].text.slice(k, k + 1)) !== " " && \result.commands[c].x + k < width ==> (cellAt(\result.cells, \result.commands[c].y, \result.commands[c].x + k) === plainCell(\result.commands[c].text.slice(k, k + 1)) && cellAt(\result.tones, \result.commands[c].y, \result.commands[c].x + k) === paintCode(\result.commands[c], k) && ownerAt(\result.owners, \result.commands[c].y, \result.commands[c].x + k) === c)))
  //@ ensures forall(c: nat, c < \result.commands.length ==> (\result.commands[c].selected <==> c === \result.selected))
  //@ ensures forall(y: nat, forall(x: nat, y < \result.tones.length && x < \result.tones[y].length && \result.tones[y][x] === "S" ==> (\result.selected >= 0 && \result.selected < \result.commands.length && \result.commands[\result.selected].y === y && \result.commands[\result.selected].x <= x && x < \result.commands[\result.selected].x + \result.commands[\result.selected].text.length)))
  //@ ensures selectedFrom(stations, 0) >= 0 ==> (\result.selected >= 0 && \result.selected < \result.commands.length && \result.commands[\result.selected].kind === "put" && \result.commands[\result.selected].x === numberAt(\result.layout.stationX, selectedFrom(stations, 0), 0) && \result.commands[\result.selected].y === stationLine(\result.layout, selectedFrom(stations, 0)) + 1 && \result.commands[\result.selected].text === cut(milestoneShortName(stations[selectedFrom(stations, 0)].milestone), labelRoom(width), ascii))
  //@ ensures (selectedFrom(stations, 0) < 0 && \result.selected >= 0) ==> (selectedMoveFrom(moves, 0) >= 0 && \result.commands[\result.selected].kind === "put" && \result.commands[\result.selected].y === numberAt(\result.layout.moveLine, selectedMoveFrom(moves, 0), 0))
  //@ ensures (selectedFrom(stations, 0) < 0 && \result.selected >= 0 && moveIsStub(\result.layout, moves[selectedMoveFrom(moves, 0)], selectedMoveFrom(moves, 0))) ==> (\result.commands[\result.selected].text === cut(moveTextFor(moves[selectedMoveFrom(moves, 0)], moves[selectedMoveFrom(moves, 0)].to >= 0 && moves[selectedMoveFrom(moves, 0)].to < stations.length ? stations[moves[selectedMoveFrom(moves, 0)].to].milestone : noStation, ascii), stubRoom(width), ascii) && \result.commands[\result.selected].x === numberAt(\result.layout.moveStart, selectedMoveFrom(moves, 0), numberAt(\result.layout.stationX, moves[selectedMoveFrom(moves, 0)].from, 0)))
  //@ ensures (selectedFrom(stations, 0) < 0 && \result.selected >= 0 && !moveIsStub(\result.layout, moves[selectedMoveFrom(moves, 0)], selectedMoveFrom(moves, 0))) ==> (\result.commands[\result.selected].text === cut(trackLabel(moves[selectedMoveFrom(moves, 0)].clock, ascii), mapGap - 1, ascii) && \result.commands[\result.selected].x > smaller(numberAt(\result.layout.stationX, moves[selectedMoveFrom(moves, 0)].from, 0), numberAt(\result.layout.stationX, moves[selectedMoveFrom(moves, 0)].to, 0)) && \result.commands[\result.selected].x + \result.commands[\result.selected].text.length <= larger(numberAt(\result.layout.stationX, moves[selectedMoveFrom(moves, 0)].from, 0), numberAt(\result.layout.stationX, moves[selectedMoveFrom(moves, 0)].to, 0)))
  // Whatever is selected shows: unless parts overlap, the first character of its text that isn't a space stands inside the map, in the selected tone
  //@ ensures (\result.selected >= 0 && !\result.overlap && width >= 1) ==> (\result.selected < \result.commands.length && cellAt(\result.cells, \result.commands[\result.selected].y, \result.commands[\result.selected].x + leadOf(\result.commands[\result.selected].text)) !== " " && cellAt(\result.tones, \result.commands[\result.selected].y, \result.commands[\result.selected].x + leadOf(\result.commands[\result.selected].text)) === "S")
  //@ ensures \result.selected >= 0 <==> (selectedFrom(stations, 0) >= 0 || selectedMoveFrom(moves, 0) >= 0)
  //@ ensures forall(y: nat, forall(x: nat, y < \result.cells.length && x < \result.cells[y].length ==> !isControl(\result.cells[y][x])))
  //@ ensures \result.layout.perRow >= 1 && \result.layout.stationRow.length === stations.length && \result.layout.stationSlot.length === stations.length && \result.layout.stationX.length === stations.length
  //@ ensures stations.length > 0 ==> (\result.layout.stationRow[0] === 0 && \result.layout.stationSlot[0] === 0)
  //@ ensures forall(i: nat, i + 1 < \result.layout.stationRow.length && i + 1 < \result.layout.stationSlot.length ==> ((\result.layout.stationRow[i + 1] === \result.layout.stationRow[i] && \result.layout.stationSlot[i + 1] === \result.layout.stationSlot[i] + 1) || (\result.layout.stationRow[i + 1] === \result.layout.stationRow[i] + 1 && \result.layout.stationSlot[i + 1] === 0)))
  //@ ensures forall(i: nat, i < \result.layout.stationSlot.length ==> (\result.layout.stationSlot[i] >= 0 && \result.layout.stationSlot[i] < \result.layout.perRow))
  //@ ensures forall(i: nat, i + 1 < \result.layout.stationRow.length && i + 1 < \result.layout.stationSlot.length ==> (\result.layout.stationRow[i + 1] === \result.layout.stationRow[i] + 1 ==> \result.layout.stationSlot[i] === \result.layout.perRow - 1))
  //@ ensures forall(i: nat, i < \result.layout.stationX.length && i < \result.layout.stationRow.length && i < \result.layout.stationSlot.length ==> \result.layout.stationX[i] === (\result.layout.narrow ? 0 : (\result.layout.stationRow[i] % 2 === 1 ? 2 + 12 * (\result.layout.perRow - 1 - \result.layout.stationSlot[i]) : 2 + 12 * \result.layout.stationSlot[i])))
  //@ ensures \result.layout.narrow <==> width < 5
  //@ ensures \result.layout.narrow ==> \result.layout.perRow === 1
  //@ ensures \result.layout.fits.length === 7 && \result.layout.perRow === (\result.layout.narrow ? 1 : stationsPerRow(\result.layout.fits))
  //@ ensures (!\result.layout.narrow && \result.layout.perRow > 1) ==> \result.layout.turn + 1 <= width
  //@ ensures \result.commands.length >= 5 * stations.length
  //@ ensures forall(i: nat, forall(k: nat, i < stations.length && k < notesUnder(stations[i]) ==> (commandAt(\result.commands, \result.commands.length - 5 * stations.length + 4 * i + k).kind === "put" && !commandAt(\result.commands, \result.commands.length - 5 * stations.length + 4 * i + k).track && commandAt(\result.commands, \result.commands.length - 5 * stations.length + 4 * i + k).x === numberAt(\result.layout.stationX, i, 0) && commandAt(\result.commands, \result.commands.length - 5 * stations.length + 4 * i + k).y === stationLine(\result.layout, i) + 2 + k && stationLine(\result.layout, i) + 2 + k < \result.cells.length && commandAt(\result.commands, \result.commands.length - 5 * stations.length + 4 * i + k).text === noteShown(stations[i], k, labelRoom(width), ascii))))
  //@ ensures !\result.overlap ==> forall(i: nat, forall(k: nat, forall(j: nat, i < stations.length && k < notesUnder(stations[i]) && j < noteShown(stations[i], k, labelRoom(width), ascii).length && plainCell(noteShown(stations[i], k, labelRoom(width), ascii).slice(j, j + 1)) !== " " && numberAt(\result.layout.stationX, i, 0) + j < width ==> (cellAt(\result.cells, stationLine(\result.layout, i) + 2 + k, numberAt(\result.layout.stationX, i, 0) + j) === plainCell(noteShown(stations[i], k, labelRoom(width), ascii).slice(j, j + 1)) && cellAt(\result.tones, stationLine(\result.layout, i) + 2 + k, numberAt(\result.layout.stationX, i, 0) + j) === noteTone(stations[i], k)))))
  //@ ensures \result.rowLineStart.length === \result.layout.rowStart.length && \result.rowEnd.length === \result.layout.rowStart.length
  //@ ensures forall(r: nat, forall(c: nat, r < \result.layout.rowStart.length && c < (numberAt(\result.layout.rowSize, r, 0) >= 1 ? numberAt(\result.layout.rowSize, r, 0) - 1 : 0) ==> (commandAt(\result.commands, numberAt(\result.rowLineStart, r, 0) + c).kind === "put" && commandAt(\result.commands, numberAt(\result.rowLineStart, r, 0) + c).track && commandAt(\result.commands, numberAt(\result.rowLineStart, r, 0) + c).y === numberAt(\result.layout.rowLine, r, 0) && commandAt(\result.commands, numberAt(\result.rowLineStart, r, 0) + c).x === smaller(numberAt(\result.layout.stationX, numberAt(\result.layout.rowStart, r, 0) + c, 0), numberAt(\result.layout.stationX, numberAt(\result.layout.rowStart, r, 0) + c + 1, 0)) + 1 && commandAt(\result.commands, numberAt(\result.rowLineStart, r, 0) + c).text === segmentText(reachedAt(stations, numberAt(\result.layout.rowStart, r, 0) + c + 1), r % 2 === 1, ascii) && commandAt(\result.commands, numberAt(\result.rowLineStart, r, 0) + c).tones === repeated(reachedAt(stations, numberAt(\result.layout.rowStart, r, 0) + c + 1) ? "d" : "m", commandAt(\result.commands, numberAt(\result.rowLineStart, r, 0) + c).text.length))))
  //@ ensures forall(r: nat, r < \result.layout.rowStart.length && r >= 1 && !\result.layout.narrow ==> (commandAt(\result.commands, numberAt(\result.rowLineStart, r, 0) + (numberAt(\result.layout.rowSize, r, 0) >= 1 ? numberAt(\result.layout.rowSize, r, 0) - 1 : 0)).kind === "put" && commandAt(\result.commands, numberAt(\result.rowLineStart, r, 0) + (numberAt(\result.layout.rowSize, r, 0) >= 1 ? numberAt(\result.layout.rowSize, r, 0) - 1 : 0)).track && commandAt(\result.commands, numberAt(\result.rowLineStart, r, 0) + (numberAt(\result.layout.rowSize, r, 0) >= 1 ? numberAt(\result.layout.rowSize, r, 0) - 1 : 0)).y === numberAt(\result.layout.rowLine, r, 0) && commandAt(\result.commands, numberAt(\result.rowLineStart, r, 0) + (numberAt(\result.layout.rowSize, r, 0) >= 1 ? numberAt(\result.layout.rowSize, r, 0) - 1 : 0)).tones === repeated(reachedAt(stations, numberAt(\result.layout.rowStart, r, 0)) ? "d" : "m", commandAt(\result.commands, numberAt(\result.rowLineStart, r, 0) + (numberAt(\result.layout.rowSize, r, 0) >= 1 ? numberAt(\result.layout.rowSize, r, 0) - 1 : 0)).text.length)))
  //@ ensures forall(r: nat, r + 1 < \result.layout.rowStart.length && !\result.layout.narrow ==> (commandAt(\result.commands, numberAt(\result.rowEnd, r, 0)).kind === "put" && commandAt(\result.commands, numberAt(\result.rowEnd, r, 0)).track && commandAt(\result.commands, numberAt(\result.rowEnd, r, 0)).y === numberAt(\result.layout.rowLine, r, 0) && commandAt(\result.commands, numberAt(\result.rowEnd, r, 0)).tones === repeated(reachedAt(stations, numberAt(\result.layout.rowStart, r + 1, 0)) ? "d" : "m", commandAt(\result.commands, numberAt(\result.rowEnd, r, 0)).text.length)))
```

**Tests**

<details>
<summary>Scenario: whatever is selected shows at least one character in the selected tone, at every width in either style</summary>

```gherkin
@unit @passed
Scenario: whatever is selected shows at least one character in the selected tone, at every width in either style
  Given each selectable item of the review fixtures
  When  metroRows draws each selected at every width from 1 to 120, in both styles
  Then  at least one of its characters is in the selected tone
```

</details>

Still open: does this contract survive the fourth review of metro-map.ts, which is in review and may change its contracts? Until someone answers, the plan assumes it stays as written here

</details>

<details>
<summary>Every station's notes, in order, one a line under its label: note k of station i is command 4 × i + k of the notes, at the station's column, k + 2 lines under its row's line, inside the map</summary>

```mermaid
flowchart TB
  m["● security"] --> l["security"] --> n1["⟲ 2 of 10"] --> n2["⇄ 1 repair"] --> n3["may stop"]
```

**Caption:** Each note has its own command and its own line under the label, so none is dropped or moved.

**Formal spec**

[`metro-map.ts:2408-2464`](https://github.com/githubnext/pdd-kit/blob/f2c6f4c3c6108fd137136c2a93e606ae44171930/packages/core/src/progress/metro-map.ts#L2408-L2464)

```typescript
export function metroMap(stations: MapStation[], moves: MapMove[], tags: MapTag[], width: number, ascii: boolean): MetroDrawing {
  // Note: the moves come in their stations' order, as progressGroups lists them.
  //@ requires forall(k: nat, k + 1 < moves.length ==> moves[k].from <= moves[k + 1].from)
  // Every move leaves a station of the map
  //@ requires forall(k: nat, k < moves.length ==> (moves[k].from >= 0 && moves[k].from < stations.length))
  // Every move that isn't a fold goes back to a station of the map, and every station is one of the eight milestones
  //@ requires forall(k: nat, k < moves.length ==> (moves[k].fold || (moves[k].to >= 0 && moves[k].to < stations.length)))
  //@ requires forall(i: nat, i < stations.length ==> (stations[i].milestone >= 0 && stations[i].milestone < 8))
  //@ ensures \result.cells.length === \result.tones.length && \result.cells.length === \result.owners.length
  //@ ensures forall(y: nat, y < \result.cells.length ==> (\result.cells[y].length <= (width > 0 ? width : 0) && \result.tones[y].length === \result.cells[y].length && \result.owners[y].length === \result.cells[y].length))
  //@ ensures stations.length === 0 ==> \result.cells.length === 0
  //@ ensures forall(i: nat, i < stations.length ==> (stationLine(\result.layout, i) >= 0 && stationLine(\result.layout, i) + 1 < \result.cells.length))
  //@ ensures width >= 1 ==> forall(i: nat, i < stations.length ==> (numberAt(\result.layout.stationX, i, 0) >= 0 && numberAt(\result.layout.stationX, i, 0) < width))
  //@ ensures !\result.overlap ==> forall(i: nat, i < stations.length && width >= 1 ==> (cellAt(\result.cells, stationLine(\result.layout, i), numberAt(\result.layout.stationX, i, 0)) === stationMark(stations[i].status, ascii) && cellAt(\result.tones, stationLine(\result.layout, i), numberAt(\result.layout.stationX, i, 0)) === statusTone(stations[i].status) && ownerAt(\result.owners, stationLine(\result.layout, i), numberAt(\result.layout.stationX, i, 0)) === \result.commands.length - stations.length + i))
  //@ ensures !\result.overlap ==> forall(c: nat, c < \result.commands.length && \result.commands[c].kind === "put" && !\result.commands[c].track && \result.commands[c].y >= 0 && \result.commands[c].y < \result.cells.length && \result.commands[c].x >= 0 ==> forall(k: nat, k < \result.commands[c].text.length && plainCell(\result.commands[c].text.slice(k, k + 1)) !== " " && \result.commands[c].x + k < width ==> (cellAt(\result.cells, \result.commands[c].y, \result.commands[c].x + k) === plainCell(\result.commands[c].text.slice(k, k + 1)) && cellAt(\result.tones, \result.commands[c].y, \result.commands[c].x + k) === paintCode(\result.commands[c], k) && ownerAt(\result.owners, \result.commands[c].y, \result.commands[c].x + k) === c)))
  //@ ensures forall(c: nat, c < \result.commands.length ==> (\result.commands[c].selected <==> c === \result.selected))
  //@ ensures forall(y: nat, forall(x: nat, y < \result.tones.length && x < \result.tones[y].length && \result.tones[y][x] === "S" ==> (\result.selected >= 0 && \result.selected < \result.commands.length && \result.commands[\result.selected].y === y && \result.commands[\result.selected].x <= x && x < \result.commands[\result.selected].x + \result.commands[\result.selected].text.length)))
  //@ ensures selectedFrom(stations, 0) >= 0 ==> (\result.selected >= 0 && \result.selected < \result.commands.length && \result.commands[\result.selected].kind === "put" && \result.commands[\result.selected].x === numberAt(\result.layout.stationX, selectedFrom(stations, 0), 0) && \result.commands[\result.selected].y === stationLine(\result.layout, selectedFrom(stations, 0)) + 1 && \result.commands[\result.selected].text === cut(milestoneShortName(stations[selectedFrom(stations, 0)].milestone), labelRoom(width), ascii))
  //@ ensures (selectedFrom(stations, 0) < 0 && \result.selected >= 0) ==> (selectedMoveFrom(moves, 0) >= 0 && \result.commands[\result.selected].kind === "put" && \result.commands[\result.selected].y === numberAt(\result.layout.moveLine, selectedMoveFrom(moves, 0), 0))
  //@ ensures (selectedFrom(stations, 0) < 0 && \result.selected >= 0 && moveIsStub(\result.layout, moves[selectedMoveFrom(moves, 0)], selectedMoveFrom(moves, 0))) ==> (\result.commands[\result.selected].text === cut(moveTextFor(moves[selectedMoveFrom(moves, 0)], moves[selectedMoveFrom(moves, 0)].to >= 0 && moves[selectedMoveFrom(moves, 0)].to < stations.length ? stations[moves[selectedMoveFrom(moves, 0)].to].milestone : noStation, ascii), stubRoom(width), ascii) && \result.commands[\result.selected].x === numberAt(\result.layout.moveStart, selectedMoveFrom(moves, 0), numberAt(\result.layout.stationX, moves[selectedMoveFrom(moves, 0)].from, 0)))
  //@ ensures (selectedFrom(stations, 0) < 0 && \result.selected >= 0 && !moveIsStub(\result.layout, moves[selectedMoveFrom(moves, 0)], selectedMoveFrom(moves, 0))) ==> (\result.commands[\result.selected].text === cut(trackLabel(moves[selectedMoveFrom(moves, 0)].clock, ascii), mapGap - 1, ascii) && \result.commands[\result.selected].x > smaller(numberAt(\result.layout.stationX, moves[selectedMoveFrom(moves, 0)].from, 0), numberAt(\result.layout.stationX, moves[selectedMoveFrom(moves, 0)].to, 0)) && \result.commands[\result.selected].x + \result.commands[\result.selected].text.length <= larger(numberAt(\result.layout.stationX, moves[selectedMoveFrom(moves, 0)].from, 0), numberAt(\result.layout.stationX, moves[selectedMoveFrom(moves, 0)].to, 0)))
  //@ ensures (\result.selected >= 0 && !\result.overlap && width >= 1) ==> (\result.selected < \result.commands.length && cellAt(\result.cells, \result.commands[\result.selected].y, \result.commands[\result.selected].x + leadOf(\result.commands[\result.selected].text)) !== " " && cellAt(\result.tones, \result.commands[\result.selected].y, \result.commands[\result.selected].x + leadOf(\result.commands[\result.selected].text)) === "S")
  //@ ensures \result.selected >= 0 <==> (selectedFrom(stations, 0) >= 0 || selectedMoveFrom(moves, 0) >= 0)
  //@ ensures forall(y: nat, forall(x: nat, y < \result.cells.length && x < \result.cells[y].length ==> !isControl(\result.cells[y][x])))
  //@ ensures \result.layout.perRow >= 1 && \result.layout.stationRow.length === stations.length && \result.layout.stationSlot.length === stations.length && \result.layout.stationX.length === stations.length
  //@ ensures stations.length > 0 ==> (\result.layout.stationRow[0] === 0 && \result.layout.stationSlot[0] === 0)
  //@ ensures forall(i: nat, i + 1 < \result.layout.stationRow.length && i + 1 < \result.layout.stationSlot.length ==> ((\result.layout.stationRow[i + 1] === \result.layout.stationRow[i] && \result.layout.stationSlot[i + 1] === \result.layout.stationSlot[i] + 1) || (\result.layout.stationRow[i + 1] === \result.layout.stationRow[i] + 1 && \result.layout.stationSlot[i + 1] === 0)))
  //@ ensures forall(i: nat, i < \result.layout.stationSlot.length ==> (\result.layout.stationSlot[i] >= 0 && \result.layout.stationSlot[i] < \result.layout.perRow))
  //@ ensures forall(i: nat, i + 1 < \result.layout.stationRow.length && i + 1 < \result.layout.stationSlot.length ==> (\result.layout.stationRow[i + 1] === \result.layout.stationRow[i] + 1 ==> \result.layout.stationSlot[i] === \result.layout.perRow - 1))
  //@ ensures forall(i: nat, i < \result.layout.stationX.length && i < \result.layout.stationRow.length && i < \result.layout.stationSlot.length ==> \result.layout.stationX[i] === (\result.layout.narrow ? 0 : (\result.layout.stationRow[i] % 2 === 1 ? 2 + 12 * (\result.layout.perRow - 1 - \result.layout.stationSlot[i]) : 2 + 12 * \result.layout.stationSlot[i])))
  //@ ensures \result.layout.narrow <==> width < 5
  //@ ensures \result.layout.narrow ==> \result.layout.perRow === 1
  //@ ensures \result.layout.fits.length === 7 && \result.layout.perRow === (\result.layout.narrow ? 1 : stationsPerRow(\result.layout.fits))
  //@ ensures (!\result.layout.narrow && \result.layout.perRow > 1) ==> \result.layout.turn + 1 <= width
  // Every station's notes, in order, one a line under its label: note k of station i is command 4 × i + k of the notes, at the station's column, k + 2 lines under its row's line, inside the map
  //@ ensures \result.commands.length >= 5 * stations.length
  //@ ensures forall(i: nat, forall(k: nat, i < stations.length && k < notesUnder(stations[i]) ==> (commandAt(\result.commands, \result.commands.length - 5 * stations.length + 4 * i + k).kind === "put" && !commandAt(\result.commands, \result.commands.length - 5 * stations.length + 4 * i + k).track && commandAt(\result.commands, \result.commands.length - 5 * stations.length + 4 * i + k).x === numberAt(\result.layout.stationX, i, 0) && commandAt(\result.commands, \result.commands.length - 5 * stations.length + 4 * i + k).y === stationLine(\result.layout, i) + 2 + k && stationLine(\result.layout, i) + 2 + k < \result.cells.length && commandAt(\result.commands, \result.commands.length - 5 * stations.length + 4 * i + k).text === noteShown(stations[i], k, labelRoom(width), ascii))))
  //@ ensures !\result.overlap ==> forall(i: nat, forall(k: nat, forall(j: nat, i < stations.length && k < notesUnder(stations[i]) && j < noteShown(stations[i], k, labelRoom(width), ascii).length && plainCell(noteShown(stations[i], k, labelRoom(width), ascii).slice(j, j + 1)) !== " " && numberAt(\result.layout.stationX, i, 0) + j < width ==> (cellAt(\result.cells, stationLine(\result.layout, i) + 2 + k, numberAt(\result.layout.stationX, i, 0) + j) === plainCell(noteShown(stations[i], k, labelRoom(width), ascii).slice(j, j + 1)) && cellAt(\result.tones, stationLine(\result.layout, i) + 2 + k, numberAt(\result.layout.stationX, i, 0) + j) === noteTone(stations[i], k)))))
  //@ ensures \result.rowLineStart.length === \result.layout.rowStart.length && \result.rowEnd.length === \result.layout.rowStart.length
  //@ ensures forall(r: nat, forall(c: nat, r < \result.layout.rowStart.length && c < (numberAt(\result.layout.rowSize, r, 0) >= 1 ? numberAt(\result.layout.rowSize, r, 0) - 1 : 0) ==> (commandAt(\result.commands, numberAt(\result.rowLineStart, r, 0) + c).kind === "put" && commandAt(\result.commands, numberAt(\result.rowLineStart, r, 0) + c).track && commandAt(\result.commands, numberAt(\result.rowLineStart, r, 0) + c).y === numberAt(\result.layout.rowLine, r, 0) && commandAt(\result.commands, numberAt(\result.rowLineStart, r, 0) + c).x === smaller(numberAt(\result.layout.stationX, numberAt(\result.layout.rowStart, r, 0) + c, 0), numberAt(\result.layout.stationX, numberAt(\result.layout.rowStart, r, 0) + c + 1, 0)) + 1 && commandAt(\result.commands, numberAt(\result.rowLineStart, r, 0) + c).text === segmentText(reachedAt(stations, numberAt(\result.layout.rowStart, r, 0) + c + 1), r % 2 === 1, ascii) && commandAt(\result.commands, numberAt(\result.rowLineStart, r, 0) + c).tones === repeated(reachedAt(stations, numberAt(\result.layout.rowStart, r, 0) + c + 1) ? "d" : "m", commandAt(\result.commands, numberAt(\result.rowLineStart, r, 0) + c).text.length))))
  //@ ensures forall(r: nat, r < \result.layout.rowStart.length && r >= 1 && !\result.layout.narrow ==> (commandAt(\result.commands, numberAt(\result.rowLineStart, r, 0) + (numberAt(\result.layout.rowSize, r, 0) >= 1 ? numberAt(\result.layout.rowSize, r, 0) - 1 : 0)).kind === "put" && commandAt(\result.commands, numberAt(\result.rowLineStart, r, 0) + (numberAt(\result.layout.rowSize, r, 0) >= 1 ? numberAt(\result.layout.rowSize, r, 0) - 1 : 0)).track && commandAt(\result.commands, numberAt(\result.rowLineStart, r, 0) + (numberAt(\result.layout.rowSize, r, 0) >= 1 ? numberAt(\result.layout.rowSize, r, 0) - 1 : 0)).y === numberAt(\result.layout.rowLine, r, 0) && commandAt(\result.commands, numberAt(\result.rowLineStart, r, 0) + (numberAt(\result.layout.rowSize, r, 0) >= 1 ? numberAt(\result.layout.rowSize, r, 0) - 1 : 0)).tones === repeated(reachedAt(stations, numberAt(\result.layout.rowStart, r, 0)) ? "d" : "m", commandAt(\result.commands, numberAt(\result.rowLineStart, r, 0) + (numberAt(\result.layout.rowSize, r, 0) >= 1 ? numberAt(\result.layout.rowSize, r, 0) - 1 : 0)).text.length)))
  //@ ensures forall(r: nat, r + 1 < \result.layout.rowStart.length && !\result.layout.narrow ==> (commandAt(\result.commands, numberAt(\result.rowEnd, r, 0)).kind === "put" && commandAt(\result.commands, numberAt(\result.rowEnd, r, 0)).track && commandAt(\result.commands, numberAt(\result.rowEnd, r, 0)).y === numberAt(\result.layout.rowLine, r, 0) && commandAt(\result.commands, numberAt(\result.rowEnd, r, 0)).tones === repeated(reachedAt(stations, numberAt(\result.layout.rowStart, r + 1, 0)) ? "d" : "m", commandAt(\result.commands, numberAt(\result.rowEnd, r, 0)).text.length)))
```

**Tests**

<details>
<summary>Scenario: the tenth security try keeps the same words in ASCII as in Unicode, cut at the same point</summary>

```gherkin
@unit @passed
Scenario: the tenth security try keeps the same words in ASCII as in Unicode, cut at the same point
  Given a parsed run on its tenth security try after nine repairs
  When  metroRows draws it at 100 columns
  Then  its three notes stand one a line under the security label, in order
```

</details>

Still open: does this contract survive the fourth review of metro-map.ts, which is in review and may change its contracts? Until someone answers, the plan assumes it stays as written here

</details>

<details>
<summary>Unless parts overlap, each note's characters stand in their cells, in the note's tone</summary>

```mermaid
flowchart LR
  n["note k of station i"] --> c["each character at the station's column + j, k + 2 lines under the row"] --> t["in the note's tone"]
```

**Caption:** A note's words reach the cells under their station, each in the note's tone: a running loop's tries in the now tone, the rest muted.

**Formal spec**

[`metro-map.ts:2408-2464`](https://github.com/githubnext/pdd-kit/blob/f2c6f4c3c6108fd137136c2a93e606ae44171930/packages/core/src/progress/metro-map.ts#L2408-L2464)

```typescript
export function metroMap(stations: MapStation[], moves: MapMove[], tags: MapTag[], width: number, ascii: boolean): MetroDrawing {
  // Note: the moves come in their stations' order, as progressGroups lists them.
  //@ requires forall(k: nat, k + 1 < moves.length ==> moves[k].from <= moves[k + 1].from)
  // Every move leaves a station of the map
  //@ requires forall(k: nat, k < moves.length ==> (moves[k].from >= 0 && moves[k].from < stations.length))
  // Every move that isn't a fold goes back to a station of the map, and every station is one of the eight milestones
  //@ requires forall(k: nat, k < moves.length ==> (moves[k].fold || (moves[k].to >= 0 && moves[k].to < stations.length)))
  //@ requires forall(i: nat, i < stations.length ==> (stations[i].milestone >= 0 && stations[i].milestone < 8))
  //@ ensures \result.cells.length === \result.tones.length && \result.cells.length === \result.owners.length
  //@ ensures forall(y: nat, y < \result.cells.length ==> (\result.cells[y].length <= (width > 0 ? width : 0) && \result.tones[y].length === \result.cells[y].length && \result.owners[y].length === \result.cells[y].length))
  //@ ensures stations.length === 0 ==> \result.cells.length === 0
  //@ ensures forall(i: nat, i < stations.length ==> (stationLine(\result.layout, i) >= 0 && stationLine(\result.layout, i) + 1 < \result.cells.length))
  //@ ensures width >= 1 ==> forall(i: nat, i < stations.length ==> (numberAt(\result.layout.stationX, i, 0) >= 0 && numberAt(\result.layout.stationX, i, 0) < width))
  //@ ensures !\result.overlap ==> forall(i: nat, i < stations.length && width >= 1 ==> (cellAt(\result.cells, stationLine(\result.layout, i), numberAt(\result.layout.stationX, i, 0)) === stationMark(stations[i].status, ascii) && cellAt(\result.tones, stationLine(\result.layout, i), numberAt(\result.layout.stationX, i, 0)) === statusTone(stations[i].status) && ownerAt(\result.owners, stationLine(\result.layout, i), numberAt(\result.layout.stationX, i, 0)) === \result.commands.length - stations.length + i))
  //@ ensures !\result.overlap ==> forall(c: nat, c < \result.commands.length && \result.commands[c].kind === "put" && !\result.commands[c].track && \result.commands[c].y >= 0 && \result.commands[c].y < \result.cells.length && \result.commands[c].x >= 0 ==> forall(k: nat, k < \result.commands[c].text.length && plainCell(\result.commands[c].text.slice(k, k + 1)) !== " " && \result.commands[c].x + k < width ==> (cellAt(\result.cells, \result.commands[c].y, \result.commands[c].x + k) === plainCell(\result.commands[c].text.slice(k, k + 1)) && cellAt(\result.tones, \result.commands[c].y, \result.commands[c].x + k) === paintCode(\result.commands[c], k) && ownerAt(\result.owners, \result.commands[c].y, \result.commands[c].x + k) === c)))
  //@ ensures forall(c: nat, c < \result.commands.length ==> (\result.commands[c].selected <==> c === \result.selected))
  //@ ensures forall(y: nat, forall(x: nat, y < \result.tones.length && x < \result.tones[y].length && \result.tones[y][x] === "S" ==> (\result.selected >= 0 && \result.selected < \result.commands.length && \result.commands[\result.selected].y === y && \result.commands[\result.selected].x <= x && x < \result.commands[\result.selected].x + \result.commands[\result.selected].text.length)))
  //@ ensures selectedFrom(stations, 0) >= 0 ==> (\result.selected >= 0 && \result.selected < \result.commands.length && \result.commands[\result.selected].kind === "put" && \result.commands[\result.selected].x === numberAt(\result.layout.stationX, selectedFrom(stations, 0), 0) && \result.commands[\result.selected].y === stationLine(\result.layout, selectedFrom(stations, 0)) + 1 && \result.commands[\result.selected].text === cut(milestoneShortName(stations[selectedFrom(stations, 0)].milestone), labelRoom(width), ascii))
  //@ ensures (selectedFrom(stations, 0) < 0 && \result.selected >= 0) ==> (selectedMoveFrom(moves, 0) >= 0 && \result.commands[\result.selected].kind === "put" && \result.commands[\result.selected].y === numberAt(\result.layout.moveLine, selectedMoveFrom(moves, 0), 0))
  //@ ensures (selectedFrom(stations, 0) < 0 && \result.selected >= 0 && moveIsStub(\result.layout, moves[selectedMoveFrom(moves, 0)], selectedMoveFrom(moves, 0))) ==> (\result.commands[\result.selected].text === cut(moveTextFor(moves[selectedMoveFrom(moves, 0)], moves[selectedMoveFrom(moves, 0)].to >= 0 && moves[selectedMoveFrom(moves, 0)].to < stations.length ? stations[moves[selectedMoveFrom(moves, 0)].to].milestone : noStation, ascii), stubRoom(width), ascii) && \result.commands[\result.selected].x === numberAt(\result.layout.moveStart, selectedMoveFrom(moves, 0), numberAt(\result.layout.stationX, moves[selectedMoveFrom(moves, 0)].from, 0)))
  //@ ensures (selectedFrom(stations, 0) < 0 && \result.selected >= 0 && !moveIsStub(\result.layout, moves[selectedMoveFrom(moves, 0)], selectedMoveFrom(moves, 0))) ==> (\result.commands[\result.selected].text === cut(trackLabel(moves[selectedMoveFrom(moves, 0)].clock, ascii), mapGap - 1, ascii) && \result.commands[\result.selected].x > smaller(numberAt(\result.layout.stationX, moves[selectedMoveFrom(moves, 0)].from, 0), numberAt(\result.layout.stationX, moves[selectedMoveFrom(moves, 0)].to, 0)) && \result.commands[\result.selected].x + \result.commands[\result.selected].text.length <= larger(numberAt(\result.layout.stationX, moves[selectedMoveFrom(moves, 0)].from, 0), numberAt(\result.layout.stationX, moves[selectedMoveFrom(moves, 0)].to, 0)))
  //@ ensures (\result.selected >= 0 && !\result.overlap && width >= 1) ==> (\result.selected < \result.commands.length && cellAt(\result.cells, \result.commands[\result.selected].y, \result.commands[\result.selected].x + leadOf(\result.commands[\result.selected].text)) !== " " && cellAt(\result.tones, \result.commands[\result.selected].y, \result.commands[\result.selected].x + leadOf(\result.commands[\result.selected].text)) === "S")
  //@ ensures \result.selected >= 0 <==> (selectedFrom(stations, 0) >= 0 || selectedMoveFrom(moves, 0) >= 0)
  //@ ensures forall(y: nat, forall(x: nat, y < \result.cells.length && x < \result.cells[y].length ==> !isControl(\result.cells[y][x])))
  //@ ensures \result.layout.perRow >= 1 && \result.layout.stationRow.length === stations.length && \result.layout.stationSlot.length === stations.length && \result.layout.stationX.length === stations.length
  //@ ensures stations.length > 0 ==> (\result.layout.stationRow[0] === 0 && \result.layout.stationSlot[0] === 0)
  //@ ensures forall(i: nat, i + 1 < \result.layout.stationRow.length && i + 1 < \result.layout.stationSlot.length ==> ((\result.layout.stationRow[i + 1] === \result.layout.stationRow[i] && \result.layout.stationSlot[i + 1] === \result.layout.stationSlot[i] + 1) || (\result.layout.stationRow[i + 1] === \result.layout.stationRow[i] + 1 && \result.layout.stationSlot[i + 1] === 0)))
  //@ ensures forall(i: nat, i < \result.layout.stationSlot.length ==> (\result.layout.stationSlot[i] >= 0 && \result.layout.stationSlot[i] < \result.layout.perRow))
  //@ ensures forall(i: nat, i + 1 < \result.layout.stationRow.length && i + 1 < \result.layout.stationSlot.length ==> (\result.layout.stationRow[i + 1] === \result.layout.stationRow[i] + 1 ==> \result.layout.stationSlot[i] === \result.layout.perRow - 1))
  //@ ensures forall(i: nat, i < \result.layout.stationX.length && i < \result.layout.stationRow.length && i < \result.layout.stationSlot.length ==> \result.layout.stationX[i] === (\result.layout.narrow ? 0 : (\result.layout.stationRow[i] % 2 === 1 ? 2 + 12 * (\result.layout.perRow - 1 - \result.layout.stationSlot[i]) : 2 + 12 * \result.layout.stationSlot[i])))
  //@ ensures \result.layout.narrow <==> width < 5
  //@ ensures \result.layout.narrow ==> \result.layout.perRow === 1
  //@ ensures \result.layout.fits.length === 7 && \result.layout.perRow === (\result.layout.narrow ? 1 : stationsPerRow(\result.layout.fits))
  //@ ensures (!\result.layout.narrow && \result.layout.perRow > 1) ==> \result.layout.turn + 1 <= width
  //@ ensures \result.commands.length >= 5 * stations.length
  //@ ensures forall(i: nat, forall(k: nat, i < stations.length && k < notesUnder(stations[i]) ==> (commandAt(\result.commands, \result.commands.length - 5 * stations.length + 4 * i + k).kind === "put" && !commandAt(\result.commands, \result.commands.length - 5 * stations.length + 4 * i + k).track && commandAt(\result.commands, \result.commands.length - 5 * stations.length + 4 * i + k).x === numberAt(\result.layout.stationX, i, 0) && commandAt(\result.commands, \result.commands.length - 5 * stations.length + 4 * i + k).y === stationLine(\result.layout, i) + 2 + k && stationLine(\result.layout, i) + 2 + k < \result.cells.length && commandAt(\result.commands, \result.commands.length - 5 * stations.length + 4 * i + k).text === noteShown(stations[i], k, labelRoom(width), ascii))))
  // Unless parts overlap, each note's characters stand in their cells, in the note's tone
  //@ ensures !\result.overlap ==> forall(i: nat, forall(k: nat, forall(j: nat, i < stations.length && k < notesUnder(stations[i]) && j < noteShown(stations[i], k, labelRoom(width), ascii).length && plainCell(noteShown(stations[i], k, labelRoom(width), ascii).slice(j, j + 1)) !== " " && numberAt(\result.layout.stationX, i, 0) + j < width ==> (cellAt(\result.cells, stationLine(\result.layout, i) + 2 + k, numberAt(\result.layout.stationX, i, 0) + j) === plainCell(noteShown(stations[i], k, labelRoom(width), ascii).slice(j, j + 1)) && cellAt(\result.tones, stationLine(\result.layout, i) + 2 + k, numberAt(\result.layout.stationX, i, 0) + j) === noteTone(stations[i], k)))))
  //@ ensures \result.rowLineStart.length === \result.layout.rowStart.length && \result.rowEnd.length === \result.layout.rowStart.length
  //@ ensures forall(r: nat, forall(c: nat, r < \result.layout.rowStart.length && c < (numberAt(\result.layout.rowSize, r, 0) >= 1 ? numberAt(\result.layout.rowSize, r, 0) - 1 : 0) ==> (commandAt(\result.commands, numberAt(\result.rowLineStart, r, 0) + c).kind === "put" && commandAt(\result.commands, numberAt(\result.rowLineStart, r, 0) + c).track && commandAt(\result.commands, numberAt(\result.rowLineStart, r, 0) + c).y === numberAt(\result.layout.rowLine, r, 0) && commandAt(\result.commands, numberAt(\result.rowLineStart, r, 0) + c).x === smaller(numberAt(\result.layout.stationX, numberAt(\result.layout.rowStart, r, 0) + c, 0), numberAt(\result.layout.stationX, numberAt(\result.layout.rowStart, r, 0) + c + 1, 0)) + 1 && commandAt(\result.commands, numberAt(\result.rowLineStart, r, 0) + c).text === segmentText(reachedAt(stations, numberAt(\result.layout.rowStart, r, 0) + c + 1), r % 2 === 1, ascii) && commandAt(\result.commands, numberAt(\result.rowLineStart, r, 0) + c).tones === repeated(reachedAt(stations, numberAt(\result.layout.rowStart, r, 0) + c + 1) ? "d" : "m", commandAt(\result.commands, numberAt(\result.rowLineStart, r, 0) + c).text.length))))
  //@ ensures forall(r: nat, r < \result.layout.rowStart.length && r >= 1 && !\result.layout.narrow ==> (commandAt(\result.commands, numberAt(\result.rowLineStart, r, 0) + (numberAt(\result.layout.rowSize, r, 0) >= 1 ? numberAt(\result.layout.rowSize, r, 0) - 1 : 0)).kind === "put" && commandAt(\result.commands, numberAt(\result.rowLineStart, r, 0) + (numberAt(\result.layout.rowSize, r, 0) >= 1 ? numberAt(\result.layout.rowSize, r, 0) - 1 : 0)).track && commandAt(\result.commands, numberAt(\result.rowLineStart, r, 0) + (numberAt(\result.layout.rowSize, r, 0) >= 1 ? numberAt(\result.layout.rowSize, r, 0) - 1 : 0)).y === numberAt(\result.layout.rowLine, r, 0) && commandAt(\result.commands, numberAt(\result.rowLineStart, r, 0) + (numberAt(\result.layout.rowSize, r, 0) >= 1 ? numberAt(\result.layout.rowSize, r, 0) - 1 : 0)).tones === repeated(reachedAt(stations, numberAt(\result.layout.rowStart, r, 0)) ? "d" : "m", commandAt(\result.commands, numberAt(\result.rowLineStart, r, 0) + (numberAt(\result.layout.rowSize, r, 0) >= 1 ? numberAt(\result.layout.rowSize, r, 0) - 1 : 0)).text.length)))
  //@ ensures forall(r: nat, r + 1 < \result.layout.rowStart.length && !\result.layout.narrow ==> (commandAt(\result.commands, numberAt(\result.rowEnd, r, 0)).kind === "put" && commandAt(\result.commands, numberAt(\result.rowEnd, r, 0)).track && commandAt(\result.commands, numberAt(\result.rowEnd, r, 0)).y === numberAt(\result.layout.rowLine, r, 0) && commandAt(\result.commands, numberAt(\result.rowEnd, r, 0)).tones === repeated(reachedAt(stations, numberAt(\result.layout.rowStart, r + 1, 0)) ? "d" : "m", commandAt(\result.commands, numberAt(\result.rowEnd, r, 0)).text.length)))
```

**Tests**

<details>
<summary>Scenario: one repair is drawn in the singular, and more in the plural</summary>

```gherkin
@unit @passed
Scenario: one repair is drawn in the singular, and more in the plural
  Given runs with one and with two repairs
  When  metroRows draws them
  Then  the notes read 1 repair and 2 repairs
```

</details>

Still open: does this contract survive the fourth review of metro-map.ts, which is in review and may change its contracts? Until someone answers, the plan assumes it stays as written here

</details>

<details>
<summary>Each row's lines exist: its segments, each into the next station on the row's line, solid and in the done tone exactly when the run reached it; the turn into the row; and the turn out of it</summary>

```mermaid
flowchart LR
  a["✓"] -- "━━━ done" --> b["✓"] -- "┄┄┄ muted" --> c["○"]
  c --> t["turn out, down to the next row"]
```

**Caption:** Every row draws its line: one segment into each next station, the turn into it from the row above and the turn out of it.

**Formal spec**

[`metro-map.ts:2408-2464`](https://github.com/githubnext/pdd-kit/blob/f2c6f4c3c6108fd137136c2a93e606ae44171930/packages/core/src/progress/metro-map.ts#L2408-L2464)

```typescript
export function metroMap(stations: MapStation[], moves: MapMove[], tags: MapTag[], width: number, ascii: boolean): MetroDrawing {
  // Note: the moves come in their stations' order, as progressGroups lists them.
  //@ requires forall(k: nat, k + 1 < moves.length ==> moves[k].from <= moves[k + 1].from)
  // Every move leaves a station of the map
  //@ requires forall(k: nat, k < moves.length ==> (moves[k].from >= 0 && moves[k].from < stations.length))
  // Every move that isn't a fold goes back to a station of the map, and every station is one of the eight milestones
  //@ requires forall(k: nat, k < moves.length ==> (moves[k].fold || (moves[k].to >= 0 && moves[k].to < stations.length)))
  //@ requires forall(i: nat, i < stations.length ==> (stations[i].milestone >= 0 && stations[i].milestone < 8))
  //@ ensures \result.cells.length === \result.tones.length && \result.cells.length === \result.owners.length
  //@ ensures forall(y: nat, y < \result.cells.length ==> (\result.cells[y].length <= (width > 0 ? width : 0) && \result.tones[y].length === \result.cells[y].length && \result.owners[y].length === \result.cells[y].length))
  //@ ensures stations.length === 0 ==> \result.cells.length === 0
  //@ ensures forall(i: nat, i < stations.length ==> (stationLine(\result.layout, i) >= 0 && stationLine(\result.layout, i) + 1 < \result.cells.length))
  //@ ensures width >= 1 ==> forall(i: nat, i < stations.length ==> (numberAt(\result.layout.stationX, i, 0) >= 0 && numberAt(\result.layout.stationX, i, 0) < width))
  //@ ensures !\result.overlap ==> forall(i: nat, i < stations.length && width >= 1 ==> (cellAt(\result.cells, stationLine(\result.layout, i), numberAt(\result.layout.stationX, i, 0)) === stationMark(stations[i].status, ascii) && cellAt(\result.tones, stationLine(\result.layout, i), numberAt(\result.layout.stationX, i, 0)) === statusTone(stations[i].status) && ownerAt(\result.owners, stationLine(\result.layout, i), numberAt(\result.layout.stationX, i, 0)) === \result.commands.length - stations.length + i))
  //@ ensures !\result.overlap ==> forall(c: nat, c < \result.commands.length && \result.commands[c].kind === "put" && !\result.commands[c].track && \result.commands[c].y >= 0 && \result.commands[c].y < \result.cells.length && \result.commands[c].x >= 0 ==> forall(k: nat, k < \result.commands[c].text.length && plainCell(\result.commands[c].text.slice(k, k + 1)) !== " " && \result.commands[c].x + k < width ==> (cellAt(\result.cells, \result.commands[c].y, \result.commands[c].x + k) === plainCell(\result.commands[c].text.slice(k, k + 1)) && cellAt(\result.tones, \result.commands[c].y, \result.commands[c].x + k) === paintCode(\result.commands[c], k) && ownerAt(\result.owners, \result.commands[c].y, \result.commands[c].x + k) === c)))
  //@ ensures forall(c: nat, c < \result.commands.length ==> (\result.commands[c].selected <==> c === \result.selected))
  //@ ensures forall(y: nat, forall(x: nat, y < \result.tones.length && x < \result.tones[y].length && \result.tones[y][x] === "S" ==> (\result.selected >= 0 && \result.selected < \result.commands.length && \result.commands[\result.selected].y === y && \result.commands[\result.selected].x <= x && x < \result.commands[\result.selected].x + \result.commands[\result.selected].text.length)))
  //@ ensures selectedFrom(stations, 0) >= 0 ==> (\result.selected >= 0 && \result.selected < \result.commands.length && \result.commands[\result.selected].kind === "put" && \result.commands[\result.selected].x === numberAt(\result.layout.stationX, selectedFrom(stations, 0), 0) && \result.commands[\result.selected].y === stationLine(\result.layout, selectedFrom(stations, 0)) + 1 && \result.commands[\result.selected].text === cut(milestoneShortName(stations[selectedFrom(stations, 0)].milestone), labelRoom(width), ascii))
  //@ ensures (selectedFrom(stations, 0) < 0 && \result.selected >= 0) ==> (selectedMoveFrom(moves, 0) >= 0 && \result.commands[\result.selected].kind === "put" && \result.commands[\result.selected].y === numberAt(\result.layout.moveLine, selectedMoveFrom(moves, 0), 0))
  //@ ensures (selectedFrom(stations, 0) < 0 && \result.selected >= 0 && moveIsStub(\result.layout, moves[selectedMoveFrom(moves, 0)], selectedMoveFrom(moves, 0))) ==> (\result.commands[\result.selected].text === cut(moveTextFor(moves[selectedMoveFrom(moves, 0)], moves[selectedMoveFrom(moves, 0)].to >= 0 && moves[selectedMoveFrom(moves, 0)].to < stations.length ? stations[moves[selectedMoveFrom(moves, 0)].to].milestone : noStation, ascii), stubRoom(width), ascii) && \result.commands[\result.selected].x === numberAt(\result.layout.moveStart, selectedMoveFrom(moves, 0), numberAt(\result.layout.stationX, moves[selectedMoveFrom(moves, 0)].from, 0)))
  //@ ensures (selectedFrom(stations, 0) < 0 && \result.selected >= 0 && !moveIsStub(\result.layout, moves[selectedMoveFrom(moves, 0)], selectedMoveFrom(moves, 0))) ==> (\result.commands[\result.selected].text === cut(trackLabel(moves[selectedMoveFrom(moves, 0)].clock, ascii), mapGap - 1, ascii) && \result.commands[\result.selected].x > smaller(numberAt(\result.layout.stationX, moves[selectedMoveFrom(moves, 0)].from, 0), numberAt(\result.layout.stationX, moves[selectedMoveFrom(moves, 0)].to, 0)) && \result.commands[\result.selected].x + \result.commands[\result.selected].text.length <= larger(numberAt(\result.layout.stationX, moves[selectedMoveFrom(moves, 0)].from, 0), numberAt(\result.layout.stationX, moves[selectedMoveFrom(moves, 0)].to, 0)))
  //@ ensures (\result.selected >= 0 && !\result.overlap && width >= 1) ==> (\result.selected < \result.commands.length && cellAt(\result.cells, \result.commands[\result.selected].y, \result.commands[\result.selected].x + leadOf(\result.commands[\result.selected].text)) !== " " && cellAt(\result.tones, \result.commands[\result.selected].y, \result.commands[\result.selected].x + leadOf(\result.commands[\result.selected].text)) === "S")
  //@ ensures \result.selected >= 0 <==> (selectedFrom(stations, 0) >= 0 || selectedMoveFrom(moves, 0) >= 0)
  //@ ensures forall(y: nat, forall(x: nat, y < \result.cells.length && x < \result.cells[y].length ==> !isControl(\result.cells[y][x])))
  //@ ensures \result.layout.perRow >= 1 && \result.layout.stationRow.length === stations.length && \result.layout.stationSlot.length === stations.length && \result.layout.stationX.length === stations.length
  //@ ensures stations.length > 0 ==> (\result.layout.stationRow[0] === 0 && \result.layout.stationSlot[0] === 0)
  //@ ensures forall(i: nat, i + 1 < \result.layout.stationRow.length && i + 1 < \result.layout.stationSlot.length ==> ((\result.layout.stationRow[i + 1] === \result.layout.stationRow[i] && \result.layout.stationSlot[i + 1] === \result.layout.stationSlot[i] + 1) || (\result.layout.stationRow[i + 1] === \result.layout.stationRow[i] + 1 && \result.layout.stationSlot[i + 1] === 0)))
  //@ ensures forall(i: nat, i < \result.layout.stationSlot.length ==> (\result.layout.stationSlot[i] >= 0 && \result.layout.stationSlot[i] < \result.layout.perRow))
  //@ ensures forall(i: nat, i + 1 < \result.layout.stationRow.length && i + 1 < \result.layout.stationSlot.length ==> (\result.layout.stationRow[i + 1] === \result.layout.stationRow[i] + 1 ==> \result.layout.stationSlot[i] === \result.layout.perRow - 1))
  //@ ensures forall(i: nat, i < \result.layout.stationX.length && i < \result.layout.stationRow.length && i < \result.layout.stationSlot.length ==> \result.layout.stationX[i] === (\result.layout.narrow ? 0 : (\result.layout.stationRow[i] % 2 === 1 ? 2 + 12 * (\result.layout.perRow - 1 - \result.layout.stationSlot[i]) : 2 + 12 * \result.layout.stationSlot[i])))
  //@ ensures \result.layout.narrow <==> width < 5
  //@ ensures \result.layout.narrow ==> \result.layout.perRow === 1
  //@ ensures \result.layout.fits.length === 7 && \result.layout.perRow === (\result.layout.narrow ? 1 : stationsPerRow(\result.layout.fits))
  //@ ensures (!\result.layout.narrow && \result.layout.perRow > 1) ==> \result.layout.turn + 1 <= width
  //@ ensures \result.commands.length >= 5 * stations.length
  //@ ensures forall(i: nat, forall(k: nat, i < stations.length && k < notesUnder(stations[i]) ==> (commandAt(\result.commands, \result.commands.length - 5 * stations.length + 4 * i + k).kind === "put" && !commandAt(\result.commands, \result.commands.length - 5 * stations.length + 4 * i + k).track && commandAt(\result.commands, \result.commands.length - 5 * stations.length + 4 * i + k).x === numberAt(\result.layout.stationX, i, 0) && commandAt(\result.commands, \result.commands.length - 5 * stations.length + 4 * i + k).y === stationLine(\result.layout, i) + 2 + k && stationLine(\result.layout, i) + 2 + k < \result.cells.length && commandAt(\result.commands, \result.commands.length - 5 * stations.length + 4 * i + k).text === noteShown(stations[i], k, labelRoom(width), ascii))))
  //@ ensures !\result.overlap ==> forall(i: nat, forall(k: nat, forall(j: nat, i < stations.length && k < notesUnder(stations[i]) && j < noteShown(stations[i], k, labelRoom(width), ascii).length && plainCell(noteShown(stations[i], k, labelRoom(width), ascii).slice(j, j + 1)) !== " " && numberAt(\result.layout.stationX, i, 0) + j < width ==> (cellAt(\result.cells, stationLine(\result.layout, i) + 2 + k, numberAt(\result.layout.stationX, i, 0) + j) === plainCell(noteShown(stations[i], k, labelRoom(width), ascii).slice(j, j + 1)) && cellAt(\result.tones, stationLine(\result.layout, i) + 2 + k, numberAt(\result.layout.stationX, i, 0) + j) === noteTone(stations[i], k)))))
  // Each row's lines exist: its segments, each into the next station on the row's line, solid and in the done tone exactly when the run reached it; the turn into the row; and the turn out of it
  //@ ensures \result.rowLineStart.length === \result.layout.rowStart.length && \result.rowEnd.length === \result.layout.rowStart.length
  //@ ensures forall(r: nat, forall(c: nat, r < \result.layout.rowStart.length && c < (numberAt(\result.layout.rowSize, r, 0) >= 1 ? numberAt(\result.layout.rowSize, r, 0) - 1 : 0) ==> (commandAt(\result.commands, numberAt(\result.rowLineStart, r, 0) + c).kind === "put" && commandAt(\result.commands, numberAt(\result.rowLineStart, r, 0) + c).track && commandAt(\result.commands, numberAt(\result.rowLineStart, r, 0) + c).y === numberAt(\result.layout.rowLine, r, 0) && commandAt(\result.commands, numberAt(\result.rowLineStart, r, 0) + c).x === smaller(numberAt(\result.layout.stationX, numberAt(\result.layout.rowStart, r, 0) + c, 0), numberAt(\result.layout.stationX, numberAt(\result.layout.rowStart, r, 0) + c + 1, 0)) + 1 && commandAt(\result.commands, numberAt(\result.rowLineStart, r, 0) + c).text === segmentText(reachedAt(stations, numberAt(\result.layout.rowStart, r, 0) + c + 1), r % 2 === 1, ascii) && commandAt(\result.commands, numberAt(\result.rowLineStart, r, 0) + c).tones === repeated(reachedAt(stations, numberAt(\result.layout.rowStart, r, 0) + c + 1) ? "d" : "m", commandAt(\result.commands, numberAt(\result.rowLineStart, r, 0) + c).text.length))))
  //@ ensures forall(r: nat, r < \result.layout.rowStart.length && r >= 1 && !\result.layout.narrow ==> (commandAt(\result.commands, numberAt(\result.rowLineStart, r, 0) + (numberAt(\result.layout.rowSize, r, 0) >= 1 ? numberAt(\result.layout.rowSize, r, 0) - 1 : 0)).kind === "put" && commandAt(\result.commands, numberAt(\result.rowLineStart, r, 0) + (numberAt(\result.layout.rowSize, r, 0) >= 1 ? numberAt(\result.layout.rowSize, r, 0) - 1 : 0)).track && commandAt(\result.commands, numberAt(\result.rowLineStart, r, 0) + (numberAt(\result.layout.rowSize, r, 0) >= 1 ? numberAt(\result.layout.rowSize, r, 0) - 1 : 0)).y === numberAt(\result.layout.rowLine, r, 0) && commandAt(\result.commands, numberAt(\result.rowLineStart, r, 0) + (numberAt(\result.layout.rowSize, r, 0) >= 1 ? numberAt(\result.layout.rowSize, r, 0) - 1 : 0)).tones === repeated(reachedAt(stations, numberAt(\result.layout.rowStart, r, 0)) ? "d" : "m", commandAt(\result.commands, numberAt(\result.rowLineStart, r, 0) + (numberAt(\result.layout.rowSize, r, 0) >= 1 ? numberAt(\result.layout.rowSize, r, 0) - 1 : 0)).text.length)))
  //@ ensures forall(r: nat, r + 1 < \result.layout.rowStart.length && !\result.layout.narrow ==> (commandAt(\result.commands, numberAt(\result.rowEnd, r, 0)).kind === "put" && commandAt(\result.commands, numberAt(\result.rowEnd, r, 0)).track && commandAt(\result.commands, numberAt(\result.rowEnd, r, 0)).y === numberAt(\result.layout.rowLine, r, 0) && commandAt(\result.commands, numberAt(\result.rowEnd, r, 0)).tones === repeated(reachedAt(stations, numberAt(\result.layout.rowStart, r + 1, 0)) ? "d" : "m", commandAt(\result.commands, numberAt(\result.rowEnd, r, 0)).text.length)))
```

**Tests**

<details>
<summary>Scenario: the turn into a row the run reached is done down to its last connector</summary>

```gherkin
@unit @passed
Scenario: the turn into a row the run reached is done down to its last connector
  Given a finished run at 60 columns
  When  metroRows draws it
  Then  every line down of each turn is in the done tone
```

</details>

Still open: does this contract survive the fourth review of metro-map.ts, which is in review and may change its contracts? Until someone answers, the plan assumes it stays as written here

</details>

## 21. `/pdd-graph`, `show --format graph`, `watch` → [`metroLayout`](https://github.com/githubnext/pdd-kit/blob/f2c6f4c3c6108fd137136c2a93e606ae44171930/packages/core/src/progress/metro-map.ts#L1330-L1368)

- **Description:** Lays the map out: how many stations a row holds, each station's row, slot and column, and where every move, tag and line goes.

### Formal Spec

<details>
<summary>Formal spec</summary>

[`metro-map.ts:1330-1368`](https://github.com/githubnext/pdd-kit/blob/f2c6f4c3c6108fd137136c2a93e606ae44171930/packages/core/src/progress/metro-map.ts#L1330-L1368)

```typescript
export function metroLayout(stations: MapStation[], moves: MapMove[], tags: MapTag[], width: number): MetroLayout {
  // Note: the moves come in their stations' order, as progressGroups lists them; each row takes the next of them.
  //@ requires forall(k: nat, k + 1 < moves.length ==> moves[k].from <= moves[k + 1].from)
  // Every move leaves a station of the map
  //@ requires forall(k: nat, k < moves.length ==> (moves[k].from >= 0 && moves[k].from < stations.length))
  //@ ensures \result.height >= 0
  // A map narrower than 5 columns puts one station on each row, at column 0
  //@ ensures \result.narrow <==> width < 5
  //@ ensures \result.narrow ==> \result.perRow === 1
  // Reading the rows in snake order visits the stations in milestone order, none dropped or repeated, and each station stands at its column on a row that runs its way
  //@ ensures \result.perRow >= 1 && \result.stationRow.length === stations.length && \result.stationSlot.length === stations.length && \result.stationX.length === stations.length
  //@ ensures stations.length > 0 ==> (\result.stationRow[0] === 0 && \result.stationSlot[0] === 0)
  //@ ensures forall(i: nat, i + 1 < \result.stationRow.length && i + 1 < \result.stationSlot.length ==> ((\result.stationRow[i + 1] === \result.stationRow[i] && \result.stationSlot[i + 1] === \result.stationSlot[i] + 1) || (\result.stationRow[i + 1] === \result.stationRow[i] + 1 && \result.stationSlot[i + 1] === 0)))
  //@ ensures forall(i: nat, i < \result.stationSlot.length ==> (\result.stationSlot[i] >= 0 && \result.stationSlot[i] < \result.perRow))
  //@ ensures forall(i: nat, i + 1 < \result.stationRow.length && i + 1 < \result.stationSlot.length ==> (\result.stationRow[i + 1] === \result.stationRow[i] + 1 ==> \result.stationSlot[i] === \result.perRow - 1))
  //@ ensures forall(i: nat, i < \result.stationX.length && i < \result.stationRow.length && i < \result.stationSlot.length ==> \result.stationX[i] === (\result.narrow ? 0 : (\result.stationRow[i] % 2 === 1 ? 2 + 12 * (\result.perRow - 1 - \result.stationSlot[i]) : 2 + 12 * \result.stationSlot[i])))
  // The largest choice that fits is tried first, 8, 6, 5, 4, 3, 2, never 7: the layout takes the choice its flags pick
  //@ ensures \result.fits.length === 7
  //@ ensures \result.perRow === (\result.narrow ? 1 : stationsPerRow(\result.fits))
  // With more than one station a row, the line turns before the width, past every station's label and every stage tag in both styles
  //@ ensures (!\result.narrow && \result.perRow > 1) ==> \result.turn + 1 <= width
  //@ ensures forall(i: nat, i < stations.length ==> (\result.stationX[i] + larger(1, cut(milestoneShortName(stations[i].milestone), labelRoom(width), false).length) < \result.turn && \result.stationX[i] + larger(1, cut(milestoneShortName(stations[i].milestone), labelRoom(width), true).length) < \result.turn))
  //@ ensures forall(t: nat, t < tags.length ==> (numberAt(\result.stationX, tags[t].station, 0) + tagText(tags[t], labelRoom(width), false).length < \result.turn && numberAt(\result.stationX, tags[t].station, 0) + tagText(tags[t], labelRoom(width), true).length < \result.turn))
  // Every station's column is inside the width
  //@ ensures width >= 1 ==> forall(i: nat, i < \result.stationX.length ==> (\result.stationX[i] >= 0 && \result.stationX[i] < width))
  // Each row has its line inside the map's height, and each station stands in its row's run of stations
  //@ ensures \result.rowLine.length === \result.rowStart.length && \result.rowSize.length === \result.rowStart.length
  //@ ensures forall(q: nat, q < \result.rowLine.length ==> (\result.rowLine[q] >= 0 && \result.rowLine[q] + 2 <= \result.height))
  //@ ensures forall(i: nat, i < stations.length ==> (numberAt(\result.stationRow, i, 0) >= 0 && numberAt(\result.stationRow, i, 0) < \result.rowStart.length && numberAt(\result.rowStart, numberAt(\result.stationRow, i, 0), 0) <= i && i < numberAt(\result.rowStart, numberAt(\result.stationRow, i, 0), 0) + numberAt(\result.rowSize, numberAt(\result.stationRow, i, 0), 0)))
  // A plan with no stations has no lines
  //@ ensures stations.length === 0 ==> \result.height === 0
  // Every station's notes stand on lines of the map
  //@ ensures forall(i: nat, i < stations.length ==> stationLine(\result, i) + 2 + notesUnder(stations[i]) <= \result.height)
  // Each move has its line inside the map and its start: a fold or stub ends before the turn in both styles, and starts at its station when it doesn't cross rows or the map has one station a row
  //@ ensures \result.moveLine.length === moves.length && \result.moveStart.length === moves.length && \result.moveCrosses.length === moves.length
  //@ ensures forall(k: nat, k < moves.length ==> (\result.moveLine[k] >= 0 && \result.moveLine[k] < \result.height && \result.moveCrosses[k] === crossesAt(moves[k], \result.stationRow)))
  //@ ensures forall(k: nat, k < moves.length && crossesAt(moves[k], \result.stationRow) ==> (numberAt(\result.moveStart, k, 0) + cut(moveTextFor(moves[k], moves[k].to >= 0 && moves[k].to < stations.length ? stations[moves[k].to].milestone : noStation, false), stubRoom(width), false).length < \result.turn && numberAt(\result.moveStart, k, 0) + cut(moveTextFor(moves[k], moves[k].to >= 0 && moves[k].to < stations.length ? stations[moves[k].to].milestone : noStation, true), stubRoom(width), true).length < \result.turn))
  //@ ensures forall(k: nat, k < moves.length && (!crossesAt(moves[k], \result.stationRow) || \result.perRow === 1) ==> \result.moveStart[k] === numberAt(\result.stationX, moves[k].from, 0))
  //@ ensures forall(k: nat, k < moves.length ==> \result.moveStart[k] >= numberAt(\result.stationX, moves[k].from, 0))
```

</details>

### Invariants

<details>
<summary>A map narrower than 5 columns puts one station on each row, at column 0</summary>

```mermaid
flowchart LR
  w{"width below 5?"} -- yes --> n["narrow: one station a row, column 0"]
  w -- no --> f["the widest choice that fits"]
```

**Caption:** The layout is narrow exactly when the width is below 5.

**Formal spec**

[`metro-map.ts:1330-1368`](https://github.com/githubnext/pdd-kit/blob/f2c6f4c3c6108fd137136c2a93e606ae44171930/packages/core/src/progress/metro-map.ts#L1330-L1368)

```typescript
export function metroLayout(stations: MapStation[], moves: MapMove[], tags: MapTag[], width: number): MetroLayout {
  // Note: the moves come in their stations' order, as progressGroups lists them; each row takes the next of them.
  //@ requires forall(k: nat, k + 1 < moves.length ==> moves[k].from <= moves[k + 1].from)
  // Every move leaves a station of the map
  //@ requires forall(k: nat, k < moves.length ==> (moves[k].from >= 0 && moves[k].from < stations.length))
  //@ ensures \result.height >= 0
  // A map narrower than 5 columns puts one station on each row, at column 0
  //@ ensures \result.narrow <==> width < 5
  //@ ensures \result.narrow ==> \result.perRow === 1
  //@ ensures \result.perRow >= 1 && \result.stationRow.length === stations.length && \result.stationSlot.length === stations.length && \result.stationX.length === stations.length
  //@ ensures stations.length > 0 ==> (\result.stationRow[0] === 0 && \result.stationSlot[0] === 0)
  //@ ensures forall(i: nat, i + 1 < \result.stationRow.length && i + 1 < \result.stationSlot.length ==> ((\result.stationRow[i + 1] === \result.stationRow[i] && \result.stationSlot[i + 1] === \result.stationSlot[i] + 1) || (\result.stationRow[i + 1] === \result.stationRow[i] + 1 && \result.stationSlot[i + 1] === 0)))
  //@ ensures forall(i: nat, i < \result.stationSlot.length ==> (\result.stationSlot[i] >= 0 && \result.stationSlot[i] < \result.perRow))
  //@ ensures forall(i: nat, i + 1 < \result.stationRow.length && i + 1 < \result.stationSlot.length ==> (\result.stationRow[i + 1] === \result.stationRow[i] + 1 ==> \result.stationSlot[i] === \result.perRow - 1))
  //@ ensures forall(i: nat, i < \result.stationX.length && i < \result.stationRow.length && i < \result.stationSlot.length ==> \result.stationX[i] === (\result.narrow ? 0 : (\result.stationRow[i] % 2 === 1 ? 2 + 12 * (\result.perRow - 1 - \result.stationSlot[i]) : 2 + 12 * \result.stationSlot[i])))
  //@ ensures \result.fits.length === 7
  //@ ensures \result.perRow === (\result.narrow ? 1 : stationsPerRow(\result.fits))
  //@ ensures (!\result.narrow && \result.perRow > 1) ==> \result.turn + 1 <= width
  //@ ensures forall(i: nat, i < stations.length ==> (\result.stationX[i] + larger(1, cut(milestoneShortName(stations[i].milestone), labelRoom(width), false).length) < \result.turn && \result.stationX[i] + larger(1, cut(milestoneShortName(stations[i].milestone), labelRoom(width), true).length) < \result.turn))
  //@ ensures forall(t: nat, t < tags.length ==> (numberAt(\result.stationX, tags[t].station, 0) + tagText(tags[t], labelRoom(width), false).length < \result.turn && numberAt(\result.stationX, tags[t].station, 0) + tagText(tags[t], labelRoom(width), true).length < \result.turn))
  //@ ensures width >= 1 ==> forall(i: nat, i < \result.stationX.length ==> (\result.stationX[i] >= 0 && \result.stationX[i] < width))
  //@ ensures \result.rowLine.length === \result.rowStart.length && \result.rowSize.length === \result.rowStart.length
  //@ ensures forall(q: nat, q < \result.rowLine.length ==> (\result.rowLine[q] >= 0 && \result.rowLine[q] + 2 <= \result.height))
  //@ ensures forall(i: nat, i < stations.length ==> (numberAt(\result.stationRow, i, 0) >= 0 && numberAt(\result.stationRow, i, 0) < \result.rowStart.length && numberAt(\result.rowStart, numberAt(\result.stationRow, i, 0), 0) <= i && i < numberAt(\result.rowStart, numberAt(\result.stationRow, i, 0), 0) + numberAt(\result.rowSize, numberAt(\result.stationRow, i, 0), 0)))
  //@ ensures stations.length === 0 ==> \result.height === 0
  //@ ensures forall(i: nat, i < stations.length ==> stationLine(\result, i) + 2 + notesUnder(stations[i]) <= \result.height)
  //@ ensures \result.moveLine.length === moves.length && \result.moveStart.length === moves.length && \result.moveCrosses.length === moves.length
  //@ ensures forall(k: nat, k < moves.length ==> (\result.moveLine[k] >= 0 && \result.moveLine[k] < \result.height && \result.moveCrosses[k] === crossesAt(moves[k], \result.stationRow)))
  //@ ensures forall(k: nat, k < moves.length && crossesAt(moves[k], \result.stationRow) ==> (numberAt(\result.moveStart, k, 0) + cut(moveTextFor(moves[k], moves[k].to >= 0 && moves[k].to < stations.length ? stations[moves[k].to].milestone : noStation, false), stubRoom(width), false).length < \result.turn && numberAt(\result.moveStart, k, 0) + cut(moveTextFor(moves[k], moves[k].to >= 0 && moves[k].to < stations.length ? stations[moves[k].to].milestone : noStation, true), stubRoom(width), true).length < \result.turn))
  //@ ensures forall(k: nat, k < moves.length && (!crossesAt(moves[k], \result.stationRow) || \result.perRow === 1) ==> \result.moveStart[k] === numberAt(\result.stationX, moves[k].from, 0))
  //@ ensures forall(k: nat, k < moves.length ==> \result.moveStart[k] >= numberAt(\result.stationX, moves[k].from, 0))
```

**Tests**

<details>
<summary>Scenario: at 4 columns each station has its own row</summary>

```gherkin
@test @proved @spotNarrowOneARow
Scenario: at 4 columns each station has its own row
  Given two stations with no label, at 4 columns
  When  metroLayout lays them out
  Then  it puts 1 station a row
```

</details>

<details>
<summary>Scenario: a narrow map never fits eight a row</summary>

```gherkin
@test @refuted @refuteNarrowOneARow
Scenario: a narrow map never fits eight a row
  Given two stations at 4 columns
  When  a test claims it puts 8 a row
  Then  LemmaScript refuses that claim
```

</details>

Still open: does this contract survive the fourth review of metro-map.ts, which is in review and may change its contracts? Until someone answers, the plan assumes it stays as written here

</details>

<details>
<summary>Reading the rows in snake order visits the stations in milestone order, none dropped or repeated, and each station stands at its column on a row that runs its way</summary>

```mermaid
flowchart LR
  s0["slot 0, row 0"] --> s1["slot 1, row 0"] --> s2["slot 2, row 0"] --> t0["slot 0, row 1"]
```

**Caption:** Each next station takes the next slot of its row, or slot 0 of the next row once the row is full. Even rows run left to right from column 2, odd rows right to left, 12 columns apart.

**Formal spec**

[`metro-map.ts:1330-1368`](https://github.com/githubnext/pdd-kit/blob/f2c6f4c3c6108fd137136c2a93e606ae44171930/packages/core/src/progress/metro-map.ts#L1330-L1368)

```typescript
export function metroLayout(stations: MapStation[], moves: MapMove[], tags: MapTag[], width: number): MetroLayout {
  // Note: the moves come in their stations' order, as progressGroups lists them; each row takes the next of them.
  //@ requires forall(k: nat, k + 1 < moves.length ==> moves[k].from <= moves[k + 1].from)
  // Every move leaves a station of the map
  //@ requires forall(k: nat, k < moves.length ==> (moves[k].from >= 0 && moves[k].from < stations.length))
  //@ ensures \result.height >= 0
  //@ ensures \result.narrow <==> width < 5
  //@ ensures \result.narrow ==> \result.perRow === 1
  // Reading the rows in snake order visits the stations in milestone order, none dropped or repeated, and each station stands at its column on a row that runs its way
  //@ ensures \result.perRow >= 1 && \result.stationRow.length === stations.length && \result.stationSlot.length === stations.length && \result.stationX.length === stations.length
  //@ ensures stations.length > 0 ==> (\result.stationRow[0] === 0 && \result.stationSlot[0] === 0)
  //@ ensures forall(i: nat, i + 1 < \result.stationRow.length && i + 1 < \result.stationSlot.length ==> ((\result.stationRow[i + 1] === \result.stationRow[i] && \result.stationSlot[i + 1] === \result.stationSlot[i] + 1) || (\result.stationRow[i + 1] === \result.stationRow[i] + 1 && \result.stationSlot[i + 1] === 0)))
  //@ ensures forall(i: nat, i < \result.stationSlot.length ==> (\result.stationSlot[i] >= 0 && \result.stationSlot[i] < \result.perRow))
  //@ ensures forall(i: nat, i + 1 < \result.stationRow.length && i + 1 < \result.stationSlot.length ==> (\result.stationRow[i + 1] === \result.stationRow[i] + 1 ==> \result.stationSlot[i] === \result.perRow - 1))
  //@ ensures forall(i: nat, i < \result.stationX.length && i < \result.stationRow.length && i < \result.stationSlot.length ==> \result.stationX[i] === (\result.narrow ? 0 : (\result.stationRow[i] % 2 === 1 ? 2 + 12 * (\result.perRow - 1 - \result.stationSlot[i]) : 2 + 12 * \result.stationSlot[i])))
  //@ ensures \result.fits.length === 7
  //@ ensures \result.perRow === (\result.narrow ? 1 : stationsPerRow(\result.fits))
  //@ ensures (!\result.narrow && \result.perRow > 1) ==> \result.turn + 1 <= width
  //@ ensures forall(i: nat, i < stations.length ==> (\result.stationX[i] + larger(1, cut(milestoneShortName(stations[i].milestone), labelRoom(width), false).length) < \result.turn && \result.stationX[i] + larger(1, cut(milestoneShortName(stations[i].milestone), labelRoom(width), true).length) < \result.turn))
  //@ ensures forall(t: nat, t < tags.length ==> (numberAt(\result.stationX, tags[t].station, 0) + tagText(tags[t], labelRoom(width), false).length < \result.turn && numberAt(\result.stationX, tags[t].station, 0) + tagText(tags[t], labelRoom(width), true).length < \result.turn))
  //@ ensures width >= 1 ==> forall(i: nat, i < \result.stationX.length ==> (\result.stationX[i] >= 0 && \result.stationX[i] < width))
  //@ ensures \result.rowLine.length === \result.rowStart.length && \result.rowSize.length === \result.rowStart.length
  //@ ensures forall(q: nat, q < \result.rowLine.length ==> (\result.rowLine[q] >= 0 && \result.rowLine[q] + 2 <= \result.height))
  //@ ensures forall(i: nat, i < stations.length ==> (numberAt(\result.stationRow, i, 0) >= 0 && numberAt(\result.stationRow, i, 0) < \result.rowStart.length && numberAt(\result.rowStart, numberAt(\result.stationRow, i, 0), 0) <= i && i < numberAt(\result.rowStart, numberAt(\result.stationRow, i, 0), 0) + numberAt(\result.rowSize, numberAt(\result.stationRow, i, 0), 0)))
  //@ ensures stations.length === 0 ==> \result.height === 0
  //@ ensures forall(i: nat, i < stations.length ==> stationLine(\result, i) + 2 + notesUnder(stations[i]) <= \result.height)
  //@ ensures \result.moveLine.length === moves.length && \result.moveStart.length === moves.length && \result.moveCrosses.length === moves.length
  //@ ensures forall(k: nat, k < moves.length ==> (\result.moveLine[k] >= 0 && \result.moveLine[k] < \result.height && \result.moveCrosses[k] === crossesAt(moves[k], \result.stationRow)))
  //@ ensures forall(k: nat, k < moves.length && crossesAt(moves[k], \result.stationRow) ==> (numberAt(\result.moveStart, k, 0) + cut(moveTextFor(moves[k], moves[k].to >= 0 && moves[k].to < stations.length ? stations[moves[k].to].milestone : noStation, false), stubRoom(width), false).length < \result.turn && numberAt(\result.moveStart, k, 0) + cut(moveTextFor(moves[k], moves[k].to >= 0 && moves[k].to < stations.length ? stations[moves[k].to].milestone : noStation, true), stubRoom(width), true).length < \result.turn))
  //@ ensures forall(k: nat, k < moves.length && (!crossesAt(moves[k], \result.stationRow) || \result.perRow === 1) ==> \result.moveStart[k] === numberAt(\result.stationX, moves[k].from, 0))
  //@ ensures forall(k: nat, k < moves.length ==> \result.moveStart[k] >= numberAt(\result.stationX, moves[k].from, 0))
```

[`metro-map.ts:746-755`](https://github.com/githubnext/pdd-kit/blob/f2c6f4c3c6108fd137136c2a93e606ae44171930/packages/core/src/progress/metro-map.ts#L746-L755)

```typescript
export function placeSnake(count: number, perRow: number): SnakePlaces {
  //@ requires count >= 0 && perRow >= 1
  //@ type slot nat
  //@ ensures \result.rows.length === count && \result.slots.length === count
  //@ ensures count > 0 ==> (\result.rows[0] === 0 && \result.slots[0] === 0)
  //@ ensures forall(i: nat, i + 1 < \result.rows.length && i + 1 < \result.slots.length ==> ((\result.rows[i + 1] === \result.rows[i] && \result.slots[i + 1] === \result.slots[i] + 1) || (\result.rows[i + 1] === \result.rows[i] + 1 && \result.slots[i + 1] === 0)))
  //@ ensures forall(i: nat, i < \result.slots.length ==> (\result.slots[i] >= 0 && \result.slots[i] < perRow))
  //@ ensures forall(i: nat, i < \result.rows.length ==> \result.rows[i] >= 0)
  //@ ensures forall(i: nat, i + 1 < \result.rows.length && i + 1 < \result.slots.length ==> (\result.rows[i + 1] === \result.rows[i] + 1 ==> \result.slots[i] === perRow - 1))
```

[`metro-map.ts:797-803`](https://github.com/githubnext/pdd-kit/blob/f2c6f4c3c6108fd137136c2a93e606ae44171930/packages/core/src/progress/metro-map.ts#L797-L803)

```typescript
export function stationColumns(rows: number[], slots: number[], perRow: number, narrow: boolean): number[] {
  //@ requires rows.length === slots.length
  //@ requires forall(i: nat, i < rows.length ==> rows[i] >= 0)
  //@ type i nat
  //@ ensures \result.length === rows.length
  //@ ensures forall(i: nat, i < \result.length && i < rows.length && i < slots.length ==> \result[i] === (narrow ? 0 : (rows[i] % 2 === 1 ? 2 + 12 * (perRow - 1 - slots[i]) : 2 + 12 * slots[i])))
```

**Tests**

<details>
<summary>Scenario: a plan with one station lays it out alone, first slot, first row</summary>

```gherkin
@test @proved @spotLoneStationLayout
Scenario: a plan with one station lays it out alone, first slot, first row
  Given intent alone, now and selected, at 40 columns
  When  metroLayout lays it out
  Then  its row and slot are 0
```

</details>

<details>
<summary>Scenario: one station is never misplaced</summary>

```gherkin
@test @refuted @refuteLoneStationLayout
Scenario: one station is never misplaced
  Given intent alone at 40 columns
  When  a test claims the check returns 0
  Then  LemmaScript refuses that claim
```

</details>

<details>
<summary>Scenario: a plan with no stations still lays out at least one station a row</summary>

```gherkin
@test @proved @spotEmptyLayout
Scenario: a plan with no stations still lays out at least one station a row
  Given no station, at 40 columns
  When  metroLayout lays it out
  Then  it has at least 1 station a row and no station row
```

</details>

<details>
<summary>Scenario: a layout never has no station a row</summary>

```gherkin
@test @refuted @refuteEmptyLayout
Scenario: a layout never has no station a row
  Given no station, at 40 columns
  When  a test claims the check returns 0
  Then  LemmaScript refuses that claim
```

</details>

<details>
<summary>Scenario: with three stations a row, the fourth of five starts the second row</summary>

```gherkin
@test @proved @spotFourthStationWraps
Scenario: with three stations a row, the fourth of five starts the second row
  Given 5 stations, 3 a row
  When  placeSnake places them
  Then  the fourth is on row 1
```

</details>

<details>
<summary>Scenario: the fourth station never stays on the first row</summary>

```gherkin
@test @refuted @refuteFourthStationWraps
Scenario: the fourth station never stays on the first row
  Given 5 stations, 3 a row
  When  a test claims it is on row 0
  Then  LemmaScript refuses that claim
```

</details>

<details>
<summary>Scenario: with three stations a row, the fifth of five stands in the second slot of the second row</summary>

```gherkin
@test @proved @spotFifthStationSlot
Scenario: with three stations a row, the fifth of five stands in the second slot of the second row
  Given 5 stations, 3 a row
  When  placeSnake places them
  Then  the fifth is in slot 1
```

</details>

<details>
<summary>Scenario: the fifth station never starts its row</summary>

```gherkin
@test @refuted @refuteFifthStationSlot
Scenario: the fifth station never starts its row
  Given 5 stations, 3 a row
  When  a test claims it is in slot 0
  Then  LemmaScript refuses that claim
```

</details>

<details>
<summary>Scenario: the first station of a right-to-left row stands at its right end</summary>

```gherkin
@test @proved @spotLeftwardRowStartsRight
Scenario: the first station of a right-to-left row stands at its right end
  Given rows 0, 0, 0, 1 and slots 0, 1, 2, 0, three a row, not narrow
  When  stationColumns places them
  Then  the fourth stands at column 26
```

</details>

<details>
<summary>Scenario: a leftward row never starts at the left</summary>

```gherkin
@test @refuted @refuteLeftwardRowStartsRight
Scenario: a leftward row never starts at the left
  Given the same rows and slots
  When  a test claims the fourth stands at column 2
  Then  LemmaScript refuses that claim
```

</details>

<details>
<summary>Scenario: on a narrow map every station stands at column 0</summary>

```gherkin
@test @proved @spotNarrowColumn
Scenario: on a narrow map every station stands at column 0
  Given rows 0 and 1, slots 0 and 0, one a row, narrow
  When  stationColumns places them
  Then  the second stands at column 0
```

</details>

<details>
<summary>Scenario: a narrow map never keeps the columns</summary>

```gherkin
@test @refuted @refuteNarrowColumn
Scenario: a narrow map never keeps the columns
  Given the same narrow map
  When  a test claims the second stands at column 14
  Then  LemmaScript refuses that claim
```

</details>

Still open: does this contract survive the fourth review of metro-map.ts, which is in review and may change its contracts? Until someone answers, the plan assumes it stays as written here

</details>

<details>
<summary>The largest choice that fits is tried first, 8, 6, 5, 4, 3, 2, never 7: the layout takes the choice its flags pick</summary>

```mermaid
flowchart LR
  f["7 fit flags, one per choice"] --> p["stations a row: the choice the flags pick"]
```

**Caption:** The layout keeps the seven fit flags and takes the choice they pick. The proof shows that a set flag means its choice fits. That the largest fitting choice is the one taken is tested, not proven.

**Formal spec**

[`metro-map.ts:1330-1368`](https://github.com/githubnext/pdd-kit/blob/f2c6f4c3c6108fd137136c2a93e606ae44171930/packages/core/src/progress/metro-map.ts#L1330-L1368)

```typescript
export function metroLayout(stations: MapStation[], moves: MapMove[], tags: MapTag[], width: number): MetroLayout {
  // Note: the moves come in their stations' order, as progressGroups lists them; each row takes the next of them.
  //@ requires forall(k: nat, k + 1 < moves.length ==> moves[k].from <= moves[k + 1].from)
  // Every move leaves a station of the map
  //@ requires forall(k: nat, k < moves.length ==> (moves[k].from >= 0 && moves[k].from < stations.length))
  //@ ensures \result.height >= 0
  //@ ensures \result.narrow <==> width < 5
  //@ ensures \result.narrow ==> \result.perRow === 1
  //@ ensures \result.perRow >= 1 && \result.stationRow.length === stations.length && \result.stationSlot.length === stations.length && \result.stationX.length === stations.length
  //@ ensures stations.length > 0 ==> (\result.stationRow[0] === 0 && \result.stationSlot[0] === 0)
  //@ ensures forall(i: nat, i + 1 < \result.stationRow.length && i + 1 < \result.stationSlot.length ==> ((\result.stationRow[i + 1] === \result.stationRow[i] && \result.stationSlot[i + 1] === \result.stationSlot[i] + 1) || (\result.stationRow[i + 1] === \result.stationRow[i] + 1 && \result.stationSlot[i + 1] === 0)))
  //@ ensures forall(i: nat, i < \result.stationSlot.length ==> (\result.stationSlot[i] >= 0 && \result.stationSlot[i] < \result.perRow))
  //@ ensures forall(i: nat, i + 1 < \result.stationRow.length && i + 1 < \result.stationSlot.length ==> (\result.stationRow[i + 1] === \result.stationRow[i] + 1 ==> \result.stationSlot[i] === \result.perRow - 1))
  //@ ensures forall(i: nat, i < \result.stationX.length && i < \result.stationRow.length && i < \result.stationSlot.length ==> \result.stationX[i] === (\result.narrow ? 0 : (\result.stationRow[i] % 2 === 1 ? 2 + 12 * (\result.perRow - 1 - \result.stationSlot[i]) : 2 + 12 * \result.stationSlot[i])))
  // The largest choice that fits is tried first, 8, 6, 5, 4, 3, 2, never 7: the layout takes the choice its flags pick
  //@ ensures \result.fits.length === 7
  //@ ensures \result.perRow === (\result.narrow ? 1 : stationsPerRow(\result.fits))
  //@ ensures (!\result.narrow && \result.perRow > 1) ==> \result.turn + 1 <= width
  //@ ensures forall(i: nat, i < stations.length ==> (\result.stationX[i] + larger(1, cut(milestoneShortName(stations[i].milestone), labelRoom(width), false).length) < \result.turn && \result.stationX[i] + larger(1, cut(milestoneShortName(stations[i].milestone), labelRoom(width), true).length) < \result.turn))
  //@ ensures forall(t: nat, t < tags.length ==> (numberAt(\result.stationX, tags[t].station, 0) + tagText(tags[t], labelRoom(width), false).length < \result.turn && numberAt(\result.stationX, tags[t].station, 0) + tagText(tags[t], labelRoom(width), true).length < \result.turn))
  //@ ensures width >= 1 ==> forall(i: nat, i < \result.stationX.length ==> (\result.stationX[i] >= 0 && \result.stationX[i] < width))
  //@ ensures \result.rowLine.length === \result.rowStart.length && \result.rowSize.length === \result.rowStart.length
  //@ ensures forall(q: nat, q < \result.rowLine.length ==> (\result.rowLine[q] >= 0 && \result.rowLine[q] + 2 <= \result.height))
  //@ ensures forall(i: nat, i < stations.length ==> (numberAt(\result.stationRow, i, 0) >= 0 && numberAt(\result.stationRow, i, 0) < \result.rowStart.length && numberAt(\result.rowStart, numberAt(\result.stationRow, i, 0), 0) <= i && i < numberAt(\result.rowStart, numberAt(\result.stationRow, i, 0), 0) + numberAt(\result.rowSize, numberAt(\result.stationRow, i, 0), 0)))
  //@ ensures stations.length === 0 ==> \result.height === 0
  //@ ensures forall(i: nat, i < stations.length ==> stationLine(\result, i) + 2 + notesUnder(stations[i]) <= \result.height)
  //@ ensures \result.moveLine.length === moves.length && \result.moveStart.length === moves.length && \result.moveCrosses.length === moves.length
  //@ ensures forall(k: nat, k < moves.length ==> (\result.moveLine[k] >= 0 && \result.moveLine[k] < \result.height && \result.moveCrosses[k] === crossesAt(moves[k], \result.stationRow)))
  //@ ensures forall(k: nat, k < moves.length && crossesAt(moves[k], \result.stationRow) ==> (numberAt(\result.moveStart, k, 0) + cut(moveTextFor(moves[k], moves[k].to >= 0 && moves[k].to < stations.length ? stations[moves[k].to].milestone : noStation, false), stubRoom(width), false).length < \result.turn && numberAt(\result.moveStart, k, 0) + cut(moveTextFor(moves[k], moves[k].to >= 0 && moves[k].to < stations.length ? stations[moves[k].to].milestone : noStation, true), stubRoom(width), true).length < \result.turn))
  //@ ensures forall(k: nat, k < moves.length && (!crossesAt(moves[k], \result.stationRow) || \result.perRow === 1) ==> \result.moveStart[k] === numberAt(\result.stationX, moves[k].from, 0))
  //@ ensures forall(k: nat, k < moves.length ==> \result.moveStart[k] >= numberAt(\result.stationX, moves[k].from, 0))
```

**Tests**

<details>
<summary>Scenario: the layout takes the most stations a row whose texts fit, at every width from 1 to 200</summary>

```gherkin
@unit @passed
Scenario: the layout takes the most stations a row whose texts fit, at every width from 1 to 200
  Given six fixture records: states A and B, a fold, many reviews, the Ship return and mixed moves
  When  metroLayout lays each out at every width from 1 to 200
  Then  every larger choice's turn would pass the width
```

</details>

Still open: the proof covers one direction only: the choice taken fits. Should it also prove that the largest fitting choice is taken? Until someone answers, the plan assumes the test stands in for that direction, as you chose

Still open: does this contract survive the fourth review of metro-map.ts, which is in review and may change its contracts? Until someone answers, the plan assumes it stays as written here

</details>

<details>
<summary>With more than one station a row, the line turns before the width, past every station's label and every stage tag in both styles</summary>

```mermaid
flowchart LR
  t["every label and tag, both styles"] --> turn["the turn"] --> w["one column inside the width"]
```

**Caption:** The turn stands past every text of the map, in Unicode and in ASCII, and inside the width.

**Formal spec**

[`metro-map.ts:1330-1368`](https://github.com/githubnext/pdd-kit/blob/f2c6f4c3c6108fd137136c2a93e606ae44171930/packages/core/src/progress/metro-map.ts#L1330-L1368)

```typescript
export function metroLayout(stations: MapStation[], moves: MapMove[], tags: MapTag[], width: number): MetroLayout {
  // Note: the moves come in their stations' order, as progressGroups lists them; each row takes the next of them.
  //@ requires forall(k: nat, k + 1 < moves.length ==> moves[k].from <= moves[k + 1].from)
  // Every move leaves a station of the map
  //@ requires forall(k: nat, k < moves.length ==> (moves[k].from >= 0 && moves[k].from < stations.length))
  //@ ensures \result.height >= 0
  //@ ensures \result.narrow <==> width < 5
  //@ ensures \result.narrow ==> \result.perRow === 1
  //@ ensures \result.perRow >= 1 && \result.stationRow.length === stations.length && \result.stationSlot.length === stations.length && \result.stationX.length === stations.length
  //@ ensures stations.length > 0 ==> (\result.stationRow[0] === 0 && \result.stationSlot[0] === 0)
  //@ ensures forall(i: nat, i + 1 < \result.stationRow.length && i + 1 < \result.stationSlot.length ==> ((\result.stationRow[i + 1] === \result.stationRow[i] && \result.stationSlot[i + 1] === \result.stationSlot[i] + 1) || (\result.stationRow[i + 1] === \result.stationRow[i] + 1 && \result.stationSlot[i + 1] === 0)))
  //@ ensures forall(i: nat, i < \result.stationSlot.length ==> (\result.stationSlot[i] >= 0 && \result.stationSlot[i] < \result.perRow))
  //@ ensures forall(i: nat, i + 1 < \result.stationRow.length && i + 1 < \result.stationSlot.length ==> (\result.stationRow[i + 1] === \result.stationRow[i] + 1 ==> \result.stationSlot[i] === \result.perRow - 1))
  //@ ensures forall(i: nat, i < \result.stationX.length && i < \result.stationRow.length && i < \result.stationSlot.length ==> \result.stationX[i] === (\result.narrow ? 0 : (\result.stationRow[i] % 2 === 1 ? 2 + 12 * (\result.perRow - 1 - \result.stationSlot[i]) : 2 + 12 * \result.stationSlot[i])))
  //@ ensures \result.fits.length === 7
  //@ ensures \result.perRow === (\result.narrow ? 1 : stationsPerRow(\result.fits))
  // With more than one station a row, the line turns before the width, past every station's label and every stage tag in both styles
  //@ ensures (!\result.narrow && \result.perRow > 1) ==> \result.turn + 1 <= width
  //@ ensures forall(i: nat, i < stations.length ==> (\result.stationX[i] + larger(1, cut(milestoneShortName(stations[i].milestone), labelRoom(width), false).length) < \result.turn && \result.stationX[i] + larger(1, cut(milestoneShortName(stations[i].milestone), labelRoom(width), true).length) < \result.turn))
  //@ ensures forall(t: nat, t < tags.length ==> (numberAt(\result.stationX, tags[t].station, 0) + tagText(tags[t], labelRoom(width), false).length < \result.turn && numberAt(\result.stationX, tags[t].station, 0) + tagText(tags[t], labelRoom(width), true).length < \result.turn))
  //@ ensures width >= 1 ==> forall(i: nat, i < \result.stationX.length ==> (\result.stationX[i] >= 0 && \result.stationX[i] < width))
  //@ ensures \result.rowLine.length === \result.rowStart.length && \result.rowSize.length === \result.rowStart.length
  //@ ensures forall(q: nat, q < \result.rowLine.length ==> (\result.rowLine[q] >= 0 && \result.rowLine[q] + 2 <= \result.height))
  //@ ensures forall(i: nat, i < stations.length ==> (numberAt(\result.stationRow, i, 0) >= 0 && numberAt(\result.stationRow, i, 0) < \result.rowStart.length && numberAt(\result.rowStart, numberAt(\result.stationRow, i, 0), 0) <= i && i < numberAt(\result.rowStart, numberAt(\result.stationRow, i, 0), 0) + numberAt(\result.rowSize, numberAt(\result.stationRow, i, 0), 0)))
  //@ ensures stations.length === 0 ==> \result.height === 0
  //@ ensures forall(i: nat, i < stations.length ==> stationLine(\result, i) + 2 + notesUnder(stations[i]) <= \result.height)
  //@ ensures \result.moveLine.length === moves.length && \result.moveStart.length === moves.length && \result.moveCrosses.length === moves.length
  //@ ensures forall(k: nat, k < moves.length ==> (\result.moveLine[k] >= 0 && \result.moveLine[k] < \result.height && \result.moveCrosses[k] === crossesAt(moves[k], \result.stationRow)))
  //@ ensures forall(k: nat, k < moves.length && crossesAt(moves[k], \result.stationRow) ==> (numberAt(\result.moveStart, k, 0) + cut(moveTextFor(moves[k], moves[k].to >= 0 && moves[k].to < stations.length ? stations[moves[k].to].milestone : noStation, false), stubRoom(width), false).length < \result.turn && numberAt(\result.moveStart, k, 0) + cut(moveTextFor(moves[k], moves[k].to >= 0 && moves[k].to < stations.length ? stations[moves[k].to].milestone : noStation, true), stubRoom(width), true).length < \result.turn))
  //@ ensures forall(k: nat, k < moves.length && (!crossesAt(moves[k], \result.stationRow) || \result.perRow === 1) ==> \result.moveStart[k] === numberAt(\result.stationX, moves[k].from, 0))
  //@ ensures forall(k: nat, k < moves.length ==> \result.moveStart[k] >= numberAt(\result.stationX, moves[k].from, 0))
```

**Tests**

<details>
<summary>Scenario: at 84 columns the line turns down at the right edge and the next row runs right to left</summary>

```gherkin
@unit @passed
Scenario: at 84 columns the line turns down at the right edge and the next row runs right to left
  Given a full run
  When  metroRows draws it at 84 columns
  Then  the line turns at the right edge
```

</details>

Still open: does this contract survive the fourth review of metro-map.ts, which is in review and may change its contracts? Until someone answers, the plan assumes it stays as written here

</details>

<details>
<summary>Every station's column is inside the width</summary>

```mermaid
flowchart LR
  x["each station's column"] --> r["0 up to the width"]
```

**Caption:** From a width of 1, every station stands in a column the map shows.

**Formal spec**

[`metro-map.ts:1330-1368`](https://github.com/githubnext/pdd-kit/blob/f2c6f4c3c6108fd137136c2a93e606ae44171930/packages/core/src/progress/metro-map.ts#L1330-L1368)

```typescript
export function metroLayout(stations: MapStation[], moves: MapMove[], tags: MapTag[], width: number): MetroLayout {
  // Note: the moves come in their stations' order, as progressGroups lists them; each row takes the next of them.
  //@ requires forall(k: nat, k + 1 < moves.length ==> moves[k].from <= moves[k + 1].from)
  // Every move leaves a station of the map
  //@ requires forall(k: nat, k < moves.length ==> (moves[k].from >= 0 && moves[k].from < stations.length))
  //@ ensures \result.height >= 0
  //@ ensures \result.narrow <==> width < 5
  //@ ensures \result.narrow ==> \result.perRow === 1
  //@ ensures \result.perRow >= 1 && \result.stationRow.length === stations.length && \result.stationSlot.length === stations.length && \result.stationX.length === stations.length
  //@ ensures stations.length > 0 ==> (\result.stationRow[0] === 0 && \result.stationSlot[0] === 0)
  //@ ensures forall(i: nat, i + 1 < \result.stationRow.length && i + 1 < \result.stationSlot.length ==> ((\result.stationRow[i + 1] === \result.stationRow[i] && \result.stationSlot[i + 1] === \result.stationSlot[i] + 1) || (\result.stationRow[i + 1] === \result.stationRow[i] + 1 && \result.stationSlot[i + 1] === 0)))
  //@ ensures forall(i: nat, i < \result.stationSlot.length ==> (\result.stationSlot[i] >= 0 && \result.stationSlot[i] < \result.perRow))
  //@ ensures forall(i: nat, i + 1 < \result.stationRow.length && i + 1 < \result.stationSlot.length ==> (\result.stationRow[i + 1] === \result.stationRow[i] + 1 ==> \result.stationSlot[i] === \result.perRow - 1))
  //@ ensures forall(i: nat, i < \result.stationX.length && i < \result.stationRow.length && i < \result.stationSlot.length ==> \result.stationX[i] === (\result.narrow ? 0 : (\result.stationRow[i] % 2 === 1 ? 2 + 12 * (\result.perRow - 1 - \result.stationSlot[i]) : 2 + 12 * \result.stationSlot[i])))
  //@ ensures \result.fits.length === 7
  //@ ensures \result.perRow === (\result.narrow ? 1 : stationsPerRow(\result.fits))
  //@ ensures (!\result.narrow && \result.perRow > 1) ==> \result.turn + 1 <= width
  //@ ensures forall(i: nat, i < stations.length ==> (\result.stationX[i] + larger(1, cut(milestoneShortName(stations[i].milestone), labelRoom(width), false).length) < \result.turn && \result.stationX[i] + larger(1, cut(milestoneShortName(stations[i].milestone), labelRoom(width), true).length) < \result.turn))
  //@ ensures forall(t: nat, t < tags.length ==> (numberAt(\result.stationX, tags[t].station, 0) + tagText(tags[t], labelRoom(width), false).length < \result.turn && numberAt(\result.stationX, tags[t].station, 0) + tagText(tags[t], labelRoom(width), true).length < \result.turn))
  // Every station's column is inside the width
  //@ ensures width >= 1 ==> forall(i: nat, i < \result.stationX.length ==> (\result.stationX[i] >= 0 && \result.stationX[i] < width))
  //@ ensures \result.rowLine.length === \result.rowStart.length && \result.rowSize.length === \result.rowStart.length
  //@ ensures forall(q: nat, q < \result.rowLine.length ==> (\result.rowLine[q] >= 0 && \result.rowLine[q] + 2 <= \result.height))
  //@ ensures forall(i: nat, i < stations.length ==> (numberAt(\result.stationRow, i, 0) >= 0 && numberAt(\result.stationRow, i, 0) < \result.rowStart.length && numberAt(\result.rowStart, numberAt(\result.stationRow, i, 0), 0) <= i && i < numberAt(\result.rowStart, numberAt(\result.stationRow, i, 0), 0) + numberAt(\result.rowSize, numberAt(\result.stationRow, i, 0), 0)))
  //@ ensures stations.length === 0 ==> \result.height === 0
  //@ ensures forall(i: nat, i < stations.length ==> stationLine(\result, i) + 2 + notesUnder(stations[i]) <= \result.height)
  //@ ensures \result.moveLine.length === moves.length && \result.moveStart.length === moves.length && \result.moveCrosses.length === moves.length
  //@ ensures forall(k: nat, k < moves.length ==> (\result.moveLine[k] >= 0 && \result.moveLine[k] < \result.height && \result.moveCrosses[k] === crossesAt(moves[k], \result.stationRow)))
  //@ ensures forall(k: nat, k < moves.length && crossesAt(moves[k], \result.stationRow) ==> (numberAt(\result.moveStart, k, 0) + cut(moveTextFor(moves[k], moves[k].to >= 0 && moves[k].to < stations.length ? stations[moves[k].to].milestone : noStation, false), stubRoom(width), false).length < \result.turn && numberAt(\result.moveStart, k, 0) + cut(moveTextFor(moves[k], moves[k].to >= 0 && moves[k].to < stations.length ? stations[moves[k].to].milestone : noStation, true), stubRoom(width), true).length < \result.turn))
  //@ ensures forall(k: nat, k < moves.length && (!crossesAt(moves[k], \result.stationRow) || \result.perRow === 1) ==> \result.moveStart[k] === numberAt(\result.stationX, moves[k].from, 0))
  //@ ensures forall(k: nat, k < moves.length ==> \result.moveStart[k] >= numberAt(\result.stationX, moves[k].from, 0))
```

**Tests**

<details>
<summary>Scenario: at the narrowest widths every station keeps its mark in a column the width shows</summary>

```gherkin
@unit @passed
Scenario: at the narrowest widths every station keeps its mark in a column the width shows
  Given the fixture runs at widths 1 to 4
  When  metroRows draws them
  Then  every station's mark shows
```

</details>

Still open: does this contract survive the fourth review of metro-map.ts, which is in review and may change its contracts? Until someone answers, the plan assumes it stays as written here

</details>

<details>
<summary>Each row has its line inside the map's height, and each station stands in its row's run of stations</summary>

```mermaid
flowchart LR
  r["row q"] --> l["its line, with two rows under it inside the height"]
  r --> s["its stations, from rowStart for rowSize"]
```

**Caption:** Each row's line and the rows under it fit the map, and each station belongs to its own row's run.

**Formal spec**

[`metro-map.ts:1330-1368`](https://github.com/githubnext/pdd-kit/blob/f2c6f4c3c6108fd137136c2a93e606ae44171930/packages/core/src/progress/metro-map.ts#L1330-L1368)

```typescript
export function metroLayout(stations: MapStation[], moves: MapMove[], tags: MapTag[], width: number): MetroLayout {
  // Note: the moves come in their stations' order, as progressGroups lists them; each row takes the next of them.
  //@ requires forall(k: nat, k + 1 < moves.length ==> moves[k].from <= moves[k + 1].from)
  // Every move leaves a station of the map
  //@ requires forall(k: nat, k < moves.length ==> (moves[k].from >= 0 && moves[k].from < stations.length))
  //@ ensures \result.height >= 0
  //@ ensures \result.narrow <==> width < 5
  //@ ensures \result.narrow ==> \result.perRow === 1
  //@ ensures \result.perRow >= 1 && \result.stationRow.length === stations.length && \result.stationSlot.length === stations.length && \result.stationX.length === stations.length
  //@ ensures stations.length > 0 ==> (\result.stationRow[0] === 0 && \result.stationSlot[0] === 0)
  //@ ensures forall(i: nat, i + 1 < \result.stationRow.length && i + 1 < \result.stationSlot.length ==> ((\result.stationRow[i + 1] === \result.stationRow[i] && \result.stationSlot[i + 1] === \result.stationSlot[i] + 1) || (\result.stationRow[i + 1] === \result.stationRow[i] + 1 && \result.stationSlot[i + 1] === 0)))
  //@ ensures forall(i: nat, i < \result.stationSlot.length ==> (\result.stationSlot[i] >= 0 && \result.stationSlot[i] < \result.perRow))
  //@ ensures forall(i: nat, i + 1 < \result.stationRow.length && i + 1 < \result.stationSlot.length ==> (\result.stationRow[i + 1] === \result.stationRow[i] + 1 ==> \result.stationSlot[i] === \result.perRow - 1))
  //@ ensures forall(i: nat, i < \result.stationX.length && i < \result.stationRow.length && i < \result.stationSlot.length ==> \result.stationX[i] === (\result.narrow ? 0 : (\result.stationRow[i] % 2 === 1 ? 2 + 12 * (\result.perRow - 1 - \result.stationSlot[i]) : 2 + 12 * \result.stationSlot[i])))
  //@ ensures \result.fits.length === 7
  //@ ensures \result.perRow === (\result.narrow ? 1 : stationsPerRow(\result.fits))
  //@ ensures (!\result.narrow && \result.perRow > 1) ==> \result.turn + 1 <= width
  //@ ensures forall(i: nat, i < stations.length ==> (\result.stationX[i] + larger(1, cut(milestoneShortName(stations[i].milestone), labelRoom(width), false).length) < \result.turn && \result.stationX[i] + larger(1, cut(milestoneShortName(stations[i].milestone), labelRoom(width), true).length) < \result.turn))
  //@ ensures forall(t: nat, t < tags.length ==> (numberAt(\result.stationX, tags[t].station, 0) + tagText(tags[t], labelRoom(width), false).length < \result.turn && numberAt(\result.stationX, tags[t].station, 0) + tagText(tags[t], labelRoom(width), true).length < \result.turn))
  //@ ensures width >= 1 ==> forall(i: nat, i < \result.stationX.length ==> (\result.stationX[i] >= 0 && \result.stationX[i] < width))
  // Each row has its line inside the map's height, and each station stands in its row's run of stations
  //@ ensures \result.rowLine.length === \result.rowStart.length && \result.rowSize.length === \result.rowStart.length
  //@ ensures forall(q: nat, q < \result.rowLine.length ==> (\result.rowLine[q] >= 0 && \result.rowLine[q] + 2 <= \result.height))
  //@ ensures forall(i: nat, i < stations.length ==> (numberAt(\result.stationRow, i, 0) >= 0 && numberAt(\result.stationRow, i, 0) < \result.rowStart.length && numberAt(\result.rowStart, numberAt(\result.stationRow, i, 0), 0) <= i && i < numberAt(\result.rowStart, numberAt(\result.stationRow, i, 0), 0) + numberAt(\result.rowSize, numberAt(\result.stationRow, i, 0), 0)))
  //@ ensures stations.length === 0 ==> \result.height === 0
  //@ ensures forall(i: nat, i < stations.length ==> stationLine(\result, i) + 2 + notesUnder(stations[i]) <= \result.height)
  //@ ensures \result.moveLine.length === moves.length && \result.moveStart.length === moves.length && \result.moveCrosses.length === moves.length
  //@ ensures forall(k: nat, k < moves.length ==> (\result.moveLine[k] >= 0 && \result.moveLine[k] < \result.height && \result.moveCrosses[k] === crossesAt(moves[k], \result.stationRow)))
  //@ ensures forall(k: nat, k < moves.length && crossesAt(moves[k], \result.stationRow) ==> (numberAt(\result.moveStart, k, 0) + cut(moveTextFor(moves[k], moves[k].to >= 0 && moves[k].to < stations.length ? stations[moves[k].to].milestone : noStation, false), stubRoom(width), false).length < \result.turn && numberAt(\result.moveStart, k, 0) + cut(moveTextFor(moves[k], moves[k].to >= 0 && moves[k].to < stations.length ? stations[moves[k].to].milestone : noStation, true), stubRoom(width), true).length < \result.turn))
  //@ ensures forall(k: nat, k < moves.length && (!crossesAt(moves[k], \result.stationRow) || \result.perRow === 1) ==> \result.moveStart[k] === numberAt(\result.stationX, moves[k].from, 0))
  //@ ensures forall(k: nat, k < moves.length ==> \result.moveStart[k] >= numberAt(\result.stationX, moves[k].from, 0))
```

**Tests**

<details>
<summary>Scenario: one station stands in the first slot of the first row</summary>

```gherkin
@test @proved @spotLoneStationLayout
Scenario: one station stands in the first slot of the first row
  Given intent alone at 40 columns
  When  metroLayout lays it out
  Then  its row and slot are 0
```

</details>

Still open: does this contract survive the fourth review of metro-map.ts, which is in review and may change its contracts? Until someone answers, the plan assumes it stays as written here

</details>

<details>
<summary>A plan with no stations has no lines</summary>

```mermaid
flowchart LR
  e["no station"] --> h["height 0"]
```

**Caption:** An empty plan lays out no line.

**Formal spec**

[`metro-map.ts:1330-1368`](https://github.com/githubnext/pdd-kit/blob/f2c6f4c3c6108fd137136c2a93e606ae44171930/packages/core/src/progress/metro-map.ts#L1330-L1368)

```typescript
export function metroLayout(stations: MapStation[], moves: MapMove[], tags: MapTag[], width: number): MetroLayout {
  // Note: the moves come in their stations' order, as progressGroups lists them; each row takes the next of them.
  //@ requires forall(k: nat, k + 1 < moves.length ==> moves[k].from <= moves[k + 1].from)
  // Every move leaves a station of the map
  //@ requires forall(k: nat, k < moves.length ==> (moves[k].from >= 0 && moves[k].from < stations.length))
  //@ ensures \result.height >= 0
  //@ ensures \result.narrow <==> width < 5
  //@ ensures \result.narrow ==> \result.perRow === 1
  //@ ensures \result.perRow >= 1 && \result.stationRow.length === stations.length && \result.stationSlot.length === stations.length && \result.stationX.length === stations.length
  //@ ensures stations.length > 0 ==> (\result.stationRow[0] === 0 && \result.stationSlot[0] === 0)
  //@ ensures forall(i: nat, i + 1 < \result.stationRow.length && i + 1 < \result.stationSlot.length ==> ((\result.stationRow[i + 1] === \result.stationRow[i] && \result.stationSlot[i + 1] === \result.stationSlot[i] + 1) || (\result.stationRow[i + 1] === \result.stationRow[i] + 1 && \result.stationSlot[i + 1] === 0)))
  //@ ensures forall(i: nat, i < \result.stationSlot.length ==> (\result.stationSlot[i] >= 0 && \result.stationSlot[i] < \result.perRow))
  //@ ensures forall(i: nat, i + 1 < \result.stationRow.length && i + 1 < \result.stationSlot.length ==> (\result.stationRow[i + 1] === \result.stationRow[i] + 1 ==> \result.stationSlot[i] === \result.perRow - 1))
  //@ ensures forall(i: nat, i < \result.stationX.length && i < \result.stationRow.length && i < \result.stationSlot.length ==> \result.stationX[i] === (\result.narrow ? 0 : (\result.stationRow[i] % 2 === 1 ? 2 + 12 * (\result.perRow - 1 - \result.stationSlot[i]) : 2 + 12 * \result.stationSlot[i])))
  //@ ensures \result.fits.length === 7
  //@ ensures \result.perRow === (\result.narrow ? 1 : stationsPerRow(\result.fits))
  //@ ensures (!\result.narrow && \result.perRow > 1) ==> \result.turn + 1 <= width
  //@ ensures forall(i: nat, i < stations.length ==> (\result.stationX[i] + larger(1, cut(milestoneShortName(stations[i].milestone), labelRoom(width), false).length) < \result.turn && \result.stationX[i] + larger(1, cut(milestoneShortName(stations[i].milestone), labelRoom(width), true).length) < \result.turn))
  //@ ensures forall(t: nat, t < tags.length ==> (numberAt(\result.stationX, tags[t].station, 0) + tagText(tags[t], labelRoom(width), false).length < \result.turn && numberAt(\result.stationX, tags[t].station, 0) + tagText(tags[t], labelRoom(width), true).length < \result.turn))
  //@ ensures width >= 1 ==> forall(i: nat, i < \result.stationX.length ==> (\result.stationX[i] >= 0 && \result.stationX[i] < width))
  //@ ensures \result.rowLine.length === \result.rowStart.length && \result.rowSize.length === \result.rowStart.length
  //@ ensures forall(q: nat, q < \result.rowLine.length ==> (\result.rowLine[q] >= 0 && \result.rowLine[q] + 2 <= \result.height))
  //@ ensures forall(i: nat, i < stations.length ==> (numberAt(\result.stationRow, i, 0) >= 0 && numberAt(\result.stationRow, i, 0) < \result.rowStart.length && numberAt(\result.rowStart, numberAt(\result.stationRow, i, 0), 0) <= i && i < numberAt(\result.rowStart, numberAt(\result.stationRow, i, 0), 0) + numberAt(\result.rowSize, numberAt(\result.stationRow, i, 0), 0)))
  // A plan with no stations has no lines
  //@ ensures stations.length === 0 ==> \result.height === 0
  //@ ensures forall(i: nat, i < stations.length ==> stationLine(\result, i) + 2 + notesUnder(stations[i]) <= \result.height)
  //@ ensures \result.moveLine.length === moves.length && \result.moveStart.length === moves.length && \result.moveCrosses.length === moves.length
  //@ ensures forall(k: nat, k < moves.length ==> (\result.moveLine[k] >= 0 && \result.moveLine[k] < \result.height && \result.moveCrosses[k] === crossesAt(moves[k], \result.stationRow)))
  //@ ensures forall(k: nat, k < moves.length && crossesAt(moves[k], \result.stationRow) ==> (numberAt(\result.moveStart, k, 0) + cut(moveTextFor(moves[k], moves[k].to >= 0 && moves[k].to < stations.length ? stations[moves[k].to].milestone : noStation, false), stubRoom(width), false).length < \result.turn && numberAt(\result.moveStart, k, 0) + cut(moveTextFor(moves[k], moves[k].to >= 0 && moves[k].to < stations.length ? stations[moves[k].to].milestone : noStation, true), stubRoom(width), true).length < \result.turn))
  //@ ensures forall(k: nat, k < moves.length && (!crossesAt(moves[k], \result.stationRow) || \result.perRow === 1) ==> \result.moveStart[k] === numberAt(\result.stationX, moves[k].from, 0))
  //@ ensures forall(k: nat, k < moves.length ==> \result.moveStart[k] >= numberAt(\result.stationX, moves[k].from, 0))
```

**Tests**

<details>
<summary>Scenario: a plan with no stations lays out no station row</summary>

```gherkin
@test @proved @spotEmptyLayout
Scenario: a plan with no stations lays out no station row
  Given no station, at 40 columns
  When  metroLayout lays it out
  Then  it has at least 1 station a row and no station row
```

</details>

Still open: does this contract survive the fourth review of metro-map.ts, which is in review and may change its contracts? Until someone answers, the plan assumes it stays as written here

</details>

<details>
<summary>Every station's notes stand on lines of the map</summary>

```mermaid
flowchart TB
  r["station line"] --> l["label line"] --> n["one line for each note"] --> h["inside the map's height"]
```

**Caption:** The map is tall enough for every station's label and notes.

**Formal spec**

[`metro-map.ts:1330-1368`](https://github.com/githubnext/pdd-kit/blob/f2c6f4c3c6108fd137136c2a93e606ae44171930/packages/core/src/progress/metro-map.ts#L1330-L1368)

```typescript
export function metroLayout(stations: MapStation[], moves: MapMove[], tags: MapTag[], width: number): MetroLayout {
  // Note: the moves come in their stations' order, as progressGroups lists them; each row takes the next of them.
  //@ requires forall(k: nat, k + 1 < moves.length ==> moves[k].from <= moves[k + 1].from)
  // Every move leaves a station of the map
  //@ requires forall(k: nat, k < moves.length ==> (moves[k].from >= 0 && moves[k].from < stations.length))
  //@ ensures \result.height >= 0
  //@ ensures \result.narrow <==> width < 5
  //@ ensures \result.narrow ==> \result.perRow === 1
  //@ ensures \result.perRow >= 1 && \result.stationRow.length === stations.length && \result.stationSlot.length === stations.length && \result.stationX.length === stations.length
  //@ ensures stations.length > 0 ==> (\result.stationRow[0] === 0 && \result.stationSlot[0] === 0)
  //@ ensures forall(i: nat, i + 1 < \result.stationRow.length && i + 1 < \result.stationSlot.length ==> ((\result.stationRow[i + 1] === \result.stationRow[i] && \result.stationSlot[i + 1] === \result.stationSlot[i] + 1) || (\result.stationRow[i + 1] === \result.stationRow[i] + 1 && \result.stationSlot[i + 1] === 0)))
  //@ ensures forall(i: nat, i < \result.stationSlot.length ==> (\result.stationSlot[i] >= 0 && \result.stationSlot[i] < \result.perRow))
  //@ ensures forall(i: nat, i + 1 < \result.stationRow.length && i + 1 < \result.stationSlot.length ==> (\result.stationRow[i + 1] === \result.stationRow[i] + 1 ==> \result.stationSlot[i] === \result.perRow - 1))
  //@ ensures forall(i: nat, i < \result.stationX.length && i < \result.stationRow.length && i < \result.stationSlot.length ==> \result.stationX[i] === (\result.narrow ? 0 : (\result.stationRow[i] % 2 === 1 ? 2 + 12 * (\result.perRow - 1 - \result.stationSlot[i]) : 2 + 12 * \result.stationSlot[i])))
  //@ ensures \result.fits.length === 7
  //@ ensures \result.perRow === (\result.narrow ? 1 : stationsPerRow(\result.fits))
  //@ ensures (!\result.narrow && \result.perRow > 1) ==> \result.turn + 1 <= width
  //@ ensures forall(i: nat, i < stations.length ==> (\result.stationX[i] + larger(1, cut(milestoneShortName(stations[i].milestone), labelRoom(width), false).length) < \result.turn && \result.stationX[i] + larger(1, cut(milestoneShortName(stations[i].milestone), labelRoom(width), true).length) < \result.turn))
  //@ ensures forall(t: nat, t < tags.length ==> (numberAt(\result.stationX, tags[t].station, 0) + tagText(tags[t], labelRoom(width), false).length < \result.turn && numberAt(\result.stationX, tags[t].station, 0) + tagText(tags[t], labelRoom(width), true).length < \result.turn))
  //@ ensures width >= 1 ==> forall(i: nat, i < \result.stationX.length ==> (\result.stationX[i] >= 0 && \result.stationX[i] < width))
  //@ ensures \result.rowLine.length === \result.rowStart.length && \result.rowSize.length === \result.rowStart.length
  //@ ensures forall(q: nat, q < \result.rowLine.length ==> (\result.rowLine[q] >= 0 && \result.rowLine[q] + 2 <= \result.height))
  //@ ensures forall(i: nat, i < stations.length ==> (numberAt(\result.stationRow, i, 0) >= 0 && numberAt(\result.stationRow, i, 0) < \result.rowStart.length && numberAt(\result.rowStart, numberAt(\result.stationRow, i, 0), 0) <= i && i < numberAt(\result.rowStart, numberAt(\result.stationRow, i, 0), 0) + numberAt(\result.rowSize, numberAt(\result.stationRow, i, 0), 0)))
  //@ ensures stations.length === 0 ==> \result.height === 0
  // Every station's notes stand on lines of the map
  //@ ensures forall(i: nat, i < stations.length ==> stationLine(\result, i) + 2 + notesUnder(stations[i]) <= \result.height)
  //@ ensures \result.moveLine.length === moves.length && \result.moveStart.length === moves.length && \result.moveCrosses.length === moves.length
  //@ ensures forall(k: nat, k < moves.length ==> (\result.moveLine[k] >= 0 && \result.moveLine[k] < \result.height && \result.moveCrosses[k] === crossesAt(moves[k], \result.stationRow)))
  //@ ensures forall(k: nat, k < moves.length && crossesAt(moves[k], \result.stationRow) ==> (numberAt(\result.moveStart, k, 0) + cut(moveTextFor(moves[k], moves[k].to >= 0 && moves[k].to < stations.length ? stations[moves[k].to].milestone : noStation, false), stubRoom(width), false).length < \result.turn && numberAt(\result.moveStart, k, 0) + cut(moveTextFor(moves[k], moves[k].to >= 0 && moves[k].to < stations.length ? stations[moves[k].to].milestone : noStation, true), stubRoom(width), true).length < \result.turn))
  //@ ensures forall(k: nat, k < moves.length && (!crossesAt(moves[k], \result.stationRow) || \result.perRow === 1) ==> \result.moveStart[k] === numberAt(\result.stationX, moves[k].from, 0))
  //@ ensures forall(k: nat, k < moves.length ==> \result.moveStart[k] >= numberAt(\result.stationX, moves[k].from, 0))
```

**Tests**

<details>
<summary>Scenario: the tenth security try keeps the same words in ASCII as in Unicode, cut at the same point</summary>

```gherkin
@unit @passed
Scenario: the tenth security try keeps the same words in ASCII as in Unicode, cut at the same point
  Given a parsed run on its tenth security try after nine repairs
  When  metroRows draws it at 100 columns
  Then  the map holds all three notes under the security label
```

</details>

Still open: does this contract survive the fourth review of metro-map.ts, which is in review and may change its contracts? Until someone answers, the plan assumes it stays as written here

</details>

<details>
<summary>Each move has its line inside the map and its start: a fold or stub ends before the turn in both styles, and starts at its station when it doesn't cross rows or the map has one station a row</summary>

```mermaid
flowchart LR
  m["move back"] --> l["its line, inside the map"]
  m --> c{"crosses rows?"}
  c -- yes --> s["stub, ending before the turn in both styles"]
  c -- no --> t["side track, starting at its station"]
```

**Caption:** Each move has a line and a start the drawing can use, and a stub never reaches the turn.

**Formal spec**

[`metro-map.ts:1330-1368`](https://github.com/githubnext/pdd-kit/blob/f2c6f4c3c6108fd137136c2a93e606ae44171930/packages/core/src/progress/metro-map.ts#L1330-L1368)

```typescript
export function metroLayout(stations: MapStation[], moves: MapMove[], tags: MapTag[], width: number): MetroLayout {
  // Note: the moves come in their stations' order, as progressGroups lists them; each row takes the next of them.
  //@ requires forall(k: nat, k + 1 < moves.length ==> moves[k].from <= moves[k + 1].from)
  // Every move leaves a station of the map
  //@ requires forall(k: nat, k < moves.length ==> (moves[k].from >= 0 && moves[k].from < stations.length))
  //@ ensures \result.height >= 0
  //@ ensures \result.narrow <==> width < 5
  //@ ensures \result.narrow ==> \result.perRow === 1
  //@ ensures \result.perRow >= 1 && \result.stationRow.length === stations.length && \result.stationSlot.length === stations.length && \result.stationX.length === stations.length
  //@ ensures stations.length > 0 ==> (\result.stationRow[0] === 0 && \result.stationSlot[0] === 0)
  //@ ensures forall(i: nat, i + 1 < \result.stationRow.length && i + 1 < \result.stationSlot.length ==> ((\result.stationRow[i + 1] === \result.stationRow[i] && \result.stationSlot[i + 1] === \result.stationSlot[i] + 1) || (\result.stationRow[i + 1] === \result.stationRow[i] + 1 && \result.stationSlot[i + 1] === 0)))
  //@ ensures forall(i: nat, i < \result.stationSlot.length ==> (\result.stationSlot[i] >= 0 && \result.stationSlot[i] < \result.perRow))
  //@ ensures forall(i: nat, i + 1 < \result.stationRow.length && i + 1 < \result.stationSlot.length ==> (\result.stationRow[i + 1] === \result.stationRow[i] + 1 ==> \result.stationSlot[i] === \result.perRow - 1))
  //@ ensures forall(i: nat, i < \result.stationX.length && i < \result.stationRow.length && i < \result.stationSlot.length ==> \result.stationX[i] === (\result.narrow ? 0 : (\result.stationRow[i] % 2 === 1 ? 2 + 12 * (\result.perRow - 1 - \result.stationSlot[i]) : 2 + 12 * \result.stationSlot[i])))
  //@ ensures \result.fits.length === 7
  //@ ensures \result.perRow === (\result.narrow ? 1 : stationsPerRow(\result.fits))
  //@ ensures (!\result.narrow && \result.perRow > 1) ==> \result.turn + 1 <= width
  //@ ensures forall(i: nat, i < stations.length ==> (\result.stationX[i] + larger(1, cut(milestoneShortName(stations[i].milestone), labelRoom(width), false).length) < \result.turn && \result.stationX[i] + larger(1, cut(milestoneShortName(stations[i].milestone), labelRoom(width), true).length) < \result.turn))
  //@ ensures forall(t: nat, t < tags.length ==> (numberAt(\result.stationX, tags[t].station, 0) + tagText(tags[t], labelRoom(width), false).length < \result.turn && numberAt(\result.stationX, tags[t].station, 0) + tagText(tags[t], labelRoom(width), true).length < \result.turn))
  //@ ensures width >= 1 ==> forall(i: nat, i < \result.stationX.length ==> (\result.stationX[i] >= 0 && \result.stationX[i] < width))
  //@ ensures \result.rowLine.length === \result.rowStart.length && \result.rowSize.length === \result.rowStart.length
  //@ ensures forall(q: nat, q < \result.rowLine.length ==> (\result.rowLine[q] >= 0 && \result.rowLine[q] + 2 <= \result.height))
  //@ ensures forall(i: nat, i < stations.length ==> (numberAt(\result.stationRow, i, 0) >= 0 && numberAt(\result.stationRow, i, 0) < \result.rowStart.length && numberAt(\result.rowStart, numberAt(\result.stationRow, i, 0), 0) <= i && i < numberAt(\result.rowStart, numberAt(\result.stationRow, i, 0), 0) + numberAt(\result.rowSize, numberAt(\result.stationRow, i, 0), 0)))
  //@ ensures stations.length === 0 ==> \result.height === 0
  //@ ensures forall(i: nat, i < stations.length ==> stationLine(\result, i) + 2 + notesUnder(stations[i]) <= \result.height)
  // Each move has its line inside the map and its start: a fold or stub ends before the turn in both styles, and starts at its station when it doesn't cross rows or the map has one station a row
  //@ ensures \result.moveLine.length === moves.length && \result.moveStart.length === moves.length && \result.moveCrosses.length === moves.length
  //@ ensures forall(k: nat, k < moves.length ==> (\result.moveLine[k] >= 0 && \result.moveLine[k] < \result.height && \result.moveCrosses[k] === crossesAt(moves[k], \result.stationRow)))
  //@ ensures forall(k: nat, k < moves.length && crossesAt(moves[k], \result.stationRow) ==> (numberAt(\result.moveStart, k, 0) + cut(moveTextFor(moves[k], moves[k].to >= 0 && moves[k].to < stations.length ? stations[moves[k].to].milestone : noStation, false), stubRoom(width), false).length < \result.turn && numberAt(\result.moveStart, k, 0) + cut(moveTextFor(moves[k], moves[k].to >= 0 && moves[k].to < stations.length ? stations[moves[k].to].milestone : noStation, true), stubRoom(width), true).length < \result.turn))
  //@ ensures forall(k: nat, k < moves.length && (!crossesAt(moves[k], \result.stationRow) || \result.perRow === 1) ==> \result.moveStart[k] === numberAt(\result.stationX, moves[k].from, 0))
  //@ ensures forall(k: nat, k < moves.length ==> \result.moveStart[k] >= numberAt(\result.stationX, moves[k].from, 0))
```

**Tests**

<details>
<summary>Scenario: a jump back between rows is a stub above the station it left, naming where it went</summary>

```gherkin
@unit @passed
Scenario: a jump back between rows is a stub above the station it left, naming where it went
  Given state B, sent back from security testing to the contracts at 16:40
  When  metroRows draws it
  Then  the stub stands above security, naming where it went and when
```

</details>

<details>
<summary>Scenario: a stub below a side track starts past the track's lines down, so every line reaches its station unbroken</summary>

```gherkin
@unit @passed
Scenario: a stub below a side track starts past the track's lines down, so every line reaches its station unbroken
  Given the review fixtures with a stub and a side track on one row
  When  metroRows draws them at every width
  Then  each stub starts past the lines down it would cover
```

</details>

Still open: does this contract survive the fourth review of metro-map.ts, which is in review and may change its contracts? Until someone answers, the plan assumes it stays as written here

</details>

## 22. `/pdd-graph`, `show --format graph`, `watch` → [`metroDraw`](https://github.com/githubnext/pdd-kit/blob/f2c6f4c3c6108fd137136c2a93e606ae44171930/packages/core/src/progress/metro-map.ts#L1879-L1916)

- **Description:** Turns a laid-out map into the commands that draw it: lines, tracks, stubs, tags, notes, labels and, last, the marks.

### Formal Spec

<details>
<summary>Formal spec</summary>

[`metro-map.ts:1879-1916`](https://github.com/githubnext/pdd-kit/blob/f2c6f4c3c6108fd137136c2a93e606ae44171930/packages/core/src/progress/metro-map.ts#L1879-L1916)

```typescript
export function metroDraw(stations: MapStation[], moves: MapMove[], tags: MapTag[], layout: MetroLayout, width: number, ascii: boolean, selStation: number, selMove: number): MapDrawing {
  // Each station stands in its row's run of stations
  //@ requires forall(i: nat, i < stations.length ==> (numberAt(layout.stationRow, i, 0) >= 0 && numberAt(layout.stationRow, i, 0) < layout.rowStart.length && numberAt(layout.rowStart, numberAt(layout.stationRow, i, 0), 0) <= i && i < numberAt(layout.rowStart, numberAt(layout.stationRow, i, 0), 0) + numberAt(layout.rowSize, numberAt(layout.stationRow, i, 0), 0)))
  // Each move leaves a station and, unless it is a fold, goes back to one; the layout says which moves cross rows
  //@ requires forall(k: nat, k < moves.length ==> (moves[k].from >= 0 && moves[k].from < stations.length && (moves[k].fold || (moves[k].to >= 0 && moves[k].to < stations.length))))
  //@ requires forall(k: nat, k < moves.length ==> flagAt(layout.moveCrosses, k) === crossesAt(moves[k], layout.stationRow))
  // Each station stands at its column on its row, a slot of the row, one a row on a narrow map
  //@ requires layout.stationRow.length === stations.length
  //@ requires layout.narrow ==> layout.perRow === 1
  //@ requires forall(i: nat, i < stations.length ==> (numberAt(layout.stationSlot, i, 0) >= 0 && numberAt(layout.stationSlot, i, 0) < layout.perRow && numberAt(layout.stationX, i, 0) === (layout.narrow ? 0 : (numberAt(layout.stationRow, i, 0) % 2 === 1 ? 2 + 12 * (layout.perRow - 1 - numberAt(layout.stationSlot, i, 0)) : 2 + 12 * numberAt(layout.stationSlot, i, 0)))))
  //@ type r nat
  // Each row's lines: its segments from rowLineStart on, each into the next station, solid and done exactly when the run reached it; then the turn into it; last, the turn out of it
  //@ ensures \result.rowLineStart.length === layout.rowStart.length && \result.rowEnd.length === layout.rowStart.length
  //@ ensures forall(r: nat, forall(c: nat, r < layout.rowStart.length && c < (numberAt(layout.rowSize, r, 0) >= 1 ? numberAt(layout.rowSize, r, 0) - 1 : 0) ==> (commandAt(\result.commands, numberAt(\result.rowLineStart, r, 0) + c).kind === "put" && commandAt(\result.commands, numberAt(\result.rowLineStart, r, 0) + c).track && commandAt(\result.commands, numberAt(\result.rowLineStart, r, 0) + c).y === numberAt(layout.rowLine, r, 0) && commandAt(\result.commands, numberAt(\result.rowLineStart, r, 0) + c).x === smaller(numberAt(layout.stationX, numberAt(layout.rowStart, r, 0) + c, 0), numberAt(layout.stationX, numberAt(layout.rowStart, r, 0) + c + 1, 0)) + 1 && commandAt(\result.commands, numberAt(\result.rowLineStart, r, 0) + c).text === segmentText(reachedAt(stations, numberAt(layout.rowStart, r, 0) + c + 1), r % 2 === 1, ascii) && commandAt(\result.commands, numberAt(\result.rowLineStart, r, 0) + c).tones === repeated(reachedAt(stations, numberAt(layout.rowStart, r, 0) + c + 1) ? "d" : "m", commandAt(\result.commands, numberAt(\result.rowLineStart, r, 0) + c).text.length))))
  //@ ensures forall(r: nat, r < layout.rowStart.length && r >= 1 && !layout.narrow ==> (commandAt(\result.commands, numberAt(\result.rowLineStart, r, 0) + (numberAt(layout.rowSize, r, 0) >= 1 ? numberAt(layout.rowSize, r, 0) - 1 : 0)).kind === "put" && commandAt(\result.commands, numberAt(\result.rowLineStart, r, 0) + (numberAt(layout.rowSize, r, 0) >= 1 ? numberAt(layout.rowSize, r, 0) - 1 : 0)).track && commandAt(\result.commands, numberAt(\result.rowLineStart, r, 0) + (numberAt(layout.rowSize, r, 0) >= 1 ? numberAt(layout.rowSize, r, 0) - 1 : 0)).y === numberAt(layout.rowLine, r, 0) && commandAt(\result.commands, numberAt(\result.rowLineStart, r, 0) + (numberAt(layout.rowSize, r, 0) >= 1 ? numberAt(layout.rowSize, r, 0) - 1 : 0)).tones === repeated(reachedAt(stations, numberAt(layout.rowStart, r, 0)) ? "d" : "m", commandAt(\result.commands, numberAt(\result.rowLineStart, r, 0) + (numberAt(layout.rowSize, r, 0) >= 1 ? numberAt(layout.rowSize, r, 0) - 1 : 0)).text.length)))
  //@ ensures forall(r: nat, r + 1 < layout.rowStart.length && !layout.narrow ==> (commandAt(\result.commands, numberAt(\result.rowEnd, r, 0)).kind === "put" && commandAt(\result.commands, numberAt(\result.rowEnd, r, 0)).track && commandAt(\result.commands, numberAt(\result.rowEnd, r, 0)).y === numberAt(layout.rowLine, r, 0) && commandAt(\result.commands, numberAt(\result.rowEnd, r, 0)).tones === repeated(reachedAt(stations, numberAt(layout.rowStart, r + 1, 0)) ? "d" : "m", commandAt(\result.commands, numberAt(\result.rowEnd, r, 0)).text.length)))
  // The marks come last, one for each station in milestone order, each at its column on its row's line in its status's tone
  //@ ensures \result.markStart >= 0 && \result.markStart + stations.length === \result.commands.length
  //@ ensures forall(i: nat, i < stations.length ==> (commandAt(\result.commands, \result.markStart + i).kind === "put" && !commandAt(\result.commands, \result.markStart + i).track && commandAt(\result.commands, \result.markStart + i).x === numberAt(layout.stationX, i, 0) && commandAt(\result.commands, \result.markStart + i).y === stationLine(layout, i) && commandAt(\result.commands, \result.markStart + i).text === stationMark(stations[i].status, ascii) && commandAt(\result.commands, \result.markStart + i).tones === statusTone(stations[i].status)))
  // The labels stand under the marks, each its milestone's short name cut to its room
  //@ ensures \result.labelStart >= 0 && \result.labelStart + stations.length <= \result.markStart
  //@ ensures forall(i: nat, i < stations.length ==> (commandAt(\result.commands, \result.labelStart + i).kind === "put" && !commandAt(\result.commands, \result.labelStart + i).track && commandAt(\result.commands, \result.labelStart + i).x === numberAt(layout.stationX, i, 0) && commandAt(\result.commands, \result.labelStart + i).y === stationLine(layout, i) + 1 && commandAt(\result.commands, \result.labelStart + i).text === cut(milestoneShortName(stations[i].milestone), labelRoom(width), ascii)))
  // Under the labels, every note of every station, in order, one a line: note k of station i is command noteStart + 4 × i + k, in its tone, and the slots past a station's notes draw nothing
  //@ ensures \result.noteStart === \result.labelStart + stations.length && \result.markStart === \result.noteStart + 4 * stations.length
  //@ ensures forall(i: nat, forall(k: nat, i < stations.length && k < 4 ==> (commandAt(\result.commands, \result.noteStart + 4 * i + k).kind === "put" && !commandAt(\result.commands, \result.noteStart + 4 * i + k).track && !commandAt(\result.commands, \result.noteStart + 4 * i + k).selected && commandAt(\result.commands, \result.noteStart + 4 * i + k).x === numberAt(layout.stationX, i, 0) && commandAt(\result.commands, \result.noteStart + 4 * i + k).y === stationLine(layout, i) + 2 + k && commandAt(\result.commands, \result.noteStart + 4 * i + k).text === (k < notesUnder(stations[i]) ? noteShown(stations[i], k, labelRoom(width), ascii) : "") && commandAt(\result.commands, \result.noteStart + 4 * i + k).tones === repeated(noteTone(stations[i], k), commandAt(\result.commands, \result.noteStart + 4 * i + k).text.length))))
  // Exactly one command draws the selected item, or none when nothing is selected
  //@ ensures forall(c: nat, c < \result.commands.length ==> (\result.commands[c].selected <==> c === \result.selected))
  //@ ensures \result.selected < 0 ==> \result.selected === noStation
  //@ ensures \result.selected >= 0 ==> \result.selected < \result.commands.length
  //@ ensures \result.selected < \result.labelStart + stations.length
  //@ ensures (selStation >= 0 && selStation < stations.length) ==> \result.selected === \result.labelStart + selStation
  //@ ensures (!(selStation >= 0 && selStation < stations.length) && \result.selected >= 0) ==> (selMove >= 0 && \result.commands[\result.selected].kind === "put" && !\result.commands[\result.selected].track && \result.commands[\result.selected].y === numberAt(layout.moveLine, selMove, 0))
  // A move picked from a station of the map is drawn selected, unless a station is
  //@ ensures (selMove >= 0 && selMove < moves.length && moves[selMove].from >= 0 && moves[selMove].from < stations.length) ==> \result.selected >= 0
  // The selected move's text is its words: a fold's or stub's text, cut to a stub's room, where the layout starts it, or a side track's label, whole, between its two stations
  //@ ensures (!(selStation >= 0 && selStation < stations.length) && \result.selected >= 0) ==> selMove < moves.length
  //@ ensures (!(selStation >= 0 && selStation < stations.length) && \result.selected >= 0 && selMove < moves.length && moveIsStub(layout, moves[selMove], selMove)) ==> (\result.commands[\result.selected].text === cut(moveTextFor(moves[selMove], moves[selMove].to >= 0 && moves[selMove].to < stations.length ? stations[moves[selMove].to].milestone : noStation, ascii), stubRoom(width), ascii) && \result.commands[\result.selected].x === numberAt(layout.moveStart, selMove, numberAt(layout.stationX, moves[selMove].from, 0)))
  //@ ensures (!(selStation >= 0 && selStation < stations.length) && \result.selected >= 0 && selMove < moves.length && !moveIsStub(layout, moves[selMove], selMove)) ==> (\result.commands[\result.selected].text === cut(trackLabel(moves[selMove].clock, ascii), mapGap - 1, ascii) && \result.commands[\result.selected].x > smaller(numberAt(layout.stationX, moves[selMove].from, 0), numberAt(layout.stationX, moves[selMove].to, 0)) && \result.commands[\result.selected].x + \result.commands[\result.selected].text.length <= larger(numberAt(layout.stationX, moves[selMove].from, 0), numberAt(layout.stationX, moves[selMove].to, 0)))
```

</details>

### Invariants

<details>
<summary>The marks come last, one for each station in milestone order, each at its column on its row's line in its status's tone</summary>

```mermaid
flowchart LR
  a["✓ intent"] === b["● contracts"] === c["○ reviewers"] -.- d["○ plan"]
```

**Caption:** One mark command per station, after every other command, so no line covers a mark. The tones: done green, now orange, to do dimmed, stopped red.

**Formal spec**

[`metro-map.ts:1879-1916`](https://github.com/githubnext/pdd-kit/blob/f2c6f4c3c6108fd137136c2a93e606ae44171930/packages/core/src/progress/metro-map.ts#L1879-L1916)

```typescript
export function metroDraw(stations: MapStation[], moves: MapMove[], tags: MapTag[], layout: MetroLayout, width: number, ascii: boolean, selStation: number, selMove: number): MapDrawing {
  // Each station stands in its row's run of stations
  //@ requires forall(i: nat, i < stations.length ==> (numberAt(layout.stationRow, i, 0) >= 0 && numberAt(layout.stationRow, i, 0) < layout.rowStart.length && numberAt(layout.rowStart, numberAt(layout.stationRow, i, 0), 0) <= i && i < numberAt(layout.rowStart, numberAt(layout.stationRow, i, 0), 0) + numberAt(layout.rowSize, numberAt(layout.stationRow, i, 0), 0)))
  // Each move leaves a station and, unless it is a fold, goes back to one; the layout says which moves cross rows
  //@ requires forall(k: nat, k < moves.length ==> (moves[k].from >= 0 && moves[k].from < stations.length && (moves[k].fold || (moves[k].to >= 0 && moves[k].to < stations.length))))
  //@ requires forall(k: nat, k < moves.length ==> flagAt(layout.moveCrosses, k) === crossesAt(moves[k], layout.stationRow))
  // Each station stands at its column on its row, a slot of the row, one a row on a narrow map
  //@ requires layout.stationRow.length === stations.length
  //@ requires layout.narrow ==> layout.perRow === 1
  //@ requires forall(i: nat, i < stations.length ==> (numberAt(layout.stationSlot, i, 0) >= 0 && numberAt(layout.stationSlot, i, 0) < layout.perRow && numberAt(layout.stationX, i, 0) === (layout.narrow ? 0 : (numberAt(layout.stationRow, i, 0) % 2 === 1 ? 2 + 12 * (layout.perRow - 1 - numberAt(layout.stationSlot, i, 0)) : 2 + 12 * numberAt(layout.stationSlot, i, 0)))))
  //@ type r nat
  //@ ensures \result.rowLineStart.length === layout.rowStart.length && \result.rowEnd.length === layout.rowStart.length
  //@ ensures forall(r: nat, forall(c: nat, r < layout.rowStart.length && c < (numberAt(layout.rowSize, r, 0) >= 1 ? numberAt(layout.rowSize, r, 0) - 1 : 0) ==> (commandAt(\result.commands, numberAt(\result.rowLineStart, r, 0) + c).kind === "put" && commandAt(\result.commands, numberAt(\result.rowLineStart, r, 0) + c).track && commandAt(\result.commands, numberAt(\result.rowLineStart, r, 0) + c).y === numberAt(layout.rowLine, r, 0) && commandAt(\result.commands, numberAt(\result.rowLineStart, r, 0) + c).x === smaller(numberAt(layout.stationX, numberAt(layout.rowStart, r, 0) + c, 0), numberAt(layout.stationX, numberAt(layout.rowStart, r, 0) + c + 1, 0)) + 1 && commandAt(\result.commands, numberAt(\result.rowLineStart, r, 0) + c).text === segmentText(reachedAt(stations, numberAt(layout.rowStart, r, 0) + c + 1), r % 2 === 1, ascii) && commandAt(\result.commands, numberAt(\result.rowLineStart, r, 0) + c).tones === repeated(reachedAt(stations, numberAt(layout.rowStart, r, 0) + c + 1) ? "d" : "m", commandAt(\result.commands, numberAt(\result.rowLineStart, r, 0) + c).text.length))))
  //@ ensures forall(r: nat, r < layout.rowStart.length && r >= 1 && !layout.narrow ==> (commandAt(\result.commands, numberAt(\result.rowLineStart, r, 0) + (numberAt(layout.rowSize, r, 0) >= 1 ? numberAt(layout.rowSize, r, 0) - 1 : 0)).kind === "put" && commandAt(\result.commands, numberAt(\result.rowLineStart, r, 0) + (numberAt(layout.rowSize, r, 0) >= 1 ? numberAt(layout.rowSize, r, 0) - 1 : 0)).track && commandAt(\result.commands, numberAt(\result.rowLineStart, r, 0) + (numberAt(layout.rowSize, r, 0) >= 1 ? numberAt(layout.rowSize, r, 0) - 1 : 0)).y === numberAt(layout.rowLine, r, 0) && commandAt(\result.commands, numberAt(\result.rowLineStart, r, 0) + (numberAt(layout.rowSize, r, 0) >= 1 ? numberAt(layout.rowSize, r, 0) - 1 : 0)).tones === repeated(reachedAt(stations, numberAt(layout.rowStart, r, 0)) ? "d" : "m", commandAt(\result.commands, numberAt(\result.rowLineStart, r, 0) + (numberAt(layout.rowSize, r, 0) >= 1 ? numberAt(layout.rowSize, r, 0) - 1 : 0)).text.length)))
  //@ ensures forall(r: nat, r + 1 < layout.rowStart.length && !layout.narrow ==> (commandAt(\result.commands, numberAt(\result.rowEnd, r, 0)).kind === "put" && commandAt(\result.commands, numberAt(\result.rowEnd, r, 0)).track && commandAt(\result.commands, numberAt(\result.rowEnd, r, 0)).y === numberAt(layout.rowLine, r, 0) && commandAt(\result.commands, numberAt(\result.rowEnd, r, 0)).tones === repeated(reachedAt(stations, numberAt(layout.rowStart, r + 1, 0)) ? "d" : "m", commandAt(\result.commands, numberAt(\result.rowEnd, r, 0)).text.length)))
  // The marks come last, one for each station in milestone order, each at its column on its row's line in its status's tone
  //@ ensures \result.markStart >= 0 && \result.markStart + stations.length === \result.commands.length
  //@ ensures forall(i: nat, i < stations.length ==> (commandAt(\result.commands, \result.markStart + i).kind === "put" && !commandAt(\result.commands, \result.markStart + i).track && commandAt(\result.commands, \result.markStart + i).x === numberAt(layout.stationX, i, 0) && commandAt(\result.commands, \result.markStart + i).y === stationLine(layout, i) && commandAt(\result.commands, \result.markStart + i).text === stationMark(stations[i].status, ascii) && commandAt(\result.commands, \result.markStart + i).tones === statusTone(stations[i].status)))
  //@ ensures \result.labelStart >= 0 && \result.labelStart + stations.length <= \result.markStart
  //@ ensures forall(i: nat, i < stations.length ==> (commandAt(\result.commands, \result.labelStart + i).kind === "put" && !commandAt(\result.commands, \result.labelStart + i).track && commandAt(\result.commands, \result.labelStart + i).x === numberAt(layout.stationX, i, 0) && commandAt(\result.commands, \result.labelStart + i).y === stationLine(layout, i) + 1 && commandAt(\result.commands, \result.labelStart + i).text === cut(milestoneShortName(stations[i].milestone), labelRoom(width), ascii)))
  //@ ensures \result.noteStart === \result.labelStart + stations.length && \result.markStart === \result.noteStart + 4 * stations.length
  //@ ensures forall(i: nat, forall(k: nat, i < stations.length && k < 4 ==> (commandAt(\result.commands, \result.noteStart + 4 * i + k).kind === "put" && !commandAt(\result.commands, \result.noteStart + 4 * i + k).track && !commandAt(\result.commands, \result.noteStart + 4 * i + k).selected && commandAt(\result.commands, \result.noteStart + 4 * i + k).x === numberAt(layout.stationX, i, 0) && commandAt(\result.commands, \result.noteStart + 4 * i + k).y === stationLine(layout, i) + 2 + k && commandAt(\result.commands, \result.noteStart + 4 * i + k).text === (k < notesUnder(stations[i]) ? noteShown(stations[i], k, labelRoom(width), ascii) : "") && commandAt(\result.commands, \result.noteStart + 4 * i + k).tones === repeated(noteTone(stations[i], k), commandAt(\result.commands, \result.noteStart + 4 * i + k).text.length))))
  //@ ensures forall(c: nat, c < \result.commands.length ==> (\result.commands[c].selected <==> c === \result.selected))
  //@ ensures \result.selected < 0 ==> \result.selected === noStation
  //@ ensures \result.selected >= 0 ==> \result.selected < \result.commands.length
  //@ ensures \result.selected < \result.labelStart + stations.length
  //@ ensures (selStation >= 0 && selStation < stations.length) ==> \result.selected === \result.labelStart + selStation
  //@ ensures (!(selStation >= 0 && selStation < stations.length) && \result.selected >= 0) ==> (selMove >= 0 && \result.commands[\result.selected].kind === "put" && !\result.commands[\result.selected].track && \result.commands[\result.selected].y === numberAt(layout.moveLine, selMove, 0))
  //@ ensures (selMove >= 0 && selMove < moves.length && moves[selMove].from >= 0 && moves[selMove].from < stations.length) ==> \result.selected >= 0
  //@ ensures (!(selStation >= 0 && selStation < stations.length) && \result.selected >= 0) ==> selMove < moves.length
  //@ ensures (!(selStation >= 0 && selStation < stations.length) && \result.selected >= 0 && selMove < moves.length && moveIsStub(layout, moves[selMove], selMove)) ==> (\result.commands[\result.selected].text === cut(moveTextFor(moves[selMove], moves[selMove].to >= 0 && moves[selMove].to < stations.length ? stations[moves[selMove].to].milestone : noStation, ascii), stubRoom(width), ascii) && \result.commands[\result.selected].x === numberAt(layout.moveStart, selMove, numberAt(layout.stationX, moves[selMove].from, 0)))
  //@ ensures (!(selStation >= 0 && selStation < stations.length) && \result.selected >= 0 && selMove < moves.length && !moveIsStub(layout, moves[selMove], selMove)) ==> (\result.commands[\result.selected].text === cut(trackLabel(moves[selMove].clock, ascii), mapGap - 1, ascii) && \result.commands[\result.selected].x > smaller(numberAt(layout.stationX, moves[selMove].from, 0), numberAt(layout.stationX, moves[selMove].to, 0)) && \result.commands[\result.selected].x + \result.commands[\result.selected].text.length <= larger(numberAt(layout.stationX, moves[selMove].from, 0), numberAt(layout.stationX, moves[selMove].to, 0)))
```

[`metro-map.ts:1856-1860`](https://github.com/githubnext/pdd-kit/blob/f2c6f4c3c6108fd137136c2a93e606ae44171930/packages/core/src/progress/metro-map.ts#L1856-L1860)

```typescript
export function markCommands(stations: MapStation[], layout: MetroLayout, ascii: boolean): MapCommand[] {
  //@ type i nat
  //@ ensures \result.length === stations.length
  //@ ensures forall(i: nat, i < \result.length && i < stations.length ==> (\result[i].kind === "put" && !\result[i].track && !\result[i].selected && \result[i].x === numberAt(layout.stationX, i, 0) && \result[i].y === stationLine(layout, i) && \result[i].text === stationMark(stations[i].status, ascii) && \result[i].tones === statusTone(stations[i].status)))
```

**Tests**

<details>
<summary>Scenario: the second station's mark stands at its column, 14</summary>

```gherkin
@test @proved @spotSecondMarkColumn
Scenario: the second station's mark stands at its column, 14
  Given two stations a row 12 columns apart, at columns 2 and 14: intent done and the contracts now
  When  markCommands draws the marks in Unicode
  Then  the second mark's column is 14
```

</details>

<details>
<summary>Scenario: a mark never stands at the first station's column</summary>

```gherkin
@test @refuted @refuteSecondMarkColumn
Scenario: a mark never stands at the first station's column
  Given two stations a row 12 columns apart, at columns 2 and 14: intent done and the contracts now
  When  a test claims the second mark's column is 2
  Then  LemmaScript refuses that claim
```

</details>

<details>
<summary>Scenario: the second station, now, is marked ● in Unicode</summary>

```gherkin
@test @proved @spotSecondMark
Scenario: the second station, now, is marked ● in Unicode
  Given two stations a row 12 columns apart, at columns 2 and 14: intent done and the contracts now
  When  markCommands draws the marks in Unicode
  Then  the second mark is "●"
```

</details>

<details>
<summary>Scenario: now is never marked done</summary>

```gherkin
@test @refuted @refuteSecondMark
Scenario: now is never marked done
  Given two stations a row 12 columns apart, at columns 2 and 14: intent done and the contracts now
  When  a test claims the second mark is "✓"
  Then  LemmaScript refuses that claim
```

</details>

<details>
<summary>Scenario: the second station, now, is marked * in ASCII, at the same column</summary>

```gherkin
@test @proved @spotSecondMarkAscii
Scenario: the second station, now, is marked * in ASCII, at the same column
  Given two stations a row 12 columns apart, at columns 2 and 14: intent done and the contracts now
  When  markCommands draws the marks in ASCII
  Then  the second mark is "*"
```

</details>

<details>
<summary>Scenario: ASCII never keeps the Unicode mark</summary>

```gherkin
@test @refuted @refuteSecondMarkAscii
Scenario: ASCII never keeps the Unicode mark
  Given two stations a row 12 columns apart, at columns 2 and 14: intent done and the contracts now
  When  a test claims the second mark is "●"
  Then  LemmaScript refuses that claim
```

</details>

<details>
<summary>Scenario: done, now, to do and stopped are marked ✓ ● ○ ✗ in Unicode</summary>

```gherkin
@test @proved @spotMarksUnicode
Scenario: done, now, to do and stopped are marked ✓ ● ○ ✗ in Unicode
  Given the stations intent done, contracts now, reviewers to do and plan stopped, two a row
  When  markCommands draws the marks in Unicode
  Then  the marks read "✓●○✗"
```

</details>

<details>
<summary>Scenario: to do is never marked stopped</summary>

```gherkin
@test @refuted @refuteMarksUnicode
Scenario: to do is never marked stopped
  Given the stations intent done, contracts now, reviewers to do and plan stopped, two a row
  When  a test claims the marks read "✓●✗○"
  Then  LemmaScript refuses that claim
```

</details>

<details>
<summary>Scenario: done, now, to do and stopped are marked x * o ! in ASCII</summary>

```gherkin
@test @proved @spotMarksAscii
Scenario: done, now, to do and stopped are marked x * o ! in ASCII
  Given the stations intent done, contracts now, reviewers to do and plan stopped, two a row
  When  markCommands draws the marks in ASCII
  Then  the marks read "x*o!"
```

</details>

<details>
<summary>Scenario: ASCII never keeps the Unicode marks</summary>

```gherkin
@test @refuted @refuteMarksAscii
Scenario: ASCII never keeps the Unicode marks
  Given the stations intent done, contracts now, reviewers to do and plan stopped, two a row
  When  a test claims the marks read "✓●○✗"
  Then  LemmaScript refuses that claim
```

</details>

<details>
<summary>Scenario: each mark is in its status's tone</summary>

```gherkin
@test @proved @spotMarkTones
Scenario: each mark is in its status's tone
  Given the stations intent done, contracts now, reviewers to do and plan stopped, two a row
  When  markCommands draws the marks
  Then  the tones read "dnts": done, now, to do, stopped
```

</details>

<details>
<summary>Scenario: the marks are never in one tone</summary>

```gherkin
@test @refuted @refuteMarkTones
Scenario: the marks are never in one tone
  Given the stations intent done, contracts now, reviewers to do and plan stopped, two a row
  When  a test claims the tones read "dddd"
  Then  LemmaScript refuses that claim
```

</details>

Still open: does this contract survive the fourth review of metro-map.ts, which is in review and may change its contracts? Until someone answers, the plan assumes it stays as written here

</details>

<details>
<summary>The labels stand under the marks, each its milestone's short name cut to its room</summary>

```mermaid
flowchart TB
  m1["✓ at column 2"] --> l1["intent, one row under it"]
  m2["● at column 14"] --> l2["contracts, one row under it"]
```

**Caption:** Each label stands one row under its mark, in the checklist's tone: plain when done or stopped, strong now, muted to do.

**Formal spec**

[`metro-map.ts:1879-1916`](https://github.com/githubnext/pdd-kit/blob/f2c6f4c3c6108fd137136c2a93e606ae44171930/packages/core/src/progress/metro-map.ts#L1879-L1916)

```typescript
export function metroDraw(stations: MapStation[], moves: MapMove[], tags: MapTag[], layout: MetroLayout, width: number, ascii: boolean, selStation: number, selMove: number): MapDrawing {
  // Each station stands in its row's run of stations
  //@ requires forall(i: nat, i < stations.length ==> (numberAt(layout.stationRow, i, 0) >= 0 && numberAt(layout.stationRow, i, 0) < layout.rowStart.length && numberAt(layout.rowStart, numberAt(layout.stationRow, i, 0), 0) <= i && i < numberAt(layout.rowStart, numberAt(layout.stationRow, i, 0), 0) + numberAt(layout.rowSize, numberAt(layout.stationRow, i, 0), 0)))
  // Each move leaves a station and, unless it is a fold, goes back to one; the layout says which moves cross rows
  //@ requires forall(k: nat, k < moves.length ==> (moves[k].from >= 0 && moves[k].from < stations.length && (moves[k].fold || (moves[k].to >= 0 && moves[k].to < stations.length))))
  //@ requires forall(k: nat, k < moves.length ==> flagAt(layout.moveCrosses, k) === crossesAt(moves[k], layout.stationRow))
  // Each station stands at its column on its row, a slot of the row, one a row on a narrow map
  //@ requires layout.stationRow.length === stations.length
  //@ requires layout.narrow ==> layout.perRow === 1
  //@ requires forall(i: nat, i < stations.length ==> (numberAt(layout.stationSlot, i, 0) >= 0 && numberAt(layout.stationSlot, i, 0) < layout.perRow && numberAt(layout.stationX, i, 0) === (layout.narrow ? 0 : (numberAt(layout.stationRow, i, 0) % 2 === 1 ? 2 + 12 * (layout.perRow - 1 - numberAt(layout.stationSlot, i, 0)) : 2 + 12 * numberAt(layout.stationSlot, i, 0)))))
  //@ type r nat
  //@ ensures \result.rowLineStart.length === layout.rowStart.length && \result.rowEnd.length === layout.rowStart.length
  //@ ensures forall(r: nat, forall(c: nat, r < layout.rowStart.length && c < (numberAt(layout.rowSize, r, 0) >= 1 ? numberAt(layout.rowSize, r, 0) - 1 : 0) ==> (commandAt(\result.commands, numberAt(\result.rowLineStart, r, 0) + c).kind === "put" && commandAt(\result.commands, numberAt(\result.rowLineStart, r, 0) + c).track && commandAt(\result.commands, numberAt(\result.rowLineStart, r, 0) + c).y === numberAt(layout.rowLine, r, 0) && commandAt(\result.commands, numberAt(\result.rowLineStart, r, 0) + c).x === smaller(numberAt(layout.stationX, numberAt(layout.rowStart, r, 0) + c, 0), numberAt(layout.stationX, numberAt(layout.rowStart, r, 0) + c + 1, 0)) + 1 && commandAt(\result.commands, numberAt(\result.rowLineStart, r, 0) + c).text === segmentText(reachedAt(stations, numberAt(layout.rowStart, r, 0) + c + 1), r % 2 === 1, ascii) && commandAt(\result.commands, numberAt(\result.rowLineStart, r, 0) + c).tones === repeated(reachedAt(stations, numberAt(layout.rowStart, r, 0) + c + 1) ? "d" : "m", commandAt(\result.commands, numberAt(\result.rowLineStart, r, 0) + c).text.length))))
  //@ ensures forall(r: nat, r < layout.rowStart.length && r >= 1 && !layout.narrow ==> (commandAt(\result.commands, numberAt(\result.rowLineStart, r, 0) + (numberAt(layout.rowSize, r, 0) >= 1 ? numberAt(layout.rowSize, r, 0) - 1 : 0)).kind === "put" && commandAt(\result.commands, numberAt(\result.rowLineStart, r, 0) + (numberAt(layout.rowSize, r, 0) >= 1 ? numberAt(layout.rowSize, r, 0) - 1 : 0)).track && commandAt(\result.commands, numberAt(\result.rowLineStart, r, 0) + (numberAt(layout.rowSize, r, 0) >= 1 ? numberAt(layout.rowSize, r, 0) - 1 : 0)).y === numberAt(layout.rowLine, r, 0) && commandAt(\result.commands, numberAt(\result.rowLineStart, r, 0) + (numberAt(layout.rowSize, r, 0) >= 1 ? numberAt(layout.rowSize, r, 0) - 1 : 0)).tones === repeated(reachedAt(stations, numberAt(layout.rowStart, r, 0)) ? "d" : "m", commandAt(\result.commands, numberAt(\result.rowLineStart, r, 0) + (numberAt(layout.rowSize, r, 0) >= 1 ? numberAt(layout.rowSize, r, 0) - 1 : 0)).text.length)))
  //@ ensures forall(r: nat, r + 1 < layout.rowStart.length && !layout.narrow ==> (commandAt(\result.commands, numberAt(\result.rowEnd, r, 0)).kind === "put" && commandAt(\result.commands, numberAt(\result.rowEnd, r, 0)).track && commandAt(\result.commands, numberAt(\result.rowEnd, r, 0)).y === numberAt(layout.rowLine, r, 0) && commandAt(\result.commands, numberAt(\result.rowEnd, r, 0)).tones === repeated(reachedAt(stations, numberAt(layout.rowStart, r + 1, 0)) ? "d" : "m", commandAt(\result.commands, numberAt(\result.rowEnd, r, 0)).text.length)))
  //@ ensures \result.markStart >= 0 && \result.markStart + stations.length === \result.commands.length
  //@ ensures forall(i: nat, i < stations.length ==> (commandAt(\result.commands, \result.markStart + i).kind === "put" && !commandAt(\result.commands, \result.markStart + i).track && commandAt(\result.commands, \result.markStart + i).x === numberAt(layout.stationX, i, 0) && commandAt(\result.commands, \result.markStart + i).y === stationLine(layout, i) && commandAt(\result.commands, \result.markStart + i).text === stationMark(stations[i].status, ascii) && commandAt(\result.commands, \result.markStart + i).tones === statusTone(stations[i].status)))
  // The labels stand under the marks, each its milestone's short name cut to its room
  //@ ensures \result.labelStart >= 0 && \result.labelStart + stations.length <= \result.markStart
  //@ ensures forall(i: nat, i < stations.length ==> (commandAt(\result.commands, \result.labelStart + i).kind === "put" && !commandAt(\result.commands, \result.labelStart + i).track && commandAt(\result.commands, \result.labelStart + i).x === numberAt(layout.stationX, i, 0) && commandAt(\result.commands, \result.labelStart + i).y === stationLine(layout, i) + 1 && commandAt(\result.commands, \result.labelStart + i).text === cut(milestoneShortName(stations[i].milestone), labelRoom(width), ascii)))
  //@ ensures \result.noteStart === \result.labelStart + stations.length && \result.markStart === \result.noteStart + 4 * stations.length
  //@ ensures forall(i: nat, forall(k: nat, i < stations.length && k < 4 ==> (commandAt(\result.commands, \result.noteStart + 4 * i + k).kind === "put" && !commandAt(\result.commands, \result.noteStart + 4 * i + k).track && !commandAt(\result.commands, \result.noteStart + 4 * i + k).selected && commandAt(\result.commands, \result.noteStart + 4 * i + k).x === numberAt(layout.stationX, i, 0) && commandAt(\result.commands, \result.noteStart + 4 * i + k).y === stationLine(layout, i) + 2 + k && commandAt(\result.commands, \result.noteStart + 4 * i + k).text === (k < notesUnder(stations[i]) ? noteShown(stations[i], k, labelRoom(width), ascii) : "") && commandAt(\result.commands, \result.noteStart + 4 * i + k).tones === repeated(noteTone(stations[i], k), commandAt(\result.commands, \result.noteStart + 4 * i + k).text.length))))
  //@ ensures forall(c: nat, c < \result.commands.length ==> (\result.commands[c].selected <==> c === \result.selected))
  //@ ensures \result.selected < 0 ==> \result.selected === noStation
  //@ ensures \result.selected >= 0 ==> \result.selected < \result.commands.length
  //@ ensures \result.selected < \result.labelStart + stations.length
  //@ ensures (selStation >= 0 && selStation < stations.length) ==> \result.selected === \result.labelStart + selStation
  //@ ensures (!(selStation >= 0 && selStation < stations.length) && \result.selected >= 0) ==> (selMove >= 0 && \result.commands[\result.selected].kind === "put" && !\result.commands[\result.selected].track && \result.commands[\result.selected].y === numberAt(layout.moveLine, selMove, 0))
  //@ ensures (selMove >= 0 && selMove < moves.length && moves[selMove].from >= 0 && moves[selMove].from < stations.length) ==> \result.selected >= 0
  //@ ensures (!(selStation >= 0 && selStation < stations.length) && \result.selected >= 0) ==> selMove < moves.length
  //@ ensures (!(selStation >= 0 && selStation < stations.length) && \result.selected >= 0 && selMove < moves.length && moveIsStub(layout, moves[selMove], selMove)) ==> (\result.commands[\result.selected].text === cut(moveTextFor(moves[selMove], moves[selMove].to >= 0 && moves[selMove].to < stations.length ? stations[moves[selMove].to].milestone : noStation, ascii), stubRoom(width), ascii) && \result.commands[\result.selected].x === numberAt(layout.moveStart, selMove, numberAt(layout.stationX, moves[selMove].from, 0)))
  //@ ensures (!(selStation >= 0 && selStation < stations.length) && \result.selected >= 0 && selMove < moves.length && !moveIsStub(layout, moves[selMove], selMove)) ==> (\result.commands[\result.selected].text === cut(trackLabel(moves[selMove].clock, ascii), mapGap - 1, ascii) && \result.commands[\result.selected].x > smaller(numberAt(layout.stationX, moves[selMove].from, 0), numberAt(layout.stationX, moves[selMove].to, 0)) && \result.commands[\result.selected].x + \result.commands[\result.selected].text.length <= larger(numberAt(layout.stationX, moves[selMove].from, 0), numberAt(layout.stationX, moves[selMove].to, 0)))
```

[`metro-map.ts:1805-1809`](https://github.com/githubnext/pdd-kit/blob/f2c6f4c3c6108fd137136c2a93e606ae44171930/packages/core/src/progress/metro-map.ts#L1805-L1809)

```typescript
export function labelCommands(stations: MapStation[], layout: MetroLayout, texts: MapTexts): MapCommand[] {
  //@ type i nat
  //@ ensures \result.length === stations.length
  //@ ensures forall(i: nat, i < \result.length && i < stations.length ==> (\result[i].kind === "put" && !\result[i].track && !\result[i].selected && \result[i].x === numberAt(layout.stationX, i, 0) && \result[i].y === stationLine(layout, i) + 1 && \result[i].text === textAt(texts.labels, i) && \result[i].tones === repeated(labelTone(stations[i].status), textAt(texts.labels, i).length)))
```

**Tests**

<details>
<summary>Scenario: a done station's label that isn't selected is drawn in no tone</summary>

```gherkin
@test @proved @spotPlainLabel
Scenario: a done station's label that isn't selected is drawn in no tone
  Given two stations a row 12 columns apart, at columns 2 and 14: intent done and the contracts now, with the labels intent and contracts
  When  labelCommands draws the labels
  Then  intent's tones are six spaces
```

</details>

<details>
<summary>Scenario: a done label is never muted</summary>

```gherkin
@test @refuted @refutePlainLabel
Scenario: a done label is never muted
  Given the same labels
  When  a test claims intent's tones read "mmmmmm"
  Then  LemmaScript refuses that claim
```

</details>

<details>
<summary>Scenario: labels are plain when done or stopped, strong when now and muted when to do</summary>

```gherkin
@test @proved @spotLabelTones
Scenario: labels are plain when done or stopped, strong when now and muted when to do
  Given the stations intent done, contracts now, reviewers to do and plan stopped, two a row
  When  labelCommands draws one-letter labels
  Then  their tones read " gm "
```

</details>

<details>
<summary>Scenario: labels are never all plain</summary>

```gherkin
@test @refuted @refuteLabelTones
Scenario: labels are never all plain
  Given the stations intent done, contracts now, reviewers to do and plan stopped, two a row
  When  a test claims their tones read four spaces
  Then  LemmaScript refuses that claim
```

</details>

Still open: does this contract survive the fourth review of metro-map.ts, which is in review and may change its contracts? Until someone answers, the plan assumes it stays as written here

</details>

<details>
<summary>Exactly one command draws the selected item, or none when nothing is selected</summary>

```mermaid
flowchart LR
  s{"station i selected?"} -- yes --> l["label i's command"]
  s -- no --> m{"move selected?"} -- yes --> t["a text on the move's line"]
  m -- no --> n["no command"]
```

**Caption:** The selected station's label is the one selected command.

**Formal spec**

[`metro-map.ts:1879-1916`](https://github.com/githubnext/pdd-kit/blob/f2c6f4c3c6108fd137136c2a93e606ae44171930/packages/core/src/progress/metro-map.ts#L1879-L1916)

```typescript
export function metroDraw(stations: MapStation[], moves: MapMove[], tags: MapTag[], layout: MetroLayout, width: number, ascii: boolean, selStation: number, selMove: number): MapDrawing {
  // Each station stands in its row's run of stations
  //@ requires forall(i: nat, i < stations.length ==> (numberAt(layout.stationRow, i, 0) >= 0 && numberAt(layout.stationRow, i, 0) < layout.rowStart.length && numberAt(layout.rowStart, numberAt(layout.stationRow, i, 0), 0) <= i && i < numberAt(layout.rowStart, numberAt(layout.stationRow, i, 0), 0) + numberAt(layout.rowSize, numberAt(layout.stationRow, i, 0), 0)))
  // Each move leaves a station and, unless it is a fold, goes back to one; the layout says which moves cross rows
  //@ requires forall(k: nat, k < moves.length ==> (moves[k].from >= 0 && moves[k].from < stations.length && (moves[k].fold || (moves[k].to >= 0 && moves[k].to < stations.length))))
  //@ requires forall(k: nat, k < moves.length ==> flagAt(layout.moveCrosses, k) === crossesAt(moves[k], layout.stationRow))
  // Each station stands at its column on its row, a slot of the row, one a row on a narrow map
  //@ requires layout.stationRow.length === stations.length
  //@ requires layout.narrow ==> layout.perRow === 1
  //@ requires forall(i: nat, i < stations.length ==> (numberAt(layout.stationSlot, i, 0) >= 0 && numberAt(layout.stationSlot, i, 0) < layout.perRow && numberAt(layout.stationX, i, 0) === (layout.narrow ? 0 : (numberAt(layout.stationRow, i, 0) % 2 === 1 ? 2 + 12 * (layout.perRow - 1 - numberAt(layout.stationSlot, i, 0)) : 2 + 12 * numberAt(layout.stationSlot, i, 0)))))
  //@ type r nat
  //@ ensures \result.rowLineStart.length === layout.rowStart.length && \result.rowEnd.length === layout.rowStart.length
  //@ ensures forall(r: nat, forall(c: nat, r < layout.rowStart.length && c < (numberAt(layout.rowSize, r, 0) >= 1 ? numberAt(layout.rowSize, r, 0) - 1 : 0) ==> (commandAt(\result.commands, numberAt(\result.rowLineStart, r, 0) + c).kind === "put" && commandAt(\result.commands, numberAt(\result.rowLineStart, r, 0) + c).track && commandAt(\result.commands, numberAt(\result.rowLineStart, r, 0) + c).y === numberAt(layout.rowLine, r, 0) && commandAt(\result.commands, numberAt(\result.rowLineStart, r, 0) + c).x === smaller(numberAt(layout.stationX, numberAt(layout.rowStart, r, 0) + c, 0), numberAt(layout.stationX, numberAt(layout.rowStart, r, 0) + c + 1, 0)) + 1 && commandAt(\result.commands, numberAt(\result.rowLineStart, r, 0) + c).text === segmentText(reachedAt(stations, numberAt(layout.rowStart, r, 0) + c + 1), r % 2 === 1, ascii) && commandAt(\result.commands, numberAt(\result.rowLineStart, r, 0) + c).tones === repeated(reachedAt(stations, numberAt(layout.rowStart, r, 0) + c + 1) ? "d" : "m", commandAt(\result.commands, numberAt(\result.rowLineStart, r, 0) + c).text.length))))
  //@ ensures forall(r: nat, r < layout.rowStart.length && r >= 1 && !layout.narrow ==> (commandAt(\result.commands, numberAt(\result.rowLineStart, r, 0) + (numberAt(layout.rowSize, r, 0) >= 1 ? numberAt(layout.rowSize, r, 0) - 1 : 0)).kind === "put" && commandAt(\result.commands, numberAt(\result.rowLineStart, r, 0) + (numberAt(layout.rowSize, r, 0) >= 1 ? numberAt(layout.rowSize, r, 0) - 1 : 0)).track && commandAt(\result.commands, numberAt(\result.rowLineStart, r, 0) + (numberAt(layout.rowSize, r, 0) >= 1 ? numberAt(layout.rowSize, r, 0) - 1 : 0)).y === numberAt(layout.rowLine, r, 0) && commandAt(\result.commands, numberAt(\result.rowLineStart, r, 0) + (numberAt(layout.rowSize, r, 0) >= 1 ? numberAt(layout.rowSize, r, 0) - 1 : 0)).tones === repeated(reachedAt(stations, numberAt(layout.rowStart, r, 0)) ? "d" : "m", commandAt(\result.commands, numberAt(\result.rowLineStart, r, 0) + (numberAt(layout.rowSize, r, 0) >= 1 ? numberAt(layout.rowSize, r, 0) - 1 : 0)).text.length)))
  //@ ensures forall(r: nat, r + 1 < layout.rowStart.length && !layout.narrow ==> (commandAt(\result.commands, numberAt(\result.rowEnd, r, 0)).kind === "put" && commandAt(\result.commands, numberAt(\result.rowEnd, r, 0)).track && commandAt(\result.commands, numberAt(\result.rowEnd, r, 0)).y === numberAt(layout.rowLine, r, 0) && commandAt(\result.commands, numberAt(\result.rowEnd, r, 0)).tones === repeated(reachedAt(stations, numberAt(layout.rowStart, r + 1, 0)) ? "d" : "m", commandAt(\result.commands, numberAt(\result.rowEnd, r, 0)).text.length)))
  //@ ensures \result.markStart >= 0 && \result.markStart + stations.length === \result.commands.length
  //@ ensures forall(i: nat, i < stations.length ==> (commandAt(\result.commands, \result.markStart + i).kind === "put" && !commandAt(\result.commands, \result.markStart + i).track && commandAt(\result.commands, \result.markStart + i).x === numberAt(layout.stationX, i, 0) && commandAt(\result.commands, \result.markStart + i).y === stationLine(layout, i) && commandAt(\result.commands, \result.markStart + i).text === stationMark(stations[i].status, ascii) && commandAt(\result.commands, \result.markStart + i).tones === statusTone(stations[i].status)))
  //@ ensures \result.labelStart >= 0 && \result.labelStart + stations.length <= \result.markStart
  //@ ensures forall(i: nat, i < stations.length ==> (commandAt(\result.commands, \result.labelStart + i).kind === "put" && !commandAt(\result.commands, \result.labelStart + i).track && commandAt(\result.commands, \result.labelStart + i).x === numberAt(layout.stationX, i, 0) && commandAt(\result.commands, \result.labelStart + i).y === stationLine(layout, i) + 1 && commandAt(\result.commands, \result.labelStart + i).text === cut(milestoneShortName(stations[i].milestone), labelRoom(width), ascii)))
  //@ ensures \result.noteStart === \result.labelStart + stations.length && \result.markStart === \result.noteStart + 4 * stations.length
  //@ ensures forall(i: nat, forall(k: nat, i < stations.length && k < 4 ==> (commandAt(\result.commands, \result.noteStart + 4 * i + k).kind === "put" && !commandAt(\result.commands, \result.noteStart + 4 * i + k).track && !commandAt(\result.commands, \result.noteStart + 4 * i + k).selected && commandAt(\result.commands, \result.noteStart + 4 * i + k).x === numberAt(layout.stationX, i, 0) && commandAt(\result.commands, \result.noteStart + 4 * i + k).y === stationLine(layout, i) + 2 + k && commandAt(\result.commands, \result.noteStart + 4 * i + k).text === (k < notesUnder(stations[i]) ? noteShown(stations[i], k, labelRoom(width), ascii) : "") && commandAt(\result.commands, \result.noteStart + 4 * i + k).tones === repeated(noteTone(stations[i], k), commandAt(\result.commands, \result.noteStart + 4 * i + k).text.length))))
  // Exactly one command draws the selected item, or none when nothing is selected
  //@ ensures forall(c: nat, c < \result.commands.length ==> (\result.commands[c].selected <==> c === \result.selected))
  //@ ensures \result.selected < 0 ==> \result.selected === noStation
  //@ ensures \result.selected >= 0 ==> \result.selected < \result.commands.length
  //@ ensures \result.selected < \result.labelStart + stations.length
  //@ ensures (selStation >= 0 && selStation < stations.length) ==> \result.selected === \result.labelStart + selStation
  //@ ensures (!(selStation >= 0 && selStation < stations.length) && \result.selected >= 0) ==> (selMove >= 0 && \result.commands[\result.selected].kind === "put" && !\result.commands[\result.selected].track && \result.commands[\result.selected].y === numberAt(layout.moveLine, selMove, 0))
  //@ ensures (selMove >= 0 && selMove < moves.length && moves[selMove].from >= 0 && moves[selMove].from < stations.length) ==> \result.selected >= 0
  //@ ensures (!(selStation >= 0 && selStation < stations.length) && \result.selected >= 0) ==> selMove < moves.length
  //@ ensures (!(selStation >= 0 && selStation < stations.length) && \result.selected >= 0 && selMove < moves.length && moveIsStub(layout, moves[selMove], selMove)) ==> (\result.commands[\result.selected].text === cut(moveTextFor(moves[selMove], moves[selMove].to >= 0 && moves[selMove].to < stations.length ? stations[moves[selMove].to].milestone : noStation, ascii), stubRoom(width), ascii) && \result.commands[\result.selected].x === numberAt(layout.moveStart, selMove, numberAt(layout.stationX, moves[selMove].from, 0)))
  //@ ensures (!(selStation >= 0 && selStation < stations.length) && \result.selected >= 0 && selMove < moves.length && !moveIsStub(layout, moves[selMove], selMove)) ==> (\result.commands[\result.selected].text === cut(trackLabel(moves[selMove].clock, ascii), mapGap - 1, ascii) && \result.commands[\result.selected].x > smaller(numberAt(layout.stationX, moves[selMove].from, 0), numberAt(layout.stationX, moves[selMove].to, 0)) && \result.commands[\result.selected].x + \result.commands[\result.selected].text.length <= larger(numberAt(layout.stationX, moves[selMove].from, 0), numberAt(layout.stationX, moves[selMove].to, 0)))
```

**Tests**

<details>
<summary>Scenario: the selected station's label is the one command drawn selected</summary>

```gherkin
@test @proved @spotSelectedLabel
Scenario: the selected station's label is the one command drawn selected
  Given two stations a row 12 columns apart, at columns 2 and 14: intent done and the contracts now, the contracts selected
  When  metroDraw draws them at 40 columns
  Then  the selected command is the contracts' label
```

</details>

<details>
<summary>Scenario: the selected label is never left unselected</summary>

```gherkin
@test @refuted @refuteSelectedLabel
Scenario: the selected label is never left unselected
  Given the same stations
  When  a test claims the check returns 0
  Then  LemmaScript refuses that claim
```

</details>

Still open: does this contract survive the fourth review of metro-map.ts, which is in review and may change its contracts? Until someone answers, the plan assumes it stays as written here

</details>

<details>
<summary>A move picked from a station of the map is drawn selected, unless a station is</summary>

```mermaid
flowchart LR
  m["a picked move whose source is a station"] --> s["its text drawn selected"]
```

**Caption:** A selected station wins; otherwise a picked move's text is the selected command.

**Formal spec**

[`metro-map.ts:1879-1916`](https://github.com/githubnext/pdd-kit/blob/f2c6f4c3c6108fd137136c2a93e606ae44171930/packages/core/src/progress/metro-map.ts#L1879-L1916)

```typescript
export function metroDraw(stations: MapStation[], moves: MapMove[], tags: MapTag[], layout: MetroLayout, width: number, ascii: boolean, selStation: number, selMove: number): MapDrawing {
  // Each station stands in its row's run of stations
  //@ requires forall(i: nat, i < stations.length ==> (numberAt(layout.stationRow, i, 0) >= 0 && numberAt(layout.stationRow, i, 0) < layout.rowStart.length && numberAt(layout.rowStart, numberAt(layout.stationRow, i, 0), 0) <= i && i < numberAt(layout.rowStart, numberAt(layout.stationRow, i, 0), 0) + numberAt(layout.rowSize, numberAt(layout.stationRow, i, 0), 0)))
  // Each move leaves a station and, unless it is a fold, goes back to one; the layout says which moves cross rows
  //@ requires forall(k: nat, k < moves.length ==> (moves[k].from >= 0 && moves[k].from < stations.length && (moves[k].fold || (moves[k].to >= 0 && moves[k].to < stations.length))))
  //@ requires forall(k: nat, k < moves.length ==> flagAt(layout.moveCrosses, k) === crossesAt(moves[k], layout.stationRow))
  // Each station stands at its column on its row, a slot of the row, one a row on a narrow map
  //@ requires layout.stationRow.length === stations.length
  //@ requires layout.narrow ==> layout.perRow === 1
  //@ requires forall(i: nat, i < stations.length ==> (numberAt(layout.stationSlot, i, 0) >= 0 && numberAt(layout.stationSlot, i, 0) < layout.perRow && numberAt(layout.stationX, i, 0) === (layout.narrow ? 0 : (numberAt(layout.stationRow, i, 0) % 2 === 1 ? 2 + 12 * (layout.perRow - 1 - numberAt(layout.stationSlot, i, 0)) : 2 + 12 * numberAt(layout.stationSlot, i, 0)))))
  //@ type r nat
  //@ ensures \result.rowLineStart.length === layout.rowStart.length && \result.rowEnd.length === layout.rowStart.length
  //@ ensures forall(r: nat, forall(c: nat, r < layout.rowStart.length && c < (numberAt(layout.rowSize, r, 0) >= 1 ? numberAt(layout.rowSize, r, 0) - 1 : 0) ==> (commandAt(\result.commands, numberAt(\result.rowLineStart, r, 0) + c).kind === "put" && commandAt(\result.commands, numberAt(\result.rowLineStart, r, 0) + c).track && commandAt(\result.commands, numberAt(\result.rowLineStart, r, 0) + c).y === numberAt(layout.rowLine, r, 0) && commandAt(\result.commands, numberAt(\result.rowLineStart, r, 0) + c).x === smaller(numberAt(layout.stationX, numberAt(layout.rowStart, r, 0) + c, 0), numberAt(layout.stationX, numberAt(layout.rowStart, r, 0) + c + 1, 0)) + 1 && commandAt(\result.commands, numberAt(\result.rowLineStart, r, 0) + c).text === segmentText(reachedAt(stations, numberAt(layout.rowStart, r, 0) + c + 1), r % 2 === 1, ascii) && commandAt(\result.commands, numberAt(\result.rowLineStart, r, 0) + c).tones === repeated(reachedAt(stations, numberAt(layout.rowStart, r, 0) + c + 1) ? "d" : "m", commandAt(\result.commands, numberAt(\result.rowLineStart, r, 0) + c).text.length))))
  //@ ensures forall(r: nat, r < layout.rowStart.length && r >= 1 && !layout.narrow ==> (commandAt(\result.commands, numberAt(\result.rowLineStart, r, 0) + (numberAt(layout.rowSize, r, 0) >= 1 ? numberAt(layout.rowSize, r, 0) - 1 : 0)).kind === "put" && commandAt(\result.commands, numberAt(\result.rowLineStart, r, 0) + (numberAt(layout.rowSize, r, 0) >= 1 ? numberAt(layout.rowSize, r, 0) - 1 : 0)).track && commandAt(\result.commands, numberAt(\result.rowLineStart, r, 0) + (numberAt(layout.rowSize, r, 0) >= 1 ? numberAt(layout.rowSize, r, 0) - 1 : 0)).y === numberAt(layout.rowLine, r, 0) && commandAt(\result.commands, numberAt(\result.rowLineStart, r, 0) + (numberAt(layout.rowSize, r, 0) >= 1 ? numberAt(layout.rowSize, r, 0) - 1 : 0)).tones === repeated(reachedAt(stations, numberAt(layout.rowStart, r, 0)) ? "d" : "m", commandAt(\result.commands, numberAt(\result.rowLineStart, r, 0) + (numberAt(layout.rowSize, r, 0) >= 1 ? numberAt(layout.rowSize, r, 0) - 1 : 0)).text.length)))
  //@ ensures forall(r: nat, r + 1 < layout.rowStart.length && !layout.narrow ==> (commandAt(\result.commands, numberAt(\result.rowEnd, r, 0)).kind === "put" && commandAt(\result.commands, numberAt(\result.rowEnd, r, 0)).track && commandAt(\result.commands, numberAt(\result.rowEnd, r, 0)).y === numberAt(layout.rowLine, r, 0) && commandAt(\result.commands, numberAt(\result.rowEnd, r, 0)).tones === repeated(reachedAt(stations, numberAt(layout.rowStart, r + 1, 0)) ? "d" : "m", commandAt(\result.commands, numberAt(\result.rowEnd, r, 0)).text.length)))
  //@ ensures \result.markStart >= 0 && \result.markStart + stations.length === \result.commands.length
  //@ ensures forall(i: nat, i < stations.length ==> (commandAt(\result.commands, \result.markStart + i).kind === "put" && !commandAt(\result.commands, \result.markStart + i).track && commandAt(\result.commands, \result.markStart + i).x === numberAt(layout.stationX, i, 0) && commandAt(\result.commands, \result.markStart + i).y === stationLine(layout, i) && commandAt(\result.commands, \result.markStart + i).text === stationMark(stations[i].status, ascii) && commandAt(\result.commands, \result.markStart + i).tones === statusTone(stations[i].status)))
  //@ ensures \result.labelStart >= 0 && \result.labelStart + stations.length <= \result.markStart
  //@ ensures forall(i: nat, i < stations.length ==> (commandAt(\result.commands, \result.labelStart + i).kind === "put" && !commandAt(\result.commands, \result.labelStart + i).track && commandAt(\result.commands, \result.labelStart + i).x === numberAt(layout.stationX, i, 0) && commandAt(\result.commands, \result.labelStart + i).y === stationLine(layout, i) + 1 && commandAt(\result.commands, \result.labelStart + i).text === cut(milestoneShortName(stations[i].milestone), labelRoom(width), ascii)))
  //@ ensures \result.noteStart === \result.labelStart + stations.length && \result.markStart === \result.noteStart + 4 * stations.length
  //@ ensures forall(i: nat, forall(k: nat, i < stations.length && k < 4 ==> (commandAt(\result.commands, \result.noteStart + 4 * i + k).kind === "put" && !commandAt(\result.commands, \result.noteStart + 4 * i + k).track && !commandAt(\result.commands, \result.noteStart + 4 * i + k).selected && commandAt(\result.commands, \result.noteStart + 4 * i + k).x === numberAt(layout.stationX, i, 0) && commandAt(\result.commands, \result.noteStart + 4 * i + k).y === stationLine(layout, i) + 2 + k && commandAt(\result.commands, \result.noteStart + 4 * i + k).text === (k < notesUnder(stations[i]) ? noteShown(stations[i], k, labelRoom(width), ascii) : "") && commandAt(\result.commands, \result.noteStart + 4 * i + k).tones === repeated(noteTone(stations[i], k), commandAt(\result.commands, \result.noteStart + 4 * i + k).text.length))))
  //@ ensures forall(c: nat, c < \result.commands.length ==> (\result.commands[c].selected <==> c === \result.selected))
  //@ ensures \result.selected < 0 ==> \result.selected === noStation
  //@ ensures \result.selected >= 0 ==> \result.selected < \result.commands.length
  //@ ensures \result.selected < \result.labelStart + stations.length
  //@ ensures (selStation >= 0 && selStation < stations.length) ==> \result.selected === \result.labelStart + selStation
  //@ ensures (!(selStation >= 0 && selStation < stations.length) && \result.selected >= 0) ==> (selMove >= 0 && \result.commands[\result.selected].kind === "put" && !\result.commands[\result.selected].track && \result.commands[\result.selected].y === numberAt(layout.moveLine, selMove, 0))
  // A move picked from a station of the map is drawn selected, unless a station is
  //@ ensures (selMove >= 0 && selMove < moves.length && moves[selMove].from >= 0 && moves[selMove].from < stations.length) ==> \result.selected >= 0
  //@ ensures (!(selStation >= 0 && selStation < stations.length) && \result.selected >= 0) ==> selMove < moves.length
  //@ ensures (!(selStation >= 0 && selStation < stations.length) && \result.selected >= 0 && selMove < moves.length && moveIsStub(layout, moves[selMove], selMove)) ==> (\result.commands[\result.selected].text === cut(moveTextFor(moves[selMove], moves[selMove].to >= 0 && moves[selMove].to < stations.length ? stations[moves[selMove].to].milestone : noStation, ascii), stubRoom(width), ascii) && \result.commands[\result.selected].x === numberAt(layout.moveStart, selMove, numberAt(layout.stationX, moves[selMove].from, 0)))
  //@ ensures (!(selStation >= 0 && selStation < stations.length) && \result.selected >= 0 && selMove < moves.length && !moveIsStub(layout, moves[selMove], selMove)) ==> (\result.commands[\result.selected].text === cut(trackLabel(moves[selMove].clock, ascii), mapGap - 1, ascii) && \result.commands[\result.selected].x > smaller(numberAt(layout.stationX, moves[selMove].from, 0), numberAt(layout.stationX, moves[selMove].to, 0)) && \result.commands[\result.selected].x + \result.commands[\result.selected].text.length <= larger(numberAt(layout.stationX, moves[selMove].from, 0), numberAt(layout.stationX, moves[selMove].to, 0)))
```

**Tests**

<details>
<summary>Scenario: a jump leaves the station its source names, and one whose source has no station is left out with its selection</summary>

```gherkin
@unit @passed
Scenario: a jump leaves the station its source names, and one whose source has no station is left out with its selection
  Given a selected jump from milestone 1 to 0 on a map of milestones 0, 1 and 2
  When  metroRows draws it
  Then  the jump's text is drawn selected, at the station its source names
```

</details>

Still open: does this contract survive the fourth review of metro-map.ts, which is in review and may change its contracts? Until someone answers, the plan assumes it stays as written here

</details>

<details>
<summary>Each row's lines: its segments from rowLineStart on, each into the next station, solid and done exactly when the run reached it; then the turn into it; last, the turn out of it</summary>

```mermaid
flowchart LR
  s["segments, one into each next station"] --> i["the turn into the row"] --> o["the turn out of it, last"]
```

**Caption:** The drawing keeps each row's line commands in a known order, so the map can name them.

**Formal spec**

[`metro-map.ts:1879-1916`](https://github.com/githubnext/pdd-kit/blob/f2c6f4c3c6108fd137136c2a93e606ae44171930/packages/core/src/progress/metro-map.ts#L1879-L1916)

```typescript
export function metroDraw(stations: MapStation[], moves: MapMove[], tags: MapTag[], layout: MetroLayout, width: number, ascii: boolean, selStation: number, selMove: number): MapDrawing {
  // Each station stands in its row's run of stations
  //@ requires forall(i: nat, i < stations.length ==> (numberAt(layout.stationRow, i, 0) >= 0 && numberAt(layout.stationRow, i, 0) < layout.rowStart.length && numberAt(layout.rowStart, numberAt(layout.stationRow, i, 0), 0) <= i && i < numberAt(layout.rowStart, numberAt(layout.stationRow, i, 0), 0) + numberAt(layout.rowSize, numberAt(layout.stationRow, i, 0), 0)))
  // Each move leaves a station and, unless it is a fold, goes back to one; the layout says which moves cross rows
  //@ requires forall(k: nat, k < moves.length ==> (moves[k].from >= 0 && moves[k].from < stations.length && (moves[k].fold || (moves[k].to >= 0 && moves[k].to < stations.length))))
  //@ requires forall(k: nat, k < moves.length ==> flagAt(layout.moveCrosses, k) === crossesAt(moves[k], layout.stationRow))
  // Each station stands at its column on its row, a slot of the row, one a row on a narrow map
  //@ requires layout.stationRow.length === stations.length
  //@ requires layout.narrow ==> layout.perRow === 1
  //@ requires forall(i: nat, i < stations.length ==> (numberAt(layout.stationSlot, i, 0) >= 0 && numberAt(layout.stationSlot, i, 0) < layout.perRow && numberAt(layout.stationX, i, 0) === (layout.narrow ? 0 : (numberAt(layout.stationRow, i, 0) % 2 === 1 ? 2 + 12 * (layout.perRow - 1 - numberAt(layout.stationSlot, i, 0)) : 2 + 12 * numberAt(layout.stationSlot, i, 0)))))
  //@ type r nat
  // Each row's lines: its segments from rowLineStart on, each into the next station, solid and done exactly when the run reached it; then the turn into it; last, the turn out of it
  //@ ensures \result.rowLineStart.length === layout.rowStart.length && \result.rowEnd.length === layout.rowStart.length
  //@ ensures forall(r: nat, forall(c: nat, r < layout.rowStart.length && c < (numberAt(layout.rowSize, r, 0) >= 1 ? numberAt(layout.rowSize, r, 0) - 1 : 0) ==> (commandAt(\result.commands, numberAt(\result.rowLineStart, r, 0) + c).kind === "put" && commandAt(\result.commands, numberAt(\result.rowLineStart, r, 0) + c).track && commandAt(\result.commands, numberAt(\result.rowLineStart, r, 0) + c).y === numberAt(layout.rowLine, r, 0) && commandAt(\result.commands, numberAt(\result.rowLineStart, r, 0) + c).x === smaller(numberAt(layout.stationX, numberAt(layout.rowStart, r, 0) + c, 0), numberAt(layout.stationX, numberAt(layout.rowStart, r, 0) + c + 1, 0)) + 1 && commandAt(\result.commands, numberAt(\result.rowLineStart, r, 0) + c).text === segmentText(reachedAt(stations, numberAt(layout.rowStart, r, 0) + c + 1), r % 2 === 1, ascii) && commandAt(\result.commands, numberAt(\result.rowLineStart, r, 0) + c).tones === repeated(reachedAt(stations, numberAt(layout.rowStart, r, 0) + c + 1) ? "d" : "m", commandAt(\result.commands, numberAt(\result.rowLineStart, r, 0) + c).text.length))))
  //@ ensures forall(r: nat, r < layout.rowStart.length && r >= 1 && !layout.narrow ==> (commandAt(\result.commands, numberAt(\result.rowLineStart, r, 0) + (numberAt(layout.rowSize, r, 0) >= 1 ? numberAt(layout.rowSize, r, 0) - 1 : 0)).kind === "put" && commandAt(\result.commands, numberAt(\result.rowLineStart, r, 0) + (numberAt(layout.rowSize, r, 0) >= 1 ? numberAt(layout.rowSize, r, 0) - 1 : 0)).track && commandAt(\result.commands, numberAt(\result.rowLineStart, r, 0) + (numberAt(layout.rowSize, r, 0) >= 1 ? numberAt(layout.rowSize, r, 0) - 1 : 0)).y === numberAt(layout.rowLine, r, 0) && commandAt(\result.commands, numberAt(\result.rowLineStart, r, 0) + (numberAt(layout.rowSize, r, 0) >= 1 ? numberAt(layout.rowSize, r, 0) - 1 : 0)).tones === repeated(reachedAt(stations, numberAt(layout.rowStart, r, 0)) ? "d" : "m", commandAt(\result.commands, numberAt(\result.rowLineStart, r, 0) + (numberAt(layout.rowSize, r, 0) >= 1 ? numberAt(layout.rowSize, r, 0) - 1 : 0)).text.length)))
  //@ ensures forall(r: nat, r + 1 < layout.rowStart.length && !layout.narrow ==> (commandAt(\result.commands, numberAt(\result.rowEnd, r, 0)).kind === "put" && commandAt(\result.commands, numberAt(\result.rowEnd, r, 0)).track && commandAt(\result.commands, numberAt(\result.rowEnd, r, 0)).y === numberAt(layout.rowLine, r, 0) && commandAt(\result.commands, numberAt(\result.rowEnd, r, 0)).tones === repeated(reachedAt(stations, numberAt(layout.rowStart, r + 1, 0)) ? "d" : "m", commandAt(\result.commands, numberAt(\result.rowEnd, r, 0)).text.length)))
  //@ ensures \result.markStart >= 0 && \result.markStart + stations.length === \result.commands.length
  //@ ensures forall(i: nat, i < stations.length ==> (commandAt(\result.commands, \result.markStart + i).kind === "put" && !commandAt(\result.commands, \result.markStart + i).track && commandAt(\result.commands, \result.markStart + i).x === numberAt(layout.stationX, i, 0) && commandAt(\result.commands, \result.markStart + i).y === stationLine(layout, i) && commandAt(\result.commands, \result.markStart + i).text === stationMark(stations[i].status, ascii) && commandAt(\result.commands, \result.markStart + i).tones === statusTone(stations[i].status)))
  //@ ensures \result.labelStart >= 0 && \result.labelStart + stations.length <= \result.markStart
  //@ ensures forall(i: nat, i < stations.length ==> (commandAt(\result.commands, \result.labelStart + i).kind === "put" && !commandAt(\result.commands, \result.labelStart + i).track && commandAt(\result.commands, \result.labelStart + i).x === numberAt(layout.stationX, i, 0) && commandAt(\result.commands, \result.labelStart + i).y === stationLine(layout, i) + 1 && commandAt(\result.commands, \result.labelStart + i).text === cut(milestoneShortName(stations[i].milestone), labelRoom(width), ascii)))
  //@ ensures \result.noteStart === \result.labelStart + stations.length && \result.markStart === \result.noteStart + 4 * stations.length
  //@ ensures forall(i: nat, forall(k: nat, i < stations.length && k < 4 ==> (commandAt(\result.commands, \result.noteStart + 4 * i + k).kind === "put" && !commandAt(\result.commands, \result.noteStart + 4 * i + k).track && !commandAt(\result.commands, \result.noteStart + 4 * i + k).selected && commandAt(\result.commands, \result.noteStart + 4 * i + k).x === numberAt(layout.stationX, i, 0) && commandAt(\result.commands, \result.noteStart + 4 * i + k).y === stationLine(layout, i) + 2 + k && commandAt(\result.commands, \result.noteStart + 4 * i + k).text === (k < notesUnder(stations[i]) ? noteShown(stations[i], k, labelRoom(width), ascii) : "") && commandAt(\result.commands, \result.noteStart + 4 * i + k).tones === repeated(noteTone(stations[i], k), commandAt(\result.commands, \result.noteStart + 4 * i + k).text.length))))
  //@ ensures forall(c: nat, c < \result.commands.length ==> (\result.commands[c].selected <==> c === \result.selected))
  //@ ensures \result.selected < 0 ==> \result.selected === noStation
  //@ ensures \result.selected >= 0 ==> \result.selected < \result.commands.length
  //@ ensures \result.selected < \result.labelStart + stations.length
  //@ ensures (selStation >= 0 && selStation < stations.length) ==> \result.selected === \result.labelStart + selStation
  //@ ensures (!(selStation >= 0 && selStation < stations.length) && \result.selected >= 0) ==> (selMove >= 0 && \result.commands[\result.selected].kind === "put" && !\result.commands[\result.selected].track && \result.commands[\result.selected].y === numberAt(layout.moveLine, selMove, 0))
  //@ ensures (selMove >= 0 && selMove < moves.length && moves[selMove].from >= 0 && moves[selMove].from < stations.length) ==> \result.selected >= 0
  //@ ensures (!(selStation >= 0 && selStation < stations.length) && \result.selected >= 0) ==> selMove < moves.length
  //@ ensures (!(selStation >= 0 && selStation < stations.length) && \result.selected >= 0 && selMove < moves.length && moveIsStub(layout, moves[selMove], selMove)) ==> (\result.commands[\result.selected].text === cut(moveTextFor(moves[selMove], moves[selMove].to >= 0 && moves[selMove].to < stations.length ? stations[moves[selMove].to].milestone : noStation, ascii), stubRoom(width), ascii) && \result.commands[\result.selected].x === numberAt(layout.moveStart, selMove, numberAt(layout.stationX, moves[selMove].from, 0)))
  //@ ensures (!(selStation >= 0 && selStation < stations.length) && \result.selected >= 0 && selMove < moves.length && !moveIsStub(layout, moves[selMove], selMove)) ==> (\result.commands[\result.selected].text === cut(trackLabel(moves[selMove].clock, ascii), mapGap - 1, ascii) && \result.commands[\result.selected].x > smaller(numberAt(layout.stationX, moves[selMove].from, 0), numberAt(layout.stationX, moves[selMove].to, 0)) && \result.commands[\result.selected].x + \result.commands[\result.selected].text.length <= larger(numberAt(layout.stationX, moves[selMove].from, 0), numberAt(layout.stationX, moves[selMove].to, 0)))
```

**Tests**

<details>
<summary>Scenario: the turn into a row whose first station the run reached is done down to its last connector</summary>

```gherkin
@test @proved @spotTravelledTurnTone
Scenario: the turn into a row whose first station the run reached is done down to its last connector
  Given three stations, two a row, the third now
  When  turnInto draws the turn into the second row
  Then  its last connector is in the done tone
```

</details>

<details>
<summary>Scenario: the turn into a row the run reached is done down to its last connector</summary>

```gherkin
@unit @passed
Scenario: the turn into a row the run reached is done down to its last connector
  Given a finished run at 60 columns
  When  metroRows draws it
  Then  every line down of each turn is in the done tone
```

</details>

Still open: does this contract survive the fourth review of metro-map.ts, which is in review and may change its contracts? Until someone answers, the plan assumes it stays as written here

</details>

<details>
<summary>Under the labels, every note of every station, in order, one a line: note k of station i is command noteStart + 4 × i + k, in its tone, and the slots past a station's notes draw nothing</summary>

```mermaid
flowchart TB
  l["labels"] --> n["four note slots a station: its notes in order, the rest empty"] --> m["marks"]
```

**Caption:** Every note has its slot and its line, so a note such as "may stop" can't be left out after two others.

**Formal spec**

[`metro-map.ts:1879-1916`](https://github.com/githubnext/pdd-kit/blob/f2c6f4c3c6108fd137136c2a93e606ae44171930/packages/core/src/progress/metro-map.ts#L1879-L1916)

```typescript
export function metroDraw(stations: MapStation[], moves: MapMove[], tags: MapTag[], layout: MetroLayout, width: number, ascii: boolean, selStation: number, selMove: number): MapDrawing {
  // Each station stands in its row's run of stations
  //@ requires forall(i: nat, i < stations.length ==> (numberAt(layout.stationRow, i, 0) >= 0 && numberAt(layout.stationRow, i, 0) < layout.rowStart.length && numberAt(layout.rowStart, numberAt(layout.stationRow, i, 0), 0) <= i && i < numberAt(layout.rowStart, numberAt(layout.stationRow, i, 0), 0) + numberAt(layout.rowSize, numberAt(layout.stationRow, i, 0), 0)))
  // Each move leaves a station and, unless it is a fold, goes back to one; the layout says which moves cross rows
  //@ requires forall(k: nat, k < moves.length ==> (moves[k].from >= 0 && moves[k].from < stations.length && (moves[k].fold || (moves[k].to >= 0 && moves[k].to < stations.length))))
  //@ requires forall(k: nat, k < moves.length ==> flagAt(layout.moveCrosses, k) === crossesAt(moves[k], layout.stationRow))
  // Each station stands at its column on its row, a slot of the row, one a row on a narrow map
  //@ requires layout.stationRow.length === stations.length
  //@ requires layout.narrow ==> layout.perRow === 1
  //@ requires forall(i: nat, i < stations.length ==> (numberAt(layout.stationSlot, i, 0) >= 0 && numberAt(layout.stationSlot, i, 0) < layout.perRow && numberAt(layout.stationX, i, 0) === (layout.narrow ? 0 : (numberAt(layout.stationRow, i, 0) % 2 === 1 ? 2 + 12 * (layout.perRow - 1 - numberAt(layout.stationSlot, i, 0)) : 2 + 12 * numberAt(layout.stationSlot, i, 0)))))
  //@ type r nat
  //@ ensures \result.rowLineStart.length === layout.rowStart.length && \result.rowEnd.length === layout.rowStart.length
  //@ ensures forall(r: nat, forall(c: nat, r < layout.rowStart.length && c < (numberAt(layout.rowSize, r, 0) >= 1 ? numberAt(layout.rowSize, r, 0) - 1 : 0) ==> (commandAt(\result.commands, numberAt(\result.rowLineStart, r, 0) + c).kind === "put" && commandAt(\result.commands, numberAt(\result.rowLineStart, r, 0) + c).track && commandAt(\result.commands, numberAt(\result.rowLineStart, r, 0) + c).y === numberAt(layout.rowLine, r, 0) && commandAt(\result.commands, numberAt(\result.rowLineStart, r, 0) + c).x === smaller(numberAt(layout.stationX, numberAt(layout.rowStart, r, 0) + c, 0), numberAt(layout.stationX, numberAt(layout.rowStart, r, 0) + c + 1, 0)) + 1 && commandAt(\result.commands, numberAt(\result.rowLineStart, r, 0) + c).text === segmentText(reachedAt(stations, numberAt(layout.rowStart, r, 0) + c + 1), r % 2 === 1, ascii) && commandAt(\result.commands, numberAt(\result.rowLineStart, r, 0) + c).tones === repeated(reachedAt(stations, numberAt(layout.rowStart, r, 0) + c + 1) ? "d" : "m", commandAt(\result.commands, numberAt(\result.rowLineStart, r, 0) + c).text.length))))
  //@ ensures forall(r: nat, r < layout.rowStart.length && r >= 1 && !layout.narrow ==> (commandAt(\result.commands, numberAt(\result.rowLineStart, r, 0) + (numberAt(layout.rowSize, r, 0) >= 1 ? numberAt(layout.rowSize, r, 0) - 1 : 0)).kind === "put" && commandAt(\result.commands, numberAt(\result.rowLineStart, r, 0) + (numberAt(layout.rowSize, r, 0) >= 1 ? numberAt(layout.rowSize, r, 0) - 1 : 0)).track && commandAt(\result.commands, numberAt(\result.rowLineStart, r, 0) + (numberAt(layout.rowSize, r, 0) >= 1 ? numberAt(layout.rowSize, r, 0) - 1 : 0)).y === numberAt(layout.rowLine, r, 0) && commandAt(\result.commands, numberAt(\result.rowLineStart, r, 0) + (numberAt(layout.rowSize, r, 0) >= 1 ? numberAt(layout.rowSize, r, 0) - 1 : 0)).tones === repeated(reachedAt(stations, numberAt(layout.rowStart, r, 0)) ? "d" : "m", commandAt(\result.commands, numberAt(\result.rowLineStart, r, 0) + (numberAt(layout.rowSize, r, 0) >= 1 ? numberAt(layout.rowSize, r, 0) - 1 : 0)).text.length)))
  //@ ensures forall(r: nat, r + 1 < layout.rowStart.length && !layout.narrow ==> (commandAt(\result.commands, numberAt(\result.rowEnd, r, 0)).kind === "put" && commandAt(\result.commands, numberAt(\result.rowEnd, r, 0)).track && commandAt(\result.commands, numberAt(\result.rowEnd, r, 0)).y === numberAt(layout.rowLine, r, 0) && commandAt(\result.commands, numberAt(\result.rowEnd, r, 0)).tones === repeated(reachedAt(stations, numberAt(layout.rowStart, r + 1, 0)) ? "d" : "m", commandAt(\result.commands, numberAt(\result.rowEnd, r, 0)).text.length)))
  //@ ensures \result.markStart >= 0 && \result.markStart + stations.length === \result.commands.length
  //@ ensures forall(i: nat, i < stations.length ==> (commandAt(\result.commands, \result.markStart + i).kind === "put" && !commandAt(\result.commands, \result.markStart + i).track && commandAt(\result.commands, \result.markStart + i).x === numberAt(layout.stationX, i, 0) && commandAt(\result.commands, \result.markStart + i).y === stationLine(layout, i) && commandAt(\result.commands, \result.markStart + i).text === stationMark(stations[i].status, ascii) && commandAt(\result.commands, \result.markStart + i).tones === statusTone(stations[i].status)))
  //@ ensures \result.labelStart >= 0 && \result.labelStart + stations.length <= \result.markStart
  //@ ensures forall(i: nat, i < stations.length ==> (commandAt(\result.commands, \result.labelStart + i).kind === "put" && !commandAt(\result.commands, \result.labelStart + i).track && commandAt(\result.commands, \result.labelStart + i).x === numberAt(layout.stationX, i, 0) && commandAt(\result.commands, \result.labelStart + i).y === stationLine(layout, i) + 1 && commandAt(\result.commands, \result.labelStart + i).text === cut(milestoneShortName(stations[i].milestone), labelRoom(width), ascii)))
  // Under the labels, every note of every station, in order, one a line: note k of station i is command noteStart + 4 × i + k, in its tone, and the slots past a station's notes draw nothing
  //@ ensures \result.noteStart === \result.labelStart + stations.length && \result.markStart === \result.noteStart + 4 * stations.length
  //@ ensures forall(i: nat, forall(k: nat, i < stations.length && k < 4 ==> (commandAt(\result.commands, \result.noteStart + 4 * i + k).kind === "put" && !commandAt(\result.commands, \result.noteStart + 4 * i + k).track && !commandAt(\result.commands, \result.noteStart + 4 * i + k).selected && commandAt(\result.commands, \result.noteStart + 4 * i + k).x === numberAt(layout.stationX, i, 0) && commandAt(\result.commands, \result.noteStart + 4 * i + k).y === stationLine(layout, i) + 2 + k && commandAt(\result.commands, \result.noteStart + 4 * i + k).text === (k < notesUnder(stations[i]) ? noteShown(stations[i], k, labelRoom(width), ascii) : "") && commandAt(\result.commands, \result.noteStart + 4 * i + k).tones === repeated(noteTone(stations[i], k), commandAt(\result.commands, \result.noteStart + 4 * i + k).text.length))))
  //@ ensures forall(c: nat, c < \result.commands.length ==> (\result.commands[c].selected <==> c === \result.selected))
  //@ ensures \result.selected < 0 ==> \result.selected === noStation
  //@ ensures \result.selected >= 0 ==> \result.selected < \result.commands.length
  //@ ensures \result.selected < \result.labelStart + stations.length
  //@ ensures (selStation >= 0 && selStation < stations.length) ==> \result.selected === \result.labelStart + selStation
  //@ ensures (!(selStation >= 0 && selStation < stations.length) && \result.selected >= 0) ==> (selMove >= 0 && \result.commands[\result.selected].kind === "put" && !\result.commands[\result.selected].track && \result.commands[\result.selected].y === numberAt(layout.moveLine, selMove, 0))
  //@ ensures (selMove >= 0 && selMove < moves.length && moves[selMove].from >= 0 && moves[selMove].from < stations.length) ==> \result.selected >= 0
  //@ ensures (!(selStation >= 0 && selStation < stations.length) && \result.selected >= 0) ==> selMove < moves.length
  //@ ensures (!(selStation >= 0 && selStation < stations.length) && \result.selected >= 0 && selMove < moves.length && moveIsStub(layout, moves[selMove], selMove)) ==> (\result.commands[\result.selected].text === cut(moveTextFor(moves[selMove], moves[selMove].to >= 0 && moves[selMove].to < stations.length ? stations[moves[selMove].to].milestone : noStation, ascii), stubRoom(width), ascii) && \result.commands[\result.selected].x === numberAt(layout.moveStart, selMove, numberAt(layout.stationX, moves[selMove].from, 0)))
  //@ ensures (!(selStation >= 0 && selStation < stations.length) && \result.selected >= 0 && selMove < moves.length && !moveIsStub(layout, moves[selMove], selMove)) ==> (\result.commands[\result.selected].text === cut(trackLabel(moves[selMove].clock, ascii), mapGap - 1, ascii) && \result.commands[\result.selected].x > smaller(numberAt(layout.stationX, moves[selMove].from, 0), numberAt(layout.stationX, moves[selMove].to, 0)) && \result.commands[\result.selected].x + \result.commands[\result.selected].text.length <= larger(numberAt(layout.stationX, moves[selMove].from, 0), numberAt(layout.stationX, moves[selMove].to, 0)))
```

**Tests**

<details>
<summary>Scenario: running security testing after a repair draws its third note, may stop, on the third line under its label</summary>

```gherkin
@test @proved @spotMayStopThird
Scenario: running security testing after a repair draws its third note, may stop, on the third line under its label
  Given security testing, now, at try 2 of 10, after one repair
  When  metroDraw draws it
  Then  its third note command reads "may stop"
```

</details>

<details>
<summary>Scenario: may stop is never left out after two notes</summary>

```gherkin
@test @refuted @refuteMayStopThird
Scenario: may stop is never left out after two notes
  Given the same station
  When  a test claims the third note is empty
  Then  LemmaScript refuses that claim
```

</details>

Still open: does this contract survive the fourth review of metro-map.ts, which is in review and may change its contracts? Until someone answers, the plan assumes it stays as written here

</details>

<details>
<summary>The selected move's text is its words: a fold's or stub's text, cut to a stub's room, where the layout starts it, or a side track's label, whole, between its two stations</summary>

```mermaid
flowchart LR
  m{"selected move"} -- stub --> s["↩ to intent · 14:02"]
  m -- "side track" --> t["␣↩ 14:02␣"]
```

**Caption:** The selected command carries the move's own words, so no drawing can swap them for other text.

**Formal spec**

[`metro-map.ts:1879-1916`](https://github.com/githubnext/pdd-kit/blob/f2c6f4c3c6108fd137136c2a93e606ae44171930/packages/core/src/progress/metro-map.ts#L1879-L1916)

```typescript
export function metroDraw(stations: MapStation[], moves: MapMove[], tags: MapTag[], layout: MetroLayout, width: number, ascii: boolean, selStation: number, selMove: number): MapDrawing {
  // Each station stands in its row's run of stations
  //@ requires forall(i: nat, i < stations.length ==> (numberAt(layout.stationRow, i, 0) >= 0 && numberAt(layout.stationRow, i, 0) < layout.rowStart.length && numberAt(layout.rowStart, numberAt(layout.stationRow, i, 0), 0) <= i && i < numberAt(layout.rowStart, numberAt(layout.stationRow, i, 0), 0) + numberAt(layout.rowSize, numberAt(layout.stationRow, i, 0), 0)))
  // Each move leaves a station and, unless it is a fold, goes back to one; the layout says which moves cross rows
  //@ requires forall(k: nat, k < moves.length ==> (moves[k].from >= 0 && moves[k].from < stations.length && (moves[k].fold || (moves[k].to >= 0 && moves[k].to < stations.length))))
  //@ requires forall(k: nat, k < moves.length ==> flagAt(layout.moveCrosses, k) === crossesAt(moves[k], layout.stationRow))
  // Each station stands at its column on its row, a slot of the row, one a row on a narrow map
  //@ requires layout.stationRow.length === stations.length
  //@ requires layout.narrow ==> layout.perRow === 1
  //@ requires forall(i: nat, i < stations.length ==> (numberAt(layout.stationSlot, i, 0) >= 0 && numberAt(layout.stationSlot, i, 0) < layout.perRow && numberAt(layout.stationX, i, 0) === (layout.narrow ? 0 : (numberAt(layout.stationRow, i, 0) % 2 === 1 ? 2 + 12 * (layout.perRow - 1 - numberAt(layout.stationSlot, i, 0)) : 2 + 12 * numberAt(layout.stationSlot, i, 0)))))
  //@ type r nat
  //@ ensures \result.rowLineStart.length === layout.rowStart.length && \result.rowEnd.length === layout.rowStart.length
  //@ ensures forall(r: nat, forall(c: nat, r < layout.rowStart.length && c < (numberAt(layout.rowSize, r, 0) >= 1 ? numberAt(layout.rowSize, r, 0) - 1 : 0) ==> (commandAt(\result.commands, numberAt(\result.rowLineStart, r, 0) + c).kind === "put" && commandAt(\result.commands, numberAt(\result.rowLineStart, r, 0) + c).track && commandAt(\result.commands, numberAt(\result.rowLineStart, r, 0) + c).y === numberAt(layout.rowLine, r, 0) && commandAt(\result.commands, numberAt(\result.rowLineStart, r, 0) + c).x === smaller(numberAt(layout.stationX, numberAt(layout.rowStart, r, 0) + c, 0), numberAt(layout.stationX, numberAt(layout.rowStart, r, 0) + c + 1, 0)) + 1 && commandAt(\result.commands, numberAt(\result.rowLineStart, r, 0) + c).text === segmentText(reachedAt(stations, numberAt(layout.rowStart, r, 0) + c + 1), r % 2 === 1, ascii) && commandAt(\result.commands, numberAt(\result.rowLineStart, r, 0) + c).tones === repeated(reachedAt(stations, numberAt(layout.rowStart, r, 0) + c + 1) ? "d" : "m", commandAt(\result.commands, numberAt(\result.rowLineStart, r, 0) + c).text.length))))
  //@ ensures forall(r: nat, r < layout.rowStart.length && r >= 1 && !layout.narrow ==> (commandAt(\result.commands, numberAt(\result.rowLineStart, r, 0) + (numberAt(layout.rowSize, r, 0) >= 1 ? numberAt(layout.rowSize, r, 0) - 1 : 0)).kind === "put" && commandAt(\result.commands, numberAt(\result.rowLineStart, r, 0) + (numberAt(layout.rowSize, r, 0) >= 1 ? numberAt(layout.rowSize, r, 0) - 1 : 0)).track && commandAt(\result.commands, numberAt(\result.rowLineStart, r, 0) + (numberAt(layout.rowSize, r, 0) >= 1 ? numberAt(layout.rowSize, r, 0) - 1 : 0)).y === numberAt(layout.rowLine, r, 0) && commandAt(\result.commands, numberAt(\result.rowLineStart, r, 0) + (numberAt(layout.rowSize, r, 0) >= 1 ? numberAt(layout.rowSize, r, 0) - 1 : 0)).tones === repeated(reachedAt(stations, numberAt(layout.rowStart, r, 0)) ? "d" : "m", commandAt(\result.commands, numberAt(\result.rowLineStart, r, 0) + (numberAt(layout.rowSize, r, 0) >= 1 ? numberAt(layout.rowSize, r, 0) - 1 : 0)).text.length)))
  //@ ensures forall(r: nat, r + 1 < layout.rowStart.length && !layout.narrow ==> (commandAt(\result.commands, numberAt(\result.rowEnd, r, 0)).kind === "put" && commandAt(\result.commands, numberAt(\result.rowEnd, r, 0)).track && commandAt(\result.commands, numberAt(\result.rowEnd, r, 0)).y === numberAt(layout.rowLine, r, 0) && commandAt(\result.commands, numberAt(\result.rowEnd, r, 0)).tones === repeated(reachedAt(stations, numberAt(layout.rowStart, r + 1, 0)) ? "d" : "m", commandAt(\result.commands, numberAt(\result.rowEnd, r, 0)).text.length)))
  //@ ensures \result.markStart >= 0 && \result.markStart + stations.length === \result.commands.length
  //@ ensures forall(i: nat, i < stations.length ==> (commandAt(\result.commands, \result.markStart + i).kind === "put" && !commandAt(\result.commands, \result.markStart + i).track && commandAt(\result.commands, \result.markStart + i).x === numberAt(layout.stationX, i, 0) && commandAt(\result.commands, \result.markStart + i).y === stationLine(layout, i) && commandAt(\result.commands, \result.markStart + i).text === stationMark(stations[i].status, ascii) && commandAt(\result.commands, \result.markStart + i).tones === statusTone(stations[i].status)))
  //@ ensures \result.labelStart >= 0 && \result.labelStart + stations.length <= \result.markStart
  //@ ensures forall(i: nat, i < stations.length ==> (commandAt(\result.commands, \result.labelStart + i).kind === "put" && !commandAt(\result.commands, \result.labelStart + i).track && commandAt(\result.commands, \result.labelStart + i).x === numberAt(layout.stationX, i, 0) && commandAt(\result.commands, \result.labelStart + i).y === stationLine(layout, i) + 1 && commandAt(\result.commands, \result.labelStart + i).text === cut(milestoneShortName(stations[i].milestone), labelRoom(width), ascii)))
  //@ ensures \result.noteStart === \result.labelStart + stations.length && \result.markStart === \result.noteStart + 4 * stations.length
  //@ ensures forall(i: nat, forall(k: nat, i < stations.length && k < 4 ==> (commandAt(\result.commands, \result.noteStart + 4 * i + k).kind === "put" && !commandAt(\result.commands, \result.noteStart + 4 * i + k).track && !commandAt(\result.commands, \result.noteStart + 4 * i + k).selected && commandAt(\result.commands, \result.noteStart + 4 * i + k).x === numberAt(layout.stationX, i, 0) && commandAt(\result.commands, \result.noteStart + 4 * i + k).y === stationLine(layout, i) + 2 + k && commandAt(\result.commands, \result.noteStart + 4 * i + k).text === (k < notesUnder(stations[i]) ? noteShown(stations[i], k, labelRoom(width), ascii) : "") && commandAt(\result.commands, \result.noteStart + 4 * i + k).tones === repeated(noteTone(stations[i], k), commandAt(\result.commands, \result.noteStart + 4 * i + k).text.length))))
  //@ ensures forall(c: nat, c < \result.commands.length ==> (\result.commands[c].selected <==> c === \result.selected))
  //@ ensures \result.selected < 0 ==> \result.selected === noStation
  //@ ensures \result.selected >= 0 ==> \result.selected < \result.commands.length
  //@ ensures \result.selected < \result.labelStart + stations.length
  //@ ensures (selStation >= 0 && selStation < stations.length) ==> \result.selected === \result.labelStart + selStation
  //@ ensures (!(selStation >= 0 && selStation < stations.length) && \result.selected >= 0) ==> (selMove >= 0 && \result.commands[\result.selected].kind === "put" && !\result.commands[\result.selected].track && \result.commands[\result.selected].y === numberAt(layout.moveLine, selMove, 0))
  //@ ensures (selMove >= 0 && selMove < moves.length && moves[selMove].from >= 0 && moves[selMove].from < stations.length) ==> \result.selected >= 0
  // The selected move's text is its words: a fold's or stub's text, cut to a stub's room, where the layout starts it, or a side track's label, whole, between its two stations
  //@ ensures (!(selStation >= 0 && selStation < stations.length) && \result.selected >= 0) ==> selMove < moves.length
  //@ ensures (!(selStation >= 0 && selStation < stations.length) && \result.selected >= 0 && selMove < moves.length && moveIsStub(layout, moves[selMove], selMove)) ==> (\result.commands[\result.selected].text === cut(moveTextFor(moves[selMove], moves[selMove].to >= 0 && moves[selMove].to < stations.length ? stations[moves[selMove].to].milestone : noStation, ascii), stubRoom(width), ascii) && \result.commands[\result.selected].x === numberAt(layout.moveStart, selMove, numberAt(layout.stationX, moves[selMove].from, 0)))
  //@ ensures (!(selStation >= 0 && selStation < stations.length) && \result.selected >= 0 && selMove < moves.length && !moveIsStub(layout, moves[selMove], selMove)) ==> (\result.commands[\result.selected].text === cut(trackLabel(moves[selMove].clock, ascii), mapGap - 1, ascii) && \result.commands[\result.selected].x > smaller(numberAt(layout.stationX, moves[selMove].from, 0), numberAt(layout.stationX, moves[selMove].to, 0)) && \result.commands[\result.selected].x + \result.commands[\result.selected].text.length <= larger(numberAt(layout.stationX, moves[selMove].from, 0), numberAt(layout.stationX, moves[selMove].to, 0)))
```

**Tests**

<details>
<summary>Scenario: a selected jump back along its row is drawn as its side track's label, whole</summary>

```gherkin
@test @proved @spotSelectedSideTrack
Scenario: a selected jump back along its row is drawn as its side track's label, whole
  Given intent done and the contracts now, and a selected jump back from the contracts to intent at 14:02, on one row
  When  metroDraw draws it
  Then  the selected command's text is " ↩ 14:02 "
```

</details>

<details>
<summary>Scenario: a selected side track is never drawn as any other text</summary>

```gherkin
@test @refuted @refuteSelectedSideTrack
Scenario: a selected side track is never drawn as any other text
  Given the same map
  When  a test claims the selected text is "XXXX"
  Then  LemmaScript refuses that claim
```

</details>

<details>
<summary>Scenario: a selected jump back to an earlier row is drawn as its stub, naming where it went and when</summary>

```gherkin
@test @proved @spotSelectedStub
Scenario: a selected jump back to an earlier row is drawn as its stub, naming where it went and when
  Given three stations on two rows, and a selected jump back from the reviewers to intent at 14:02
  When  metroDraw draws it
  Then  the selected command's text is "↩ to intent · 14:02"
```

</details>

<details>
<summary>Scenario: a selected stub never leaves out where it went</summary>

```gherkin
@test @refuted @refuteSelectedStub
Scenario: a selected stub never leaves out where it went
  Given the same map
  When  a test claims the selected text is "↩ to  · 14:02"
  Then  LemmaScript refuses that claim
```

</details>

Still open: does this contract survive the fourth review of metro-map.ts, which is in review and may change its contracts? Until someone answers, the plan assumes it stays as written here

</details>

## 23. `/pdd-graph`, `show --format graph`, `watch` → [`metroCompose`](https://github.com/githubnext/pdd-kit/blob/f2c6f4c3c6108fd137136c2a93e606ae44171930/packages/core/src/progress/metro-map.ts#L2331-L2344)

- **Description:** Writes the map's commands into rows of cells, each with its tone and owner, at a width and height.

### Formal Spec

<details>
<summary>Formal spec</summary>

[`metro-map.ts:2331-2344`](https://github.com/githubnext/pdd-kit/blob/f2c6f4c3c6108fd137136c2a93e606ae44171930/packages/core/src/progress/metro-map.ts#L2331-L2344)

```typescript
export function metroCompose(commands: MapCommand[], height: number, width: number, ascii: boolean, selected: number): MapCells {
  //@ requires height >= 0
  //@ requires forall(c: nat, c < commands.length && commands[c].selected ==> c === selected)
  //@ type c nat
  //@ type y nat
  // No row is wider than the width, and the map has its layout's height
  //@ ensures \result.cells.length === height && \result.tones.length === height && \result.owners.length === height
  //@ ensures forall(y: nat, y < \result.cells.length ==> (\result.cells[y].length <= (width > 0 ? width : 0) && \result.tones[y].length === \result.cells[y].length && \result.owners[y].length === \result.cells[y].length))
  // Unless parts overlap, every character a text writes stands in its cell, in its tone, owned by that text alone
  //@ ensures !\result.overlap ==> forall(c: nat, c < commands.length && commands[c].kind === "put" && !commands[c].track && commands[c].y >= 0 && commands[c].y < height && commands[c].x >= 0 ==> forall(k: nat, k < commands[c].text.length && plainCell(commands[c].text.slice(k, k + 1)) !== " " && commands[c].x + k < width ==> (cellAt(\result.cells, commands[c].y, commands[c].x + k) === plainCell(commands[c].text.slice(k, k + 1)) && cellAt(\result.tones, commands[c].y, commands[c].x + k) === paintCode(commands[c], k) && ownerAt(\result.owners, commands[c].y, commands[c].x + k) === c)))
  // Only the selected command is drawn in the selected tone
  //@ ensures forall(y: nat, forall(x: nat, y < \result.tones.length && x < \result.tones[y].length && \result.tones[y][x] === "S" ==> (selected >= 0 && selected < commands.length && commands[selected].y === y && commands[selected].x <= x && x < commands[selected].x + commands[selected].text.length)))
  // No cell holds a control character
  //@ ensures forall(y: nat, forall(x: nat, y < \result.cells.length && x < \result.cells[y].length ==> !isControl(\result.cells[y][x])))
```

</details>

### Invariants

<details>
<summary>No row is wider than the width, and the map has its layout's height</summary>

```mermaid
flowchart LR
  a["abcdef at width 3"] --> b["abc"]
```

**Caption:** A text longer than the width is cut at the width. The map has as many rows as its height, blank or not.

**Formal spec**

[`metro-map.ts:2331-2344`](https://github.com/githubnext/pdd-kit/blob/f2c6f4c3c6108fd137136c2a93e606ae44171930/packages/core/src/progress/metro-map.ts#L2331-L2344)

```typescript
export function metroCompose(commands: MapCommand[], height: number, width: number, ascii: boolean, selected: number): MapCells {
  //@ requires height >= 0
  //@ requires forall(c: nat, c < commands.length && commands[c].selected ==> c === selected)
  //@ type c nat
  //@ type y nat
  // No row is wider than the width, and the map has its layout's height
  //@ ensures \result.cells.length === height && \result.tones.length === height && \result.owners.length === height
  //@ ensures forall(y: nat, y < \result.cells.length ==> (\result.cells[y].length <= (width > 0 ? width : 0) && \result.tones[y].length === \result.cells[y].length && \result.owners[y].length === \result.cells[y].length))
  //@ ensures !\result.overlap ==> forall(c: nat, c < commands.length && commands[c].kind === "put" && !commands[c].track && commands[c].y >= 0 && commands[c].y < height && commands[c].x >= 0 ==> forall(k: nat, k < commands[c].text.length && plainCell(commands[c].text.slice(k, k + 1)) !== " " && commands[c].x + k < width ==> (cellAt(\result.cells, commands[c].y, commands[c].x + k) === plainCell(commands[c].text.slice(k, k + 1)) && cellAt(\result.tones, commands[c].y, commands[c].x + k) === paintCode(commands[c], k) && ownerAt(\result.owners, commands[c].y, commands[c].x + k) === c)))
  //@ ensures forall(y: nat, forall(x: nat, y < \result.tones.length && x < \result.tones[y].length && \result.tones[y][x] === "S" ==> (selected >= 0 && selected < commands.length && commands[selected].y === y && commands[selected].x <= x && x < commands[selected].x + commands[selected].text.length)))
  //@ ensures forall(y: nat, forall(x: nat, y < \result.cells.length && x < \result.cells[y].length ==> !isControl(\result.cells[y][x])))
```

**Tests**

<details>
<summary>Scenario: a text six columns wide, drawn at 3 columns, shows at most 3</summary>

```gherkin
@test @proved @spotRowCut
Scenario: a text six columns wide, drawn at 3 columns, shows at most 3
  Given the text abcdef at column 0, at 3 columns
  When  metroCompose writes it
  Then  the row has at most 3 cells
```

</details>

<details>
<summary>Scenario: a row is never wider than the width</summary>

```gherkin
@test @refuted @refuteRowCut
Scenario: a row is never wider than the width
  Given the same text at 3 columns
  When  a test claims the row has 6 cells
  Then  LemmaScript refuses that claim
```

</details>

<details>
<summary>Scenario: the map has as many lines as its layout's height, even where nothing is drawn</summary>

```gherkin
@test @proved @spotHeight
Scenario: the map has as many lines as its layout's height, even where nothing is drawn
  Given no command, height 3, at 40 columns
  When  metroCompose writes it
  Then  it returns 3 rows
```

</details>

<details>
<summary>Scenario: blank lines are never dropped</summary>

```gherkin
@test @refuted @refuteHeight
Scenario: blank lines are never dropped
  Given no command, height 3
  When  a test claims it returns 0 rows
  Then  LemmaScript refuses that claim
```

</details>

Still open: does this contract survive the fourth review of metro-map.ts, which is in review and may change its contracts? Until someone answers, the plan assumes it stays as written here

</details>

<details>
<summary>Unless parts overlap, every character a text writes stands in its cell, in its tone, owned by that text alone</summary>

```mermaid
flowchart LR
  a["ab put at column 1"] --> b["cell 1: a, cell 2: b"]
```

**Caption:** Each character stands in its own cell, in its tone, owned by its text, unless two parts overlap.

**Formal spec**

[`metro-map.ts:2331-2344`](https://github.com/githubnext/pdd-kit/blob/f2c6f4c3c6108fd137136c2a93e606ae44171930/packages/core/src/progress/metro-map.ts#L2331-L2344)

```typescript
export function metroCompose(commands: MapCommand[], height: number, width: number, ascii: boolean, selected: number): MapCells {
  //@ requires height >= 0
  //@ requires forall(c: nat, c < commands.length && commands[c].selected ==> c === selected)
  //@ type c nat
  //@ type y nat
  //@ ensures \result.cells.length === height && \result.tones.length === height && \result.owners.length === height
  //@ ensures forall(y: nat, y < \result.cells.length ==> (\result.cells[y].length <= (width > 0 ? width : 0) && \result.tones[y].length === \result.cells[y].length && \result.owners[y].length === \result.cells[y].length))
  // Unless parts overlap, every character a text writes stands in its cell, in its tone, owned by that text alone
  //@ ensures !\result.overlap ==> forall(c: nat, c < commands.length && commands[c].kind === "put" && !commands[c].track && commands[c].y >= 0 && commands[c].y < height && commands[c].x >= 0 ==> forall(k: nat, k < commands[c].text.length && plainCell(commands[c].text.slice(k, k + 1)) !== " " && commands[c].x + k < width ==> (cellAt(\result.cells, commands[c].y, commands[c].x + k) === plainCell(commands[c].text.slice(k, k + 1)) && cellAt(\result.tones, commands[c].y, commands[c].x + k) === paintCode(commands[c], k) && ownerAt(\result.owners, commands[c].y, commands[c].x + k) === c)))
  //@ ensures forall(y: nat, forall(x: nat, y < \result.tones.length && x < \result.tones[y].length && \result.tones[y][x] === "S" ==> (selected >= 0 && selected < commands.length && commands[selected].y === y && commands[selected].x <= x && x < commands[selected].x + commands[selected].text.length)))
  //@ ensures forall(y: nat, forall(x: nat, y < \result.cells.length && x < \result.cells[y].length ==> !isControl(\result.cells[y][x])))
```

**Tests**

<details>
<summary>Scenario: a text's character stands in its cell</summary>

```gherkin
@test @proved @spotOwnedCell
Scenario: a text's character stands in its cell
  Given the text ab put at column 1, at 10 columns
  When  metroCompose writes it
  Then  cell 2 holds b, unless parts overlap
```

</details>

<details>
<summary>Scenario: a text never misses its cell</summary>

```gherkin
@test @refuted @refuteOwnedCell
Scenario: a text never misses its cell
  Given the text ab at column 1
  When  a test claims the check returns 0
  Then  LemmaScript refuses that claim
```

</details>

<details>
<summary>Scenario: two texts on the same cell overlap, even when their characters are the same</summary>

```gherkin
@test @proved @spotSameCellOverlaps
Scenario: two texts on the same cell overlap, even when their characters are the same
  Given the text a twice at column 0
  When  metroCompose writes them
  Then  it reports an overlap
```

</details>

<details>
<summary>Scenario: the same glyphs never share a cell unreported</summary>

```gherkin
@test @refuted @refuteSameCellOverlaps
Scenario: the same glyphs never share a cell unreported
  Given the text a twice at column 0
  When  a test claims it reports none
  Then  LemmaScript refuses that claim
```

</details>

Still open: should a proof also rule out overlaps, or do the run-time check in metro.ts and the tests suffice? Until someone answers, the plan assumes the run-time check and the tests stand in for that proof

Still open: does this contract survive the fourth review of metro-map.ts, which is in review and may change its contracts? Until someone answers, the plan assumes it stays as written here

</details>

<details>
<summary>Only the selected command is drawn in the selected tone</summary>

```mermaid
flowchart LR
  a["a selected at 0, b at 2"] --> b["cell 0 selected, cell 2 muted"]
```

**Caption:** The selected tone stays on the selected command's own cells.

**Formal spec**

[`metro-map.ts:2331-2344`](https://github.com/githubnext/pdd-kit/blob/f2c6f4c3c6108fd137136c2a93e606ae44171930/packages/core/src/progress/metro-map.ts#L2331-L2344)

```typescript
export function metroCompose(commands: MapCommand[], height: number, width: number, ascii: boolean, selected: number): MapCells {
  //@ requires height >= 0
  //@ requires forall(c: nat, c < commands.length && commands[c].selected ==> c === selected)
  //@ type c nat
  //@ type y nat
  //@ ensures \result.cells.length === height && \result.tones.length === height && \result.owners.length === height
  //@ ensures forall(y: nat, y < \result.cells.length ==> (\result.cells[y].length <= (width > 0 ? width : 0) && \result.tones[y].length === \result.cells[y].length && \result.owners[y].length === \result.cells[y].length))
  //@ ensures !\result.overlap ==> forall(c: nat, c < commands.length && commands[c].kind === "put" && !commands[c].track && commands[c].y >= 0 && commands[c].y < height && commands[c].x >= 0 ==> forall(k: nat, k < commands[c].text.length && plainCell(commands[c].text.slice(k, k + 1)) !== " " && commands[c].x + k < width ==> (cellAt(\result.cells, commands[c].y, commands[c].x + k) === plainCell(commands[c].text.slice(k, k + 1)) && cellAt(\result.tones, commands[c].y, commands[c].x + k) === paintCode(commands[c], k) && ownerAt(\result.owners, commands[c].y, commands[c].x + k) === c)))
  // Only the selected command is drawn in the selected tone
  //@ ensures forall(y: nat, forall(x: nat, y < \result.tones.length && x < \result.tones[y].length && \result.tones[y][x] === "S" ==> (selected >= 0 && selected < commands.length && commands[selected].y === y && commands[selected].x <= x && x < commands[selected].x + commands[selected].text.length)))
  //@ ensures forall(y: nat, forall(x: nat, y < \result.cells.length && x < \result.cells[y].length ==> !isControl(\result.cells[y][x])))
```

**Tests**

<details>
<summary>Scenario: only the selected text is in the selected tone</summary>

```gherkin
@test @proved @spotSelectedToneOnlyThere
Scenario: only the selected text is in the selected tone
  Given the selected text a at column 0 and the text b at column 2
  When  metroCompose writes them
  Then  cell 2 isn't in the selected tone
```

</details>

<details>
<summary>Scenario: the selected tone never spills beside</summary>

```gherkin
@test @refuted @refuteSelectedToneOnlyThere
Scenario: the selected tone never spills beside
  Given the same texts
  When  a test claims the check returns 0
  Then  LemmaScript refuses that claim
```

</details>

Still open: does this contract survive the fourth review of metro-map.ts, which is in review and may change its contracts? Until someone answers, the plan assumes it stays as written here

</details>

<details>
<summary>No cell holds a control character</summary>

```mermaid
flowchart LR
  a["ESC in a text"] --> b["a cell that shows as itself"]
```

**Caption:** A control character never reaches a cell.

**Formal spec**

[`metro-map.ts:2331-2344`](https://github.com/githubnext/pdd-kit/blob/f2c6f4c3c6108fd137136c2a93e606ae44171930/packages/core/src/progress/metro-map.ts#L2331-L2344)

```typescript
export function metroCompose(commands: MapCommand[], height: number, width: number, ascii: boolean, selected: number): MapCells {
  //@ requires height >= 0
  //@ requires forall(c: nat, c < commands.length && commands[c].selected ==> c === selected)
  //@ type c nat
  //@ type y nat
  //@ ensures \result.cells.length === height && \result.tones.length === height && \result.owners.length === height
  //@ ensures forall(y: nat, y < \result.cells.length ==> (\result.cells[y].length <= (width > 0 ? width : 0) && \result.tones[y].length === \result.cells[y].length && \result.owners[y].length === \result.cells[y].length))
  //@ ensures !\result.overlap ==> forall(c: nat, c < commands.length && commands[c].kind === "put" && !commands[c].track && commands[c].y >= 0 && commands[c].y < height && commands[c].x >= 0 ==> forall(k: nat, k < commands[c].text.length && plainCell(commands[c].text.slice(k, k + 1)) !== " " && commands[c].x + k < width ==> (cellAt(\result.cells, commands[c].y, commands[c].x + k) === plainCell(commands[c].text.slice(k, k + 1)) && cellAt(\result.tones, commands[c].y, commands[c].x + k) === paintCode(commands[c], k) && ownerAt(\result.owners, commands[c].y, commands[c].x + k) === c)))
  //@ ensures forall(y: nat, forall(x: nat, y < \result.tones.length && x < \result.tones[y].length && \result.tones[y][x] === "S" ==> (selected >= 0 && selected < commands.length && commands[selected].y === y && commands[selected].x <= x && x < commands[selected].x + commands[selected].text.length)))
  // No cell holds a control character
  //@ ensures forall(y: nat, forall(x: nat, y < \result.cells.length && x < \result.cells[y].length ==> !isControl(\result.cells[y][x])))
```

**Tests**

<details>
<summary>Scenario: a control character in a text never reaches a cell</summary>

```gherkin
@test @proved @spotNoControlCell
Scenario: a control character in a text never reaches a cell
  Given the text ESC at column 0
  When  metroCompose writes it
  Then  the cell shows as itself
```

</details>

<details>
<summary>Scenario: a control character never reaches a cell</summary>

```gherkin
@test @refuted @refuteNoControlCell
Scenario: a control character never reaches a cell
  Given the text ESC at column 0
  When  a test claims the check returns 0
  Then  LemmaScript refuses that claim
```

</details>

Still open: does this contract survive the fourth review of metro-map.ts, which is in review and may change its contracts? Until someone answers, the plan assumes it stays as written here

</details>

## 24. `/pdd-graph`, `show --format graph`, `watch` → [`reached`](https://github.com/githubnext/pdd-kit/blob/f2c6f4c3c6108fd137136c2a93e606ae44171930/packages/core/src/progress/metro-map.ts#L285-L289)

- **Description:** Says whether the line has reached a station, so the line into it is solid.

### Formal Spec

<details>
<summary>Formal spec</summary>

[`metro-map.ts:285-289`](https://github.com/githubnext/pdd-kit/blob/f2c6f4c3c6108fd137136c2a93e606ae44171930/packages/core/src/progress/metro-map.ts#L285-L289)

```typescript
export function reached(stations: MapStation[], i: number): boolean {
  //@ type k nat
  // The line has reached a station that is done, now or stopped, and no station that is to do
  //@ ensures \result === (i >= 0 && i < stations.length && stations[i].status !== "to-do")
  //@ ensures \result === reachedAt(stations, i)
```

</details>

### Invariants

<details>
<summary>The line has reached a station that is done, now or stopped, and no station that is to do</summary>

```mermaid
flowchart LR
  a["✓"] === b["●"] === c["✗"] -.- d["○"]
```

**Caption:** The line runs solid into each station reached and dotted into each station still to do.

**Formal spec**

[`metro-map.ts:285-289`](https://github.com/githubnext/pdd-kit/blob/f2c6f4c3c6108fd137136c2a93e606ae44171930/packages/core/src/progress/metro-map.ts#L285-L289)

```typescript
export function reached(stations: MapStation[], i: number): boolean {
  //@ type k nat
  // The line has reached a station that is done, now or stopped, and no station that is to do
  //@ ensures \result === (i >= 0 && i < stations.length && stations[i].status !== "to-do")
  //@ ensures \result === reachedAt(stations, i)
```

**Tests**

<details>
<summary>Scenario: a stopped station was reached, so the line into it is solid</summary>

```gherkin
@test @proved @spotStoppedReached
Scenario: a stopped station was reached, so the line into it is solid
  Given security testing, stopped
  When  reached asks about it
  Then  it returns true
```

</details>

<details>
<summary>Scenario: a stopped station is never unreached</summary>

```gherkin
@test @refuted @refuteStoppedReached
Scenario: a stopped station is never unreached
  Given security testing, stopped
  When  a test claims it returns false
  Then  LemmaScript refuses that claim
```

</details>

Still open: does this contract survive the fourth review of metro-map.ts, which is in review and may change its contracts? Until someone answers, the plan assumes it stays as written here

</details>

## 25. `/pdd-graph`, `show --format graph`, `watch` → [`noteTexts`](https://github.com/githubnext/pdd-kit/blob/f2c6f4c3c6108fd137136c2a93e606ae44171930/packages/core/src/progress/metro-map.ts#L541-L551)

- **Description:** Gives the notes under a station, in order: the loop's tries, the redone count, the repairs, then may stop.

### Formal Spec

<details>
<summary>Formal spec</summary>

[`metro-map.ts:541-551`](https://github.com/githubnext/pdd-kit/blob/f2c6f4c3c6108fd137136c2a93e606ae44171930/packages/core/src/progress/metro-map.ts#L541-L551)

```typescript
export function noteTexts(station: MapStation, room: number, ascii: boolean): string[] {
  //@ type k nat
  // Each note stands under its station in order: the loop's, the redone count's, the repairs', then "may stop"
  //@ ensures \result.length === notesUnder(station)
  //@ ensures forall(k: nat, k < \result.length ==> \result[k] === noteShown(station, k, room, ascii))
  // ASCII changes only the symbols: both styles cut a note's words at the same point, beside the wider symbol
  //@ ensures forall(k: nat, k < \result.length && room - notePrefixRoom(station, k) >= 1 ==> \result[k] === notePrefix(station, k, ascii) + cut(noteWords(station, k), room - notePrefixRoom(station, k), ascii))
  // "May stop" is the last note under security testing that may still stop the run
  //@ ensures mayStop(station) ==> (\result.length > 0 && noteWords(station, \result.length - 1) === "may stop" && notePrefix(station, \result.length - 1, ascii) === "")
  // A note that fits its room is drawn whole
  //@ ensures forall(k: nat, k < \result.length && noteWords(station, k) !== "" && notePrefixRoom(station, k) + noteWords(station, k).length <= room ==> \result[k] === notePrefix(station, k, ascii) + noteWords(station, k))
```

</details>

### Invariants

<details>
<summary>Each note stands under its station in order: the loop's, the redone count's, the repairs', then "may stop"</summary>

```mermaid
flowchart TB
  s["● security"] --> a["⟲ try 2 of 10"] --> b["1 repair"] --> c["may stop"]
```

**Caption:** "may stop" is last, and only while security testing is to do or now.

**Formal spec**

[`metro-map.ts:541-551`](https://github.com/githubnext/pdd-kit/blob/f2c6f4c3c6108fd137136c2a93e606ae44171930/packages/core/src/progress/metro-map.ts#L541-L551)

```typescript
export function noteTexts(station: MapStation, room: number, ascii: boolean): string[] {
  //@ type k nat
  // Each note stands under its station in order: the loop's, the redone count's, the repairs', then "may stop"
  //@ ensures \result.length === notesUnder(station)
  //@ ensures forall(k: nat, k < \result.length ==> \result[k] === noteShown(station, k, room, ascii))
  //@ ensures forall(k: nat, k < \result.length && room - notePrefixRoom(station, k) >= 1 ==> \result[k] === notePrefix(station, k, ascii) + cut(noteWords(station, k), room - notePrefixRoom(station, k), ascii))
  //@ ensures mayStop(station) ==> (\result.length > 0 && noteWords(station, \result.length - 1) === "may stop" && notePrefix(station, \result.length - 1, ascii) === "")
  //@ ensures forall(k: nat, k < \result.length && noteWords(station, k) !== "" && notePrefixRoom(station, k) + noteWords(station, k).length <= room ==> \result[k] === notePrefix(station, k, ascii) + noteWords(station, k))
```

**Tests**

<details>
<summary>Scenario: security testing that is running may stop the run, and says so last</summary>

```gherkin
@test @proved @spotMayStop
Scenario: security testing that is running may stop the run, and says so last
  Given security testing, now
  When  noteTexts gives its notes
  Then  the last note is "may stop"
```

</details>

<details>
<summary>Scenario: running security testing never lacks may stop</summary>

```gherkin
@test @refuted @refuteMayStop
Scenario: running security testing never lacks may stop
  Given security testing, now
  When  a test claims the last note is ""
  Then  LemmaScript refuses that claim
```

</details>

<details>
<summary>Scenario: security testing that stopped the run has no notes</summary>

```gherkin
@test @proved @spotStoppedHasNoNotes
Scenario: security testing that stopped the run has no notes
  Given security testing, stopped, with no tries
  When  noteTexts gives its notes
  Then  it returns 0 notes
```

</details>

<details>
<summary>Scenario: stopped security testing never still may stop</summary>

```gherkin
@test @refuted @refuteStoppedHasNoNotes
Scenario: stopped security testing never still may stop
  Given security testing, stopped
  When  a test claims it returns 1 note
  Then  LemmaScript refuses that claim
```

</details>

<details>
<summary>Scenario: one repair is 1 repair, in the singular</summary>

```gherkin
@test @proved @spotOneRepair
Scenario: one repair is 1 repair, in the singular
  Given security testing, done, with one repair
  When  noteTexts gives its notes
  Then  the first note is "⇄ 1 repair"
```

</details>

<details>
<summary>Scenario: one repair is never in the plural</summary>

```gherkin
@test @refuted @refuteOneRepair
Scenario: one repair is never in the plural
  Given the same station
  When  a test claims the note is "⇄ 1 repairs"
  Then  LemmaScript refuses that claim
```

</details>

<details>
<summary>Scenario: two repairs are 2 repairs, in the plural</summary>

```gherkin
@test @proved @spotTwoRepairs
Scenario: two repairs are 2 repairs, in the plural
  Given security testing, done, with two repairs
  When  noteTexts gives its notes
  Then  the first note is "⇄ 2 repairs"
```

</details>

<details>
<summary>Scenario: two repairs are never in the singular</summary>

```gherkin
@test @refuted @refuteTwoRepairs
Scenario: two repairs are never in the singular
  Given the same station
  When  a test claims the note is "⇄ 2 repair"
  Then  LemmaScript refuses that claim
```

</details>

<details>
<summary>Scenario: a step done again six times says redone ×6</summary>

```gherkin
@test @proved @spotRedoneSix
Scenario: a step done again six times says redone ×6
  Given the contracts, done, redone six times
  When  noteTexts gives its notes
  Then  the first note is "redone ×6"
```

</details>

<details>
<summary>Scenario: the redone count is never off by one</summary>

```gherkin
@test @refuted @refuteRedoneSix
Scenario: the redone count is never off by one
  Given the same station
  When  a test claims the note is "redone ×7"
  Then  LemmaScript refuses that claim
```

</details>

<details>
<summary>Scenario: a running loop's try reads ⟲ 2 of 5 in Unicode, without the word try</summary>

```gherkin
@test @proved @spotTriesUnicode
Scenario: a running loop's try reads ⟲ 2 of 5 in Unicode, without the word try
  Given the reviewers, now, at try 2 of 5
  When  noteTexts gives its notes in Unicode
  Then  the first note is "⟲ 2 of 5"
```

</details>

<details>
<summary>Scenario: Unicode never keeps the word try</summary>

```gherkin
@test @refuted @refuteTriesUnicode
Scenario: Unicode never keeps the word try
  Given the same station
  When  a test claims the note is "⟲ try 2 of 5"
  Then  LemmaScript refuses that claim
```

</details>

<details>
<summary>Scenario: a running loop's try reads try 2 of 5 in ASCII</summary>

```gherkin
@test @proved @spotTriesAscii
Scenario: a running loop's try reads try 2 of 5 in ASCII
  Given the reviewers, now, at try 2 of 5
  When  noteTexts gives its notes in ASCII
  Then  the first note is "try 2 of 5"
```

</details>

<details>
<summary>Scenario: ASCII never drops the word try</summary>

```gherkin
@test @refuted @refuteTriesAscii
Scenario: ASCII never drops the word try
  Given the same station
  When  a test claims the note is "2 of 5"
  Then  LemmaScript refuses that claim
```

</details>

<details>
<summary>Scenario: one repair is drawn in the singular, and more in the plural</summary>

```gherkin
@unit @passed
Scenario: one repair is drawn in the singular, and more in the plural
  Given runs with one and with two repairs
  When  metroRows draws them
  Then  the notes read 1 repair and 2 repairs
```

</details>

Still open: does this contract survive the fourth review of metro-map.ts, which is in review and may change its contracts? Until someone answers, the plan assumes it stays as written here

</details>

<details>
<summary>ASCII changes only the symbols: both styles cut a note's words at the same point, beside the wider symbol</summary>

```mermaid
flowchart LR
  w["10 of 10"] --> c["cut beside the wider symbol, try ␣"] --> u["⟲ 10 of …"]
  c --> a["try 10 of ."]
```

**Caption:** Unicode and ASCII keep the same words: a note too long for its room is cut at the same point in both styles.

**Formal spec**

[`metro-map.ts:541-551`](https://github.com/githubnext/pdd-kit/blob/f2c6f4c3c6108fd137136c2a93e606ae44171930/packages/core/src/progress/metro-map.ts#L541-L551)

```typescript
export function noteTexts(station: MapStation, room: number, ascii: boolean): string[] {
  //@ type k nat
  //@ ensures \result.length === notesUnder(station)
  //@ ensures forall(k: nat, k < \result.length ==> \result[k] === noteShown(station, k, room, ascii))
  // ASCII changes only the symbols: both styles cut a note's words at the same point, beside the wider symbol
  //@ ensures forall(k: nat, k < \result.length && room - notePrefixRoom(station, k) >= 1 ==> \result[k] === notePrefix(station, k, ascii) + cut(noteWords(station, k), room - notePrefixRoom(station, k), ascii))
  //@ ensures mayStop(station) ==> (\result.length > 0 && noteWords(station, \result.length - 1) === "may stop" && notePrefix(station, \result.length - 1, ascii) === "")
  //@ ensures forall(k: nat, k < \result.length && noteWords(station, k) !== "" && notePrefixRoom(station, k) + noteWords(station, k).length <= room ==> \result[k] === notePrefix(station, k, ascii) + noteWords(station, k))
```

**Tests**

<details>
<summary>Scenario: the tenth try of ten, in 11 columns, keeps 10 of and cuts the rest in Unicode</summary>

```gherkin
@test @proved @spotTenthTryUnicode
Scenario: the tenth try of ten, in 11 columns, keeps 10 of and cuts the rest in Unicode
  Given security testing, now, at try 10 of 10
  When  noteTexts gives its notes in Unicode in 11 columns
  Then  the first note is "⟲ 10 of …"
```

</details>

<details>
<summary>Scenario: Unicode never keeps words that ASCII cuts</summary>

```gherkin
@test @refuted @refuteTenthTryUnicode
Scenario: Unicode never keeps words that ASCII cuts
  Given the same station
  When  a test claims the note is "⟲ 10 of 10"
  Then  LemmaScript refuses that claim
```

</details>

<details>
<summary>Scenario: in ASCII the same note cuts its words at the same point</summary>

```gherkin
@test @proved @spotTenthTryAscii
Scenario: in ASCII the same note cuts its words at the same point
  Given the same station
  When  noteTexts gives its notes in ASCII in 11 columns
  Then  the first note is "try 10 of ."
```

</details>

<details>
<summary>Scenario: ASCII never drops the try cap without showing the cut</summary>

```gherkin
@test @refuted @refuteTenthTryAscii
Scenario: ASCII never drops the try cap without showing the cut
  Given the same station
  When  a test claims the note is "try 10 of"
  Then  LemmaScript refuses that claim
```

</details>

<details>
<summary>Scenario: the tenth security try keeps the same words in ASCII as in Unicode, cut at the same point</summary>

```gherkin
@unit @passed
Scenario: the tenth security try keeps the same words in ASCII as in Unicode, cut at the same point
  Given a parsed run on its tenth security try after nine repairs
  When  metroRows draws it at 100 columns in both styles
  Then  the notes read ⟲ 10 of … and try 10 of ., with the same repairs and may stop
```

</details>

Still open: does this contract survive the fourth review of metro-map.ts, which is in review and may change its contracts? Until someone answers, the plan assumes it stays as written here

</details>

<details>
<summary>"May stop" is the last note under security testing that may still stop the run</summary>

```mermaid
flowchart TB
  s["● security"] --> a["⟲ 2 of 10"] --> b["⇄ 1 repair"] --> c["may stop, last"]
```

**Caption:** While security testing is to do or now, its last note is "may stop", with no symbol.

**Formal spec**

[`metro-map.ts:541-551`](https://github.com/githubnext/pdd-kit/blob/f2c6f4c3c6108fd137136c2a93e606ae44171930/packages/core/src/progress/metro-map.ts#L541-L551)

```typescript
export function noteTexts(station: MapStation, room: number, ascii: boolean): string[] {
  //@ type k nat
  //@ ensures \result.length === notesUnder(station)
  //@ ensures forall(k: nat, k < \result.length ==> \result[k] === noteShown(station, k, room, ascii))
  //@ ensures forall(k: nat, k < \result.length && room - notePrefixRoom(station, k) >= 1 ==> \result[k] === notePrefix(station, k, ascii) + cut(noteWords(station, k), room - notePrefixRoom(station, k), ascii))
  // "May stop" is the last note under security testing that may still stop the run
  //@ ensures mayStop(station) ==> (\result.length > 0 && noteWords(station, \result.length - 1) === "may stop" && notePrefix(station, \result.length - 1, ascii) === "")
  //@ ensures forall(k: nat, k < \result.length && noteWords(station, k) !== "" && notePrefixRoom(station, k) + noteWords(station, k).length <= room ==> \result[k] === notePrefix(station, k, ascii) + noteWords(station, k))
```

**Tests**

<details>
<summary>Scenario: security testing that is running may stop the run, and says so last</summary>

```gherkin
@test @proved @spotMayStop
Scenario: security testing that is running may stop the run, and says so last
  Given security testing, now
  When  noteTexts gives its notes
  Then  the last note is "may stop"
```

</details>

<details>
<summary>Scenario: running security testing after a repair draws its third note, may stop, on the third line under its label</summary>

```gherkin
@test @proved @spotMayStopThird
Scenario: running security testing after a repair draws its third note, may stop, on the third line under its label
  Given security testing, now, at try 2 of 10, after one repair
  When  metroDraw draws it
  Then  its third note command reads "may stop"
```

</details>

Still open: does this contract survive the fourth review of metro-map.ts, which is in review and may change its contracts? Until someone answers, the plan assumes it stays as written here

</details>

<details>
<summary>A note that fits its room is drawn whole</summary>

```mermaid
flowchart LR
  n["⇄ 2 repairs"] --> f{"fits its room?"} -- yes --> w["drawn whole"]
```

**Caption:** A note is cut only when it doesn't fit.

**Formal spec**

[`metro-map.ts:541-551`](https://github.com/githubnext/pdd-kit/blob/f2c6f4c3c6108fd137136c2a93e606ae44171930/packages/core/src/progress/metro-map.ts#L541-L551)

```typescript
export function noteTexts(station: MapStation, room: number, ascii: boolean): string[] {
  //@ type k nat
  //@ ensures \result.length === notesUnder(station)
  //@ ensures forall(k: nat, k < \result.length ==> \result[k] === noteShown(station, k, room, ascii))
  //@ ensures forall(k: nat, k < \result.length && room - notePrefixRoom(station, k) >= 1 ==> \result[k] === notePrefix(station, k, ascii) + cut(noteWords(station, k), room - notePrefixRoom(station, k), ascii))
  //@ ensures mayStop(station) ==> (\result.length > 0 && noteWords(station, \result.length - 1) === "may stop" && notePrefix(station, \result.length - 1, ascii) === "")
  // A note that fits its room is drawn whole
  //@ ensures forall(k: nat, k < \result.length && noteWords(station, k) !== "" && notePrefixRoom(station, k) + noteWords(station, k).length <= room ==> \result[k] === notePrefix(station, k, ascii) + noteWords(station, k))
```

**Tests**

<details>
<summary>Scenario: one repair is 1 repair, in the singular</summary>

```gherkin
@test @proved @spotOneRepair
Scenario: one repair is 1 repair, in the singular
  Given security testing, done, after one repair
  When  noteTexts gives its notes
  Then  the first note is "⇄ 1 repair"
```

</details>

<details>
<summary>Scenario: two repairs are 2 repairs, in the plural</summary>

```gherkin
@test @proved @spotTwoRepairs
Scenario: two repairs are 2 repairs, in the plural
  Given security testing, done, after two repairs
  When  noteTexts gives its notes
  Then  the first note is "⇄ 2 repairs"
```

</details>

Still open: does this contract survive the fourth review of metro-map.ts, which is in review and may change its contracts? Until someone answers, the plan assumes it stays as written here

</details>

## 26. `/pdd-graph`, `show --format graph`, `watch` → [`noteTones`](https://github.com/githubnext/pdd-kit/blob/f2c6f4c3c6108fd137136c2a93e606ae44171930/packages/core/src/progress/metro-map.ts#L566-L572)

- **Description:** Gives each note's tone: the now tone for a running loop's tries, muted for every other note.

### Formal Spec

<details>
<summary>Formal spec</summary>

[`metro-map.ts:566-572`](https://github.com/githubnext/pdd-kit/blob/f2c6f4c3c6108fd137136c2a93e606ae44171930/packages/core/src/progress/metro-map.ts#L566-L572)

```typescript
export function noteTones(station: MapStation): string[] {
  //@ type k nat
  // A running loop's tries are in the now tone, and every other note is muted
  //@ ensures \result.length === notesUnder(station)
  //@ ensures forall(k: nat, k < \result.length ==> \result[k] === noteTone(station, k))
  //@ ensures station.tries !== "" ==> (\result.length > 0 && \result[0] === (station.status === "now" ? "n" : "m"))
  //@ ensures forall(k: nat, k < \result.length && (k > 0 || station.tries === "") ==> \result[k] === "m")
```

</details>

### Invariants

<details>
<summary>A running loop's tries are in the now tone, and every other note is muted</summary>

```mermaid
flowchart LR
  a["⟲ try 2 of 5: now tone"]
  b["2 tries: muted"]
```

**Caption:** Only tries under way stand out.

**Formal spec**

[`metro-map.ts:566-572`](https://github.com/githubnext/pdd-kit/blob/f2c6f4c3c6108fd137136c2a93e606ae44171930/packages/core/src/progress/metro-map.ts#L566-L572)

```typescript
export function noteTones(station: MapStation): string[] {
  //@ type k nat
  // A running loop's tries are in the now tone, and every other note is muted
  //@ ensures \result.length === notesUnder(station)
  //@ ensures forall(k: nat, k < \result.length ==> \result[k] === noteTone(station, k))
  //@ ensures station.tries !== "" ==> (\result.length > 0 && \result[0] === (station.status === "now" ? "n" : "m"))
  //@ ensures forall(k: nat, k < \result.length && (k > 0 || station.tries === "") ==> \result[k] === "m")
```

**Tests**

<details>
<summary>Scenario: a finished loop's tries are dim</summary>

```gherkin
@test @proved @spotFinishedTriesTone
Scenario: a finished loop's tries are dim
  Given the reviewers, done, after 2 tries
  When  noteTones gives the tones
  Then  the first tone is "m", muted
```

</details>

<details>
<summary>Scenario: finished tries are never in the now tone</summary>

```gherkin
@test @refuted @refuteFinishedTriesTone
Scenario: finished tries are never in the now tone
  Given the reviewers, done, after 2 tries
  When  a test claims the first tone is "n"
  Then  LemmaScript refuses that claim
```

</details>

Still open: does this contract survive the fourth review of metro-map.ts, which is in review and may change its contracts? Until someone answers, the plan assumes it stays as written here

</details>

## 27. `/pdd-graph`, `show --format graph`, `watch` → [`turnInto`](https://github.com/githubnext/pdd-kit/blob/f2c6f4c3c6108fd137136c2a93e606ae44171930/packages/core/src/progress/metro-map.ts#L1593-L1597)

- **Description:** Draws the turn from one row's end down into the next row, in its tone.

### Formal Spec

<details>
<summary>Formal spec</summary>

[`metro-map.ts:1593-1597`](https://github.com/githubnext/pdd-kit/blob/f2c6f4c3c6108fd137136c2a93e606ae44171930/packages/core/src/progress/metro-map.ts#L1593-L1597)

```typescript
export function turnInto(stations: MapStation[], layout: MetroLayout, r: number, ascii: boolean): MapCommand[] {
  //@ requires r >= 0
  //@ ensures (r >= 1 && !layout.narrow) ==> (\result.length >= 1 && \result[0].y === numberAt(layout.rowLine, r, 0))
  // The turn is in the done tone exactly when the run reached the row's first station
  //@ ensures forall(c: nat, c < \result.length ==> (\result[c].kind === "put" && \result[c].track && !\result[c].selected && \result[c].tones === repeated(reachedAt(stations, numberAt(layout.rowStart, r, 0)) ? "d" : "m", \result[c].text.length)))
```

</details>

### Invariants

<details>
<summary>The turn is in the done tone exactly when the run reached the row's first station</summary>

```mermaid
flowchart TB
  a["row 0 ends"] -- "done tone when the next row's first station is reached" --> b["row 1 starts"]
```

**Caption:** A turn the run travelled is solid in the done tone down to its last connector; one ahead is muted.

**Formal spec**

[`metro-map.ts:1593-1597`](https://github.com/githubnext/pdd-kit/blob/f2c6f4c3c6108fd137136c2a93e606ae44171930/packages/core/src/progress/metro-map.ts#L1593-L1597)

```typescript
export function turnInto(stations: MapStation[], layout: MetroLayout, r: number, ascii: boolean): MapCommand[] {
  //@ requires r >= 0
  //@ ensures (r >= 1 && !layout.narrow) ==> (\result.length >= 1 && \result[0].y === numberAt(layout.rowLine, r, 0))
  // The turn is in the done tone exactly when the run reached the row's first station
  //@ ensures forall(c: nat, c < \result.length ==> (\result[c].kind === "put" && \result[c].track && !\result[c].selected && \result[c].tones === repeated(reachedAt(stations, numberAt(layout.rowStart, r, 0)) ? "d" : "m", \result[c].text.length)))
```

**Tests**

<details>
<summary>Scenario: the turn into a row whose first station the run reached is done down to its last connector</summary>

```gherkin
@test @proved @spotTravelledTurnTone
Scenario: the turn into a row whose first station the run reached is done down to its last connector
  Given intent and the contracts done on row 0, the reviewers now on row 1
  When  turnInto draws the turn into row 1
  Then  its last connector is all in the done tone
```

</details>

<details>
<summary>Scenario: a travelled turn is never muted</summary>

```gherkin
@test @refuted @refuteTravelledTurnTone
Scenario: a travelled turn is never muted
  Given the same map
  When  a test claims the check returns 0
  Then  LemmaScript refuses that claim
```

</details>

<details>
<summary>Scenario: the turn into a row the run reached is done down to its last connector</summary>

```gherkin
@unit @passed
Scenario: the turn into a row the run reached is done down to its last connector
  Given a run past the first turn
  When  metroRows draws it
  Then  the turn is in the done tone
```

</details>

Still open: does this contract survive the fourth review of metro-map.ts, which is in review and may change its contracts? Until someone answers, the plan assumes it stays as written here

</details>

## 28. `/pdd-graph`, `show --format graph`, `watch` → [`mapTexts`](https://github.com/githubnext/pdd-kit/blob/f2c6f4c3c6108fd137136c2a93e606ae44171930/packages/core/src/progress/metro-map.ts#L648-L664)

- **Description:** Gives every text of the map for a width and a style: the labels, the notes, the stage tags and the moves' texts.

### Formal Spec

<details>
<summary>Formal spec</summary>

[`metro-map.ts:648-664`](https://github.com/githubnext/pdd-kit/blob/f2c6f4c3c6108fd137136c2a93e606ae44171930/packages/core/src/progress/metro-map.ts#L648-L664)

```typescript
export function mapTexts(stations: MapStation[], moves: MapMove[], tags: MapTag[], width: number, ascii: boolean): MapTexts {
  //@ type i nat
  // Each station's label is its milestone's short name, cut to its room
  //@ ensures \result.labels.length === stations.length
  //@ ensures forall(i: nat, i < stations.length ==> textAt(\result.labels, i) === cut(milestoneShortName(stations[i].milestone), labelRoom(width), ascii))
  // Each stage tag keeps the same words in both styles: its name is cut beside the wider of the two marks
  //@ ensures \result.tags.length === tags.length
  //@ ensures forall(t: nat, t < tags.length ==> textAt(\result.tags, t) === tagText(tags[t], labelRoom(width), ascii))
  // Each station's notes, in order, each cut to the label's room at the same point in both styles, with their tones
  //@ ensures \result.notes.length === stations.length && \result.noteTones.length === stations.length
  //@ ensures forall(i: nat, i < stations.length ==> (rowAt(\result.notes, i).length === notesUnder(stations[i]) && rowAt(\result.noteTones, i).length === notesUnder(stations[i])))
  //@ ensures forall(i: nat, forall(k: nat, i < stations.length && k < notesUnder(stations[i]) ==> (textAt(rowAt(\result.notes, i), k) === noteShown(stations[i], k, labelRoom(width), ascii) && textAt(rowAt(\result.noteTones, i), k) === noteTone(stations[i], k))))
  // Each move's text names the milestone of the station it went back to, cut to a stub's room
  //@ ensures \result.moves.length === moves.length
  //@ ensures forall(k: nat, k < moves.length ==> textAt(\result.moves, k) === cut(moveTextFor(moves[k], moves[k].to >= 0 && moves[k].to < stations.length ? stations[moves[k].to].milestone : noStation, ascii), stubRoom(width), ascii))
  //@ type t nat
  //@ type k nat
```

</details>

### Invariants

<details>
<summary>Each station's label is its milestone's short name, cut to its room</summary>

```mermaid
flowchart LR
  n["contracts"] --> r{"fits its room?"} -- yes --> k["contracts"]
  r -- no --> c["contr…"]
```

**Caption:** A label is its station's short name, cut with an ellipsis when its room is short.

**Formal spec**

[`metro-map.ts:648-664`](https://github.com/githubnext/pdd-kit/blob/f2c6f4c3c6108fd137136c2a93e606ae44171930/packages/core/src/progress/metro-map.ts#L648-L664)

```typescript
export function mapTexts(stations: MapStation[], moves: MapMove[], tags: MapTag[], width: number, ascii: boolean): MapTexts {
  //@ type i nat
  // Each station's label is its milestone's short name, cut to its room
  //@ ensures \result.labels.length === stations.length
  //@ ensures forall(i: nat, i < stations.length ==> textAt(\result.labels, i) === cut(milestoneShortName(stations[i].milestone), labelRoom(width), ascii))
  //@ ensures \result.tags.length === tags.length
  //@ ensures forall(t: nat, t < tags.length ==> textAt(\result.tags, t) === tagText(tags[t], labelRoom(width), ascii))
  //@ ensures \result.notes.length === stations.length && \result.noteTones.length === stations.length
  //@ ensures forall(i: nat, i < stations.length ==> (rowAt(\result.notes, i).length === notesUnder(stations[i]) && rowAt(\result.noteTones, i).length === notesUnder(stations[i])))
  //@ ensures forall(i: nat, forall(k: nat, i < stations.length && k < notesUnder(stations[i]) ==> (textAt(rowAt(\result.notes, i), k) === noteShown(stations[i], k, labelRoom(width), ascii) && textAt(rowAt(\result.noteTones, i), k) === noteTone(stations[i], k))))
  //@ ensures \result.moves.length === moves.length
  //@ ensures forall(k: nat, k < moves.length ==> textAt(\result.moves, k) === cut(moveTextFor(moves[k], moves[k].to >= 0 && moves[k].to < stations.length ? stations[moves[k].to].milestone : noStation, ascii), stubRoom(width), ascii))
  //@ type t nat
  //@ type k nat
```

**Tests**

<details>
<summary>Scenario: ASCII changes only the symbols: at every width both styles draw the same lines, with each item in the same place</summary>

```gherkin
@unit @passed
Scenario: ASCII changes only the symbols: at every width both styles draw the same lines, with each item in the same place
  Given the metro fixture runs
  When  metroRows draws both styles at every width
  Then  the labels stand in the same places in both styles
```

</details>

Still open: does this contract survive the fourth review of metro-map.ts, which is in review and may change its contracts? Until someone answers, the plan assumes it stays as written here

</details>

<details>
<summary>Each stage tag keeps the same words in both styles: its name is cut beside the wider of the two marks</summary>

```mermaid
flowchart LR
  u["✓ P…"] --- a["[x] P."]
```

**Caption:** A tag's name is cut beside the wider of its Unicode and ASCII marks, so both styles keep the same words, or no name when none fits.

**Formal spec**

[`metro-map.ts:648-664`](https://github.com/githubnext/pdd-kit/blob/f2c6f4c3c6108fd137136c2a93e606ae44171930/packages/core/src/progress/metro-map.ts#L648-L664)

```typescript
export function mapTexts(stations: MapStation[], moves: MapMove[], tags: MapTag[], width: number, ascii: boolean): MapTexts {
  //@ type i nat
  //@ ensures \result.labels.length === stations.length
  //@ ensures forall(i: nat, i < stations.length ==> textAt(\result.labels, i) === cut(milestoneShortName(stations[i].milestone), labelRoom(width), ascii))
  // Each stage tag keeps the same words in both styles: its name is cut beside the wider of the two marks
  //@ ensures \result.tags.length === tags.length
  //@ ensures forall(t: nat, t < tags.length ==> textAt(\result.tags, t) === tagText(tags[t], labelRoom(width), ascii))
  //@ ensures \result.notes.length === stations.length && \result.noteTones.length === stations.length
  //@ ensures forall(i: nat, i < stations.length ==> (rowAt(\result.notes, i).length === notesUnder(stations[i]) && rowAt(\result.noteTones, i).length === notesUnder(stations[i])))
  //@ ensures forall(i: nat, forall(k: nat, i < stations.length && k < notesUnder(stations[i]) ==> (textAt(rowAt(\result.notes, i), k) === noteShown(stations[i], k, labelRoom(width), ascii) && textAt(rowAt(\result.noteTones, i), k) === noteTone(stations[i], k))))
  //@ ensures \result.moves.length === moves.length
  //@ ensures forall(k: nat, k < moves.length ==> textAt(\result.moves, k) === cut(moveTextFor(moves[k], moves[k].to >= 0 && moves[k].to < stations.length ? stations[moves[k].to].milestone : noStation, ascii), stubRoom(width), ascii))
  //@ type t nat
  //@ type k nat
```

**Tests**

<details>
<summary>Scenario: at 10 columns a done stage named Plan keeps the same words in Unicode as in ASCII</summary>

```gherkin
@test @proved @spotTagWordsUnicode
Scenario: at 10 columns a done stage named Plan keeps the same words in Unicode as in ASCII
  Given a done Plan tag at 10 columns
  When  mapTexts writes it in Unicode
  Then  it reads "✓ P…"
```

</details>

<details>
<summary>Scenario: Unicode never keeps more words than ASCII</summary>

```gherkin
@test @refuted @refuteTagWordsUnicode
Scenario: Unicode never keeps more words than ASCII
  Given the same tag
  When  a test claims it reads "✓ Plan"
  Then  LemmaScript refuses that claim
```

</details>

<details>
<summary>Scenario: at 10 columns the same stage keeps its first letter in ASCII too</summary>

```gherkin
@test @proved @spotTagWordsAscii
Scenario: at 10 columns the same stage keeps its first letter in ASCII too
  Given a done Plan tag at 10 columns
  When  mapTexts writes it in ASCII
  Then  it reads "[x] P."
```

</details>

<details>
<summary>Scenario: ASCII never drops the name</summary>

```gherkin
@test @refuted @refuteTagWordsAscii
Scenario: ASCII never drops the name
  Given the same tag
  When  a test claims it reads "[x]"
  Then  LemmaScript refuses that claim
```

</details>

<details>
<summary>Scenario: a stage tag keeps the same words in ASCII as in Unicode, at every width</summary>

```gherkin
@unit @passed
Scenario: a stage tag keeps the same words in ASCII as in Unicode, at every width
  Given a finished plan
  When  metroRows draws its first row at every width
  Then  both styles keep the same stage words
```

</details>

Still open: does this contract survive the fourth review of metro-map.ts, which is in review and may change its contracts? Until someone answers, the plan assumes it stays as written here

</details>

<details>
<summary>Each station's notes, in order, each cut to the label's room at the same point in both styles, with their tones</summary>

```mermaid
flowchart LR
  s["station i"] --> n["its notes, in order"] --> c["each cut to the label's room"] --> t["each with its tone"]
```

**Caption:** The map's texts hold each station's notes, cut at the same point in both styles.

**Formal spec**

[`metro-map.ts:648-664`](https://github.com/githubnext/pdd-kit/blob/f2c6f4c3c6108fd137136c2a93e606ae44171930/packages/core/src/progress/metro-map.ts#L648-L664)

```typescript
export function mapTexts(stations: MapStation[], moves: MapMove[], tags: MapTag[], width: number, ascii: boolean): MapTexts {
  //@ type i nat
  //@ ensures \result.labels.length === stations.length
  //@ ensures forall(i: nat, i < stations.length ==> textAt(\result.labels, i) === cut(milestoneShortName(stations[i].milestone), labelRoom(width), ascii))
  //@ ensures \result.tags.length === tags.length
  //@ ensures forall(t: nat, t < tags.length ==> textAt(\result.tags, t) === tagText(tags[t], labelRoom(width), ascii))
  // Each station's notes, in order, each cut to the label's room at the same point in both styles, with their tones
  //@ ensures \result.notes.length === stations.length && \result.noteTones.length === stations.length
  //@ ensures forall(i: nat, i < stations.length ==> (rowAt(\result.notes, i).length === notesUnder(stations[i]) && rowAt(\result.noteTones, i).length === notesUnder(stations[i])))
  //@ ensures forall(i: nat, forall(k: nat, i < stations.length && k < notesUnder(stations[i]) ==> (textAt(rowAt(\result.notes, i), k) === noteShown(stations[i], k, labelRoom(width), ascii) && textAt(rowAt(\result.noteTones, i), k) === noteTone(stations[i], k))))
  //@ ensures \result.moves.length === moves.length
  //@ ensures forall(k: nat, k < moves.length ==> textAt(\result.moves, k) === cut(moveTextFor(moves[k], moves[k].to >= 0 && moves[k].to < stations.length ? stations[moves[k].to].milestone : noStation, ascii), stubRoom(width), ascii))
  //@ type t nat
  //@ type k nat
```

**Tests**

<details>
<summary>Scenario: the tenth security try keeps the same words in ASCII as in Unicode, cut at the same point</summary>

```gherkin
@unit @passed
Scenario: the tenth security try keeps the same words in ASCII as in Unicode, cut at the same point
  Given a parsed run on its tenth security try after nine repairs
  When  metroRows draws it at 100 columns in both styles
  Then  the notes keep the same words in both styles
```

</details>

Still open: does this contract survive the fourth review of metro-map.ts, which is in review and may change its contracts? Until someone answers, the plan assumes it stays as written here

</details>

<details>
<summary>Each move's text names the milestone of the station it went back to, cut to a stub's room</summary>

```mermaid
flowchart LR
  m["move back to station 0"] --> t["↩ to intent · 14:02"]
```

**Caption:** A move's text names its target's milestone, which every move that isn't a fold has.

**Formal spec**

[`metro-map.ts:648-664`](https://github.com/githubnext/pdd-kit/blob/f2c6f4c3c6108fd137136c2a93e606ae44171930/packages/core/src/progress/metro-map.ts#L648-L664)

```typescript
export function mapTexts(stations: MapStation[], moves: MapMove[], tags: MapTag[], width: number, ascii: boolean): MapTexts {
  //@ type i nat
  //@ ensures \result.labels.length === stations.length
  //@ ensures forall(i: nat, i < stations.length ==> textAt(\result.labels, i) === cut(milestoneShortName(stations[i].milestone), labelRoom(width), ascii))
  //@ ensures \result.tags.length === tags.length
  //@ ensures forall(t: nat, t < tags.length ==> textAt(\result.tags, t) === tagText(tags[t], labelRoom(width), ascii))
  //@ ensures \result.notes.length === stations.length && \result.noteTones.length === stations.length
  //@ ensures forall(i: nat, i < stations.length ==> (rowAt(\result.notes, i).length === notesUnder(stations[i]) && rowAt(\result.noteTones, i).length === notesUnder(stations[i])))
  //@ ensures forall(i: nat, forall(k: nat, i < stations.length && k < notesUnder(stations[i]) ==> (textAt(rowAt(\result.notes, i), k) === noteShown(stations[i], k, labelRoom(width), ascii) && textAt(rowAt(\result.noteTones, i), k) === noteTone(stations[i], k))))
  // Each move's text names the milestone of the station it went back to, cut to a stub's room
  //@ ensures \result.moves.length === moves.length
  //@ ensures forall(k: nat, k < moves.length ==> textAt(\result.moves, k) === cut(moveTextFor(moves[k], moves[k].to >= 0 && moves[k].to < stations.length ? stations[moves[k].to].milestone : noStation, ascii), stubRoom(width), ascii))
  //@ type t nat
  //@ type k nat
```

**Tests**

<details>
<summary>Scenario: a station that isn't one of the eight milestones is left out, with its selection</summary>

```gherkin
@unit @passed
Scenario: a station that isn't one of the eight milestones is left out, with its selection
  Given a plan with intent and a station of milestone 8, selected
  When  the adapter reads it and metroRows draws it
  Then  the map has one station and nothing selected
```

</details>

Still open: does this contract survive the fourth review of metro-map.ts, which is in review and may change its contracts? Until someone answers, the plan assumes it stays as written here

</details>

# Glossary

<details>
<summary>Glossary</summary>

Shared vocabulary for humans and agents.

## The map

**Metro map**:
The /pdd-graph drawing that shows a plan's eight **milestones** as **stations** on one line, which **snakes** down the map when the width is short.
_Avoid_: graph, chart

**Milestone**:
One of a plan's eight stages, numbered 0 to 7: intent, contracts, reviewers, plan, approval, code+proof, security and ship.
_Avoid_: phase, step

**Station**:
A **milestone** drawn on the line: its mark, such as `●`, with its **label** under it, such as `reviewers`, and its **notes** below that.
_Avoid_: node, stop

**Row**:
One run of **stations** across the map. Rows count from 0. With 3 stations a row, row 2 holds stations 6 and 7: security and ship.
_Avoid_: line, lane

**Snake order**:
The order a reader follows the line: row 0 left to right, row 1 right to left, row 2 left to right, and so on.
_Avoid_: zigzag, boustrophedon

**perRow**:
How many **stations** each **row** holds, such as 3. The last row may hold fewer.
_Avoid_: columns, width

**perRowChoice**:
Choice `j` of **perRow**, most first. Choices 0 to 6 are 8, 6, 5, 4, 3, 2 and 1, and any later index holds 0, which is no choice. `perRowChoice(1)` is 6.
_Avoid_: option

**fits**:
For each choice `j`, whether the map fits the width with **perRowChoice** `j` stations a row, such as `[false, true]`. metro.ts works it out with **fitsWidth**.
_Avoid_: fit flags

**Slot**:
A **station**'s place in its **row**, counted from 0 in the order the run reaches it. On a right-to-left row, slot 0 is the rightmost station.
_Avoid_: index, position

**leftward**:
Whether a **row** runs right to left, as **runsLeft** says.
_Avoid_: reversed

**gap**:
The 12 columns from one **station** to the next on a row. Contracts that metro-rules.test.ts proves through write it as 12.
_Avoid_: spacing, pitch

**margin**:
The 2 columns left of a row's first **station**, which hold the **turn** at the left edge. Contracts that metro-rules.test.ts proves through write it as 2.
_Avoid_: indent, padding

**Narrow map**:
A map under 5 columns wide. It stands every **station** at column 0 and draws no **turns**.
_Avoid_: tiny mode, fallback

## Texts on the map

**Label**:
A **station**'s short name under its mark, such as `contracts`.
_Avoid_: caption, title

**Note**:
A line under a **station**'s **label**, such as `⟲ 2 of 5`, `redone ×1`, `⇄ 2 repairs` or `may stop`.
_Avoid_: annotation, badge

**Stage tag**:
The line above a stage's first **station**: the stage's mark and name, such as `● Plan`. Its count, such as `2 of 5 done`, follows when there's room.
_Avoid_: header, group label

**bare**:
How many columns a **stage tag** takes without its count, such as 6 for `● Plan`.
_Avoid_: short width

**count**:
How many columns a **stage tag**'s count takes, such as 13 for `  2 of 5 done` with its two leading spaces.
_Avoid_: tally

**nextTag**:
The column of the nearest **stage tag** to its right on the same **row**, or the **turn**'s column when no tag comes before the turn.
_Avoid_: neighbour

**Turn**:
Where the line goes down from one **row** to the next. It is at the right edge after a left-to-right row, and at column 0 after a right-to-left row.
_Avoid_: bend, corner

**ends**:
The columns where each **label**, **note**, **stage tag** and **stub** of the map ends, such as `[46, 45, 10]`.
_Avoid_: widths

**Side track**:
A move back between two **stations** of one **row**, drawn above that row. It runs from the station it left to the station it redid, with its time: `┏━ ↩ 14:02 ━┓`.
_Avoid_: arc, loop

**Corner**:
One end of a **side track**, at a **station**'s column. Corners at columns 14 and 26 leave 11 columns between them.
_Avoid_: end cap

**span**:
How many **gaps** a **side track** covers, such as 1 from the contracts to the reviewers.
_Avoid_: length

**spare**:
The columns between a **side track**'s **corners** that its label leaves empty, such as 2.
_Avoid_: padding

**Stub**:
A move back between **stations** on different **rows**, drawn above the station it left. It names where it went, such as `↩ to contracts · 16:40`.
_Avoid_: pointer, branch

**Leg**:
A line that runs down from a **side track** or a **stub** to its **station**, such as the line down column 26 to code+proof.
_Avoid_: stem, drop

**leg**:
The column of a **leg** that a **stub** or **fold** below it must not cover, such as 26.
_Avoid_: stem column

**unicode**:
How many columns a text takes in Unicode, such as 22 for `↩ to contracts · 15:16`.
_Avoid_: width

**ascii**:
How many columns the same text takes in the **ASCII style**, such as 23 for `<- to contracts - 15:16`.
_Avoid_: plain width

**ASCII style**:
The map drawn with ASCII symbols only, when the terminal has no Unicode: `x` marks a done station and `=` a travelled line.
_Avoid_: plain mode

**Fold**:
The one `+N earlier` line that holds a **station**'s older moves back, past the three most recent, such as `+2 earlier`.
_Avoid_: collapse, overflow

**Room**:
How many columns a text may use, such as 11 for a **label** at 80 columns.
_Avoid_: budget, space

**Ellipsis**:
The character that ends a cut text: `…` in Unicode, `.` in ASCII. It takes one column.
_Avoid_: dots

**natural**:
How many columns a drawn line has before it is cut, its trailing blanks left out, such as 30.
_Avoid_: raw width

**Width**:
The columns the map may use: the panel's inside, which is the terminal's columns less 4, or `--width` when printed. It is at least 1.
_Avoid_: size, columns

## The map's drawing

**fits**:
The seven flags the layout keeps, one for each choice of stations a row, 8, 6, 5, 4, 3, 2 and 1: whether that choice's texts fit the width.
_Avoid_: fit mask

**tagText**:
A stage tag's text for a room and a style: its mark, then its name cut beside the wider of the two styles' marks, so both styles keep the same words.
_Avoid_: tag label

**redoneNote**:
The redone note under a station, such as "redone ×6".
_Avoid_: redo text

**repairsNote**:
The repairs note under security testing: "1 repair" for one, "N repairs" for more.
_Avoid_: repair text

**MapStation**:
A station as metro-map.ts reads it: its milestone, status, whether it is selected, its tries in words, its loop's cap, and how often it was redone and repaired.
_Avoid_: node

**MapMove**:
A move back or a fold as the map reads it: the station it left, the station it went back to, whether it is a fold, its time, how many moves it folds, and whether it is selected.
_Avoid_: edge, jump

**MapTag**:
A stage tag above the first station of a counted stage: its station, its name, status, and how many of its steps are done of how many.
_Avoid_: header

**MetroLayout**:
Where everything goes: whether the map is narrow, stations a row, the turn's column, the height, and each station's row, slot and column, each row's lines, and each move's line and start.
_Avoid_: positions

**MapCommand**:
One thing to draw: a text **put** at a row and column with its tones, or a line down, with whether it is a track and whether it is selected.
_Avoid_: draw call

**MapDrawing**:
The commands that draw a map, where its labels start (`labelStart`), where its marks start (`markStart`), and which command is selected.
_Avoid_: scene

**MetroDrawing**:
What **metroMap** returns: the rows of cells, their tones and owners, whether two parts overlap, the layout, the commands and the selected command.
_Avoid_: output

**MapCells**:
What **metroCompose** returns: rows of cells, tones and owners, and whether two parts overlap.
_Avoid_: grid

**Overlap**:
Two parts on one cell, or a line down that runs into text. The map reports it; metro.ts then throws, and the panel shows the checklist.
_Avoid_: collision

**Owner**:
The command whose character a cell shows.
_Avoid_: source

**noStation**:
-1: no station or move is selected.
_Avoid_: none

**SnakePlaces**:
Each station's row and slot, as **placeSnake** gives them.
_Avoid_: slots array

**stationLine**:
The row of the map that holds station `i`'s line.
_Avoid_: line index

**numberAt**:
Number `i` of a list, or a fallback past its end, so a clause can read any index.
_Avoid_: get

**textAt**:
Text `i` of a list, or "" past its end.
_Avoid_: get

**commandAt**:
Command `c` of a list, or an empty command past its end.
_Avoid_: get

**cellAt**:
Cell `x` of row `y`, or a blank past the grid.
_Avoid_: get

**labelRoom**:
How many columns a station's label, note or stage tag may use at a width, as metro-rules.ts's entrypoint of that name gives it.
_Avoid_: label width

**stubRoom**:
How many columns a stub's or fold's text may use at a width, as metro-rules.ts's entrypoint of that name gives it: the width less the margin, since a stub stands on a line of its own.
_Avoid_: stub width

**stationMark**:
A station's mark on the line, one column wide: ✓ ● ○ ✗, or x * o ! in ASCII.
_Avoid_: icon

**statusTone**:
A status's tone code: d done, n now, t to do, s stopped.
_Avoid_: colour

**labelTone**:
A label's tone code, as the checklist's: plain when done or stopped, g (strong) now, m (muted) to do.
_Avoid_: label colour

**repeated**:
A text repeated a number of times, such as one tone code for each character of a label.
_Avoid_: pad

**plainCell**:
A character as a cell shows it: a control character becomes a space.
_Avoid_: sanitize

**isControl**:
Whether a character is a C0 or C1 control, one a terminal acts on rather than shows.
_Avoid_: escape test

**selectedFrom**:
The first selected station from a place on, or -1.
_Avoid_: selection index

**selectedMoveFrom**:
The first selected move from a place on, or -1.
_Avoid_: selection index

**mayStop**:
Whether "may stop" stands under a station: security testing, before it's done.
_Avoid_: stop flag

**notesUnder**:
How many notes stand under a station.
_Avoid_: note count

**triesWord**:
A loop's note in words, such as "try 2 of 5".
_Avoid_: tries string

**capNote**:
The note of a loop that hasn't started: how many tries it takes at most.
_Avoid_: limit note

**glyph**:
Each symbol of the map, in Unicode and in ASCII.
_Avoid_: character table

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
What every caller must make true, such as `span >= 1`.
_Avoid_: precondition

**//@ pure**:
Marks a function that a contract may call. LemmaScript reads its body as its meaning.
_Avoid_: helper

**//@ type**:
Gives a variable a type in the proof only, such as `nat`. `//@ type at nat` makes the loop's `at` a whole number from 0 up.
_Avoid_: cast

**nat**:
A whole number from 0 up.
_Avoid_: unsigned

**forall**:
"for every": `forall(i: nat, i < fits.length ==> !fits[i])` says no choice fits.
_Avoid_: all

**exists**:
"for some": `exists(i: nat, i < fits.length && fits[i])` says some choice fits.
_Avoid_: any

**<==>**:
"exactly when": `a <==> b` holds when both are true or both are false.
_Avoid_: iff

**==>**:
"if": `a ==> b` means that when `a` holds, `b` holds too.
_Avoid_: implies arrow

**%**:
The remainder after division: `row % 2 === 1` holds for rows 1, 3 and 5.
_Avoid_: mod

## Relationships

- A **metro map** has one **station** per **milestone**, eight in all, on **rows** of **perRow** stations each, the last row possibly shorter.
- Each **row** after the first starts at a **turn**, and **rows** alternate between left to right and right to left.
- A move back is a **side track** when its two **stations** share a **row**, and a **stub** when they don't.
- A **station** has at most one **fold**, above its **side tracks** and **stubs**.
- metroRows asks **stationsPerRow** for **perRow** and then asks the other rules for each column, turn and **room**.
- Each text has a Unicode and an ASCII form, and the layout reserves the wider of the two in both styles.
- A **stub** or **fold** below a **side track** or another **stub** on its **row** starts clear of their **legs**.

## Flagged ambiguities

- Each title states a promise of the whole map from the design. Each contract states the one number its rule decides. For example, "No row is wider than the width" over **fitsWidth** says only that the **turn** plus 1 is at most the **width**. metro.ts puts the rules together, and its tests check the whole map.
- "Narrow" has two meanings. A **narrow map** is under 5 columns. Between 5 and 14 columns the map keeps its **margin**, and a **label** gets the width less 4.
- `perRowChoice`'s contract states its whole table as a `// Note:`, not as an invariant. `stationsPerRow`'s contract names it, and `stationsPerRow` takes a flag only where the table holds a choice.
- `stationsPerRow` trusts **fits** as given. It never checks the width itself.
- "ASCII changes only the symbols" means one layout in both styles: the same rows, turns and places for every item. Where the two forms differ in width, Unicode gives up the room ASCII needs. A tag then drops its count in both styles, and a turn moves right in both.
- The contracts write 12 for the **gap** and 2 for the **margin**, because LemmaScript carries no constant of metro-rules.ts into another file's proofs.

## Trusted Computing Base

**lsc-translation** *(assumed)*:
LemmaScript's translator writes Lean that means what the TypeScript means. Nothing checks this translation. The Node tests run the same tests on the TypeScript. → [`metro-rules.ts:21-252`](https://github.com/githubnext/pdd-kit/blob/8c58974a1f6ee5e755383d09bcb7b2e5f66190c9/packages/core/src/progress/metro-rules.ts#L21-L252)

**Numbers are whole numbers** *(assumed)*:
The proofs read each `number` as a whole number of any size. metro.ts passes whole numbers of columns, rows and stations, far below 2^53, and rows from 0 up, where JavaScript's `%` and the proof's agree. → [`metro-rules.ts:71-252`](https://github.com/githubnext/pdd-kit/blob/8c58974a1f6ee5e755383d09bcb7b2e5f66190c9/packages/core/src/progress/metro-rules.ts#L71-L252)

**Plain data** *(assumed)*:
The arrays the rules read, **fits** and **ends**, are plain arrays of their declared types, with no getters, setters or proxies. The JavaScript standard library is unchanged. The checker checks this only inside metro-rules.ts. → [`metro-rules.ts:40-172`](https://github.com/githubnext/pdd-kit/blob/8c58974a1f6ee5e755383d09bcb7b2e5f66190c9/packages/core/src/progress/metro-rules.ts#L40-L172)

**The caller in metro.ts** *(assumed)*:
`metroRows` reads the Plan, Prove and Ship groups into **MapStation**, **MapMove** and **MapTag** values, calls **metroMap**, and turns its cells and tones into spans. A width that isn't a safe integer draws nothing. It places each move at the station of the milestone its `jump.from` names, sorts the moves by that station in history order, and leaves out a move whose source or target milestone has no station, with its selection, so every move leaves a station of the map and every move that isn't a fold goes back to one, as **metroMap** requires. It leaves out an item whose milestone isn't one of the eight, 0 to 7, with its moves and its selection. It writes each lone UTF-16 half, each character outside the Basic Multilingual Plane and each character wider than one column as U+FFFD. It throws when the map reports an **overlap**, and the panel then shows the checklist in place of the graph. This adapter is tested, not proven: no clause says the map draws the checklist's items. Tests draw the fixture runs at every width from 1 to 120 in both styles, check that each item is drawn once, and pin the move's source, the dropped move and the U+FFFD mapping. A differential run, not kept as a test, matched 705,000 renders with the map before the rewrite, apart from the stage tags the second review changed on purpose. → [`metro.ts:30-64`](https://github.com/githubnext/pdd-kit/blob/f2c6f4c3c6108fd137136c2a93e606ae44171930/packages/core/src/progress/metro.ts#L30-L64), [`metro.ts:91-98`](https://github.com/githubnext/pdd-kit/blob/f2c6f4c3c6108fd137136c2a93e606ae44171930/packages/core/src/progress/metro.ts#L91-L98)

**The callers in render.ts** *(assumed)*:
`progressGroups` builds the items both drawings read. It measures and cuts text in terminal columns through columns.ts's `columnsOf` and `fitColumns`, where a wide character or an emoji takes two. A move back's key is `jump:plan:<slug>:<milestone>:<from step>><to step>@<at>#<n>`, where `n` counts identical moves before it. A fold's key is `fold:plan:<slug>:<milestone>`. Tests check that a title in wide characters keeps its chat cue in both views, and that a different move at the same time never takes over a move's key. → [`render.ts:324-341`](https://github.com/githubnext/pdd-kit/blob/8c58974a1f6ee5e755383d09bcb7b2e5f66190c9/packages/core/src/progress/render.ts#L324-L341), [`render.ts:122-126`](https://github.com/githubnext/pdd-kit/blob/8c58974a1f6ee5e755383d09bcb7b2e5f66190c9/packages/core/src/progress/render.ts#L122-L126), [`columns.ts:26-67`](https://github.com/githubnext/pdd-kit/blob/8c58974a1f6ee5e755383d09bcb7b2e5f66190c9/packages/core/src/progress/columns.ts#L26-L67), [`progress-render.test.ts:498-509`](https://github.com/githubnext/pdd-kit/blob/8c58974a1f6ee5e755383d09bcb7b2e5f66190c9/packages/core/test/progress-render.test.ts#L498-L509), [`progress-render.test.ts:511-521`](https://github.com/githubnext/pdd-kit/blob/8c58974a1f6ee5e755383d09bcb7b2e5f66190c9/packages/core/test/progress-render.test.ts#L511-L521)

</details>
