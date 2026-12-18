import «metro-map.spec»
open MetroMap

set_option maxHeartbeats 4000000 in
example
  (stations : Array MapStation)
  (moves : Array MapMove)
  (tags : Array MapTag)
  (width : ℤ)
  (ascii : Bool)
  (require_1 : ∀ (k : ℕ), k + 1 < moves.size → moves[k]!.from ≤ moves[k + 1]!.from)
  (require_2 : ∀ k < moves.size, 0 ≤ moves[k]!.from ∧ moves[k]!.from < ↑stations.size)
  (a : ℤ)
  (ensures_1 : a = Pure.selectedFrom stations 0)
  (if_cond : ¬0 ≤ a)
  (a_1 : ℤ)
  (ensures_1_1 : a_1 = Pure.selectedMoveFrom moves 0)
  (a_2 : MetroLayout)
  (ensures_1_2 : 0 ≤ a_2.height)
  (ensures_2 : a_2.narrow = true ↔ width < 5)
  (ensures_3 : a_2.narrow = true → a_2.perRow = 1)
  (ensures_4 : 1 ≤ a_2.perRow)
  (ensures_5 : a_2.stationRow.size = stations.size)
  (ensures_6 : a_2.stationSlot.size = stations.size)
  (ensures_7 : a_2.stationX.size = stations.size)
  (ensures_8 : 0 < stations.size → a_2.stationRow[0]! = 0 ∧ a_2.stationSlot[0]! = 0)
  (ensures_9 :   ∀ (i : ℕ),
    i + 1 < a_2.stationRow.size →
      i + 1 < a_2.stationSlot.size →
        a_2.stationRow[i + 1]! = a_2.stationRow[i]! ∧ a_2.stationSlot[i + 1]! = a_2.stationSlot[i]! + 1 ∨
          a_2.stationRow[i + 1]! = a_2.stationRow[i]! + 1 ∧ a_2.stationSlot[i + 1]! = 0)
  (ensures_10 : ∀ i < a_2.stationSlot.size, 0 ≤ a_2.stationSlot[i]! ∧ a_2.stationSlot[i]! < a_2.perRow)
  (ensures_11 :   ∀ (i : ℕ),
    i + 1 < a_2.stationRow.size →
      i + 1 < a_2.stationSlot.size →
        a_2.stationRow[i + 1]! = a_2.stationRow[i]! + 1 → a_2.stationSlot[i]! = a_2.perRow - 1)
  (ensures_12 :   ∀ i < a_2.stationX.size,
    i < a_2.stationRow.size →
      i < a_2.stationSlot.size →
        a_2.stationX[i]! =
          if a_2.narrow = true then 0
          else
            if a_2.stationRow[i]!.tmod 2 = 1 then 2 + 12 * (a_2.perRow - 1 - a_2.stationSlot[i]!)
            else 2 + 12 * a_2.stationSlot[i]!)
  (ensures_13 : a_2.fits.size = 7)
  (ensures_14 : a_2.perRow = if a_2.narrow = true then 1 else stationsPerRow a_2.fits)
  (ensures_15 : ¬a_2.narrow = true → 1 < a_2.perRow → a_2.turn + 1 ≤ width)
  (ensures_16 :   ∀ i < stations.size,
    a_2.stationX[i]! +
          Pure.larger 1 ↑(Pure.cut (milestoneShortName stations[i]!.milestone) (labelRoom width) false).length <
        a_2.turn ∧
      a_2.stationX[i]! +
          Pure.larger 1 ↑(Pure.cut (milestoneShortName stations[i]!.milestone) (labelRoom width) true).length <
        a_2.turn)
  (ensures_17 :   ∀ t < tags.size,
    Pure.numberAt a_2.stationX tags[t]!.station 0 + ↑(Pure.tagText tags[t]! (labelRoom width) false).length < a_2.turn ∧
      Pure.numberAt a_2.stationX tags[t]!.station 0 + ↑(Pure.tagText tags[t]! (labelRoom width) true).length < a_2.turn)
  (ensures_18 : 1 ≤ width → ∀ i < a_2.stationX.size, 0 ≤ a_2.stationX[i]! ∧ a_2.stationX[i]! < width)
  (ensures_19 : a_2.rowLine.size = a_2.rowStart.size)
  (ensures_20 : a_2.rowSize.size = a_2.rowStart.size)
  (ensures_21 : ∀ q < a_2.rowLine.size, 0 ≤ a_2.rowLine[q]! ∧ a_2.rowLine[q]! + 2 ≤ a_2.height)
  (ensures_22 :   ∀ i < stations.size,
    0 ≤ Pure.numberAt a_2.stationRow (↑i) 0 ∧
      Pure.numberAt a_2.stationRow (↑i) 0 < ↑a_2.rowStart.size ∧
        Pure.numberAt a_2.rowStart (Pure.numberAt a_2.stationRow (↑i) 0) 0 ≤ ↑i ∧
          ↑i <
            Pure.numberAt a_2.rowStart (Pure.numberAt a_2.stationRow (↑i) 0) 0 +
              Pure.numberAt a_2.rowSize (Pure.numberAt a_2.stationRow (↑i) 0) 0)
  (ensures_23 : stations.size = 0 → a_2.height = 0)
  (a_3 : MapDrawing)
  (ensures_1_3 : 0 ≤ a_3.markStart)
  (ensures_2_1 : a_3.markStart + ↑stations.size = ↑a_3.commands.size)
  (ensures_3_1 :   ∀ i < stations.size,
    (Pure.commandAt a_3.commands (a_3.markStart + ↑i)).kind = "put" ∧
      ¬(Pure.commandAt a_3.commands (a_3.markStart + ↑i)).track = true ∧
        (Pure.commandAt a_3.commands (a_3.markStart + ↑i)).x = Pure.numberAt a_2.stationX (↑i) 0 ∧
          (Pure.commandAt a_3.commands (a_3.markStart + ↑i)).y = Pure.stationLine a_2 ↑i ∧
            (Pure.commandAt a_3.commands (a_3.markStart + ↑i)).text = Pure.stationMark stations[i]!.status ascii ∧
              (Pure.commandAt a_3.commands (a_3.markStart + ↑i)).tones = Pure.statusTone stations[i]!.status)
  (ensures_4_1 : 0 ≤ a_3.labelStart)
  (ensures_5_1 : a_3.labelStart + ↑stations.size ≤ a_3.markStart)
  (ensures_6_1 :   ∀ i < stations.size,
    (Pure.commandAt a_3.commands (a_3.labelStart + ↑i)).kind = "put" ∧
      ¬(Pure.commandAt a_3.commands (a_3.labelStart + ↑i)).track = true ∧
        (Pure.commandAt a_3.commands (a_3.labelStart + ↑i)).x = Pure.numberAt a_2.stationX (↑i) 0 ∧
          (Pure.commandAt a_3.commands (a_3.labelStart + ↑i)).y = Pure.stationLine a_2 ↑i + 1 ∧
            (Pure.commandAt a_3.commands (a_3.labelStart + ↑i)).text =
              Pure.cut (milestoneShortName stations[i]!.milestone) (labelRoom width) ascii)
  (ensures_7_1 : ∀ c < a_3.commands.size, a_3.commands[c]!.selected = true ↔ ↑c = a_3.selected)
  (ensures_8_1 : a_3.selected < 0 → a_3.selected = noStation)
  (ensures_9_1 : 0 ≤ a_3.selected → a_3.selected < ↑a_3.commands.size)
  (ensures_10_1 : a_3.selected < a_3.labelStart + ↑stations.size)
  (ensures_11_1 : 0 ≤ a → a < ↑stations.size → a_3.selected = a_3.labelStart + a)
  (ensures_12_1 :   ¬(0 ≤ a ∧ a < ↑stations.size) →
    0 ≤ a_3.selected →
      0 ≤ a_1 ∧
        a_3.commands[a_3.selected.toNat]!.kind = "put" ∧
          ¬a_3.commands[a_3.selected.toNat]!.track = true ∧
            a_3.commands[a_3.selected.toNat]!.y = Pure.numberAt a_2.moveLine a_1 0)
  (ensures_13_1 :   0 ≤ a_1 → a_1 < ↑moves.size → 0 ≤ moves[a_1.toNat]!.from → moves[a_1.toNat]!.from < ↑stations.size → 0 ≤ a_3.selected)
  (a_4 : MapCells)
  (ensures_1_4 : ↑a_4.cells.size = a_2.height)
  (ensures_2_2 : ↑a_4.tones.size = a_2.height)
  (ensures_3_2 : ↑a_4.owners.size = a_2.height)
  (ensures_4_2 :   ∀ y < a_4.cells.size,
    (↑a_4.cells[y]!.size ≤ if 0 < width then width else 0) ∧
      a_4.tones[y]!.size = a_4.cells[y]!.size ∧ a_4.owners[y]!.size = a_4.cells[y]!.size)
  (ensures_5_2 :   ¬a_4.overlap = true →
    ∀ c < a_3.commands.size,
      a_3.commands[c]!.kind = "put" →
        ¬a_3.commands[c]!.track = true →
          0 ≤ a_3.commands[c]!.y →
            a_3.commands[c]!.y < a_2.height →
              0 ≤ a_3.commands[c]!.x →
                ∀ k < a_3.commands[c]!.text.length,
                  ¬Pure.plainCell (JSString.slice a_3.commands[c]!.text (↑k) (↑k + 1)) = " " →
                    a_3.commands[c]!.x + ↑k < width →
                      Pure.cellAt a_4.cells a_3.commands[c]!.y (a_3.commands[c]!.x + ↑k) =
                          Pure.plainCell (JSString.slice a_3.commands[c]!.text (↑k) (↑k + 1)) ∧
                        Pure.cellAt a_4.tones a_3.commands[c]!.y (a_3.commands[c]!.x + ↑k) =
                            Pure.paintCode a_3.commands[c]! ↑k ∧
                          Pure.ownerAt a_4.owners a_3.commands[c]!.y (a_3.commands[c]!.x + ↑k) = ↑c)
  (ensures_6_2 :   ∀ (y x : ℕ),
    y < a_4.tones.size →
      x < a_4.tones[y]!.size →
        a_4.tones[y]![x]! = "S" →
          0 ≤ a_3.selected ∧
            a_3.selected < ↑a_3.commands.size ∧
              a_3.commands[a_3.selected.toNat]!.y = ↑y ∧
                a_3.commands[a_3.selected.toNat]!.x ≤ ↑x ∧
                  ↑x < a_3.commands[a_3.selected.toNat]!.x + ↑a_3.commands[a_3.selected.toNat]!.text.length)
  (ensures_7_2 : ∀ (y x : ℕ), y < a_4.cells.size → x < a_4.cells[y]!.size → ¬Pure.isControl a_4.cells[y]![x]! = true) :
  0 ≤ a_3.selected ↔ 0 ≤ Pure.selectedFrom stations 0 ∨ 0 ≤ Pure.selectedMoveFrom moves 0 := by
  constructor
  · intro hs
    right
    have h := ensures_12_1 (by omega) hs
    rw [← ensures_1_1]; exact h.1
  · intro h
    rcases h with h | h
    · exfalso; rw [← ensures_1] at h; exact if_cond h
    · have hm : a_1 < moves.size := by rw [ensures_1_1]; exact selectedMoveFrom_lt moves _ 0 rfl h
      have h0 : 0 ≤ a_1 := by rw [ensures_1_1]; exact h
      have hr := require_2 a_1.toNat (by omega)
      rw [Int.toNat_of_nonneg h0] at hr
      exact ensures_13_1 h0 hm hr.1 hr.2
