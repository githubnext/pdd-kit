import «metro-map.spec»
open MetroMap

set_option maxHeartbeats 4000000 in
example
  (stations : Array MapStation)
  (moves : Array MapMove)
  (tags : Array MapTag)
  (layout : MetroLayout)
  (width : ℤ)
  (ascii : Bool)
  (selStation selMove : ℤ)
  (require_1 :   ∀ i < stations.size,
    0 ≤ Pure.numberAt layout.stationRow (↑i) 0 ∧
      Pure.numberAt layout.stationRow (↑i) 0 < ↑layout.rowStart.size ∧
        Pure.numberAt layout.rowStart (Pure.numberAt layout.stationRow (↑i) 0) 0 ≤ ↑i ∧
          ↑i <
            Pure.numberAt layout.rowStart (Pure.numberAt layout.stationRow (↑i) 0) 0 +
              Pure.numberAt layout.rowSize (Pure.numberAt layout.stationRow (↑i) 0) 0)
  (a : MapTexts)
  (ensures_1 : a.labels.size = stations.size)
  (ensures_2 :   ∀ i < stations.size,
    Pure.textAt a.labels ↑i = Pure.cut (milestoneShortName stations[i]!.milestone) (labelRoom width) ascii)
  (ensures_3 : a.tags.size = tags.size)
  (ensures_4 : ∀ t < tags.size, Pure.textAt a.tags ↑t = Pure.tagText tags[t]! (labelRoom width) ascii)
  (out : Array MapCommand)
  (sel : ℤ)
  (r : ℕ)
  (invariant_1 :   0 ≤ sel →
    sel < ↑out.size ∧
      0 ≤ selMove ∧
        out[sel.toNat]!.kind = "put" ∧
          ¬out[sel.toNat]!.track = true ∧ out[sel.toNat]!.y = Pure.numberAt layout.moveLine selMove 0)
  (invariant_2 : sel < 0 → sel = noStation)
  (invariant_3 :   sel < 0 →
    0 ≤ selMove →
      selMove < ↑moves.size →
        0 ≤ moves[selMove.toNat]!.from →
          moves[selMove.toNat]!.from < ↑stations.size →
            ↑r ≤ Pure.numberAt layout.stationRow moves[selMove.toNat]!.from 0)
  (h_loop : r < layout.rowStart.size)
  (a_1 : RowDrawing)
  (ensures_1_1 :   0 ≤ a_1.selected →
    a_1.selected < ↑a_1.commands.size ∧
      (0 ≤ if 0 ≤ sel then noStation else selMove) ∧
        a_1.commands[a_1.selected.toNat]!.kind = "put" ∧
          ¬a_1.commands[a_1.selected.toNat]!.track = true ∧
            a_1.commands[a_1.selected.toNat]!.y =
              Pure.numberAt layout.moveLine (if 0 ≤ sel then noStation else selMove) 0)
  (ensures_2_1 : a_1.selected < 0 → a_1.selected = noStation)
  (ensures_3_1 :   (0 ≤ if 0 ≤ sel then noStation else selMove) →
    (if 0 ≤ sel then noStation else selMove) < ↑moves.size →
      Pure.numberAt layout.rowStart (↑r) 0 ≤ moves[(if 0 ≤ sel then noStation else selMove).toNat]!.from →
        moves[(if 0 ≤ sel then noStation else selMove).toNat]!.from <
            Pure.numberAt layout.rowStart (↑r) 0 + Pure.numberAt layout.rowSize (↑r) 0 →
          0 ≤ a_1.selected)
  (if_cond : ¬0 ≤ a_1.selected) :
  sel < 0 →
    0 ≤ selMove →
      selMove < ↑moves.size →
        0 ≤ moves[selMove.toNat]!.from →
          moves[selMove.toNat]!.from < ↑stations.size →
            ↑(r + 1) ≤ Pure.numberAt layout.stationRow moves[selMove.toNat]!.from 0 := by
  intro hs h0 h1 h2 h3
  have hold := invariant_3 hs h0 h1 h2 h3
  have hm := require_1 (moves[selMove.toNat]!.from).toNat (by omega)
  rw [Int.toNat_of_nonneg h2] at hm
  obtain ⟨m0, m1, m2, m3⟩ := hm
  have hsel : ¬(0 ≤ sel) := by omega
  simp only [hsel, if_false] at ensures_3_1
  by_contra hcon
  have hR : Pure.numberAt layout.stationRow moves[selMove.toNat]!.from 0 = ↑r := by push_cast at hcon ⊢; omega
  rw [hR] at m2 m3
  exact if_cond (ensures_3_1 h0 h1 m2 m3)
