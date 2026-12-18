import «metro-map.def»
import «metro-map.spec»

set_option velvet.semantics.termination "total"

open MetroMap

prove_correct larger by
  sorry

prove_correct smaller by
  sorry

prove_correct numberFrom by
  sorry

prove_correct numberAt by
  sorry

prove_correct textFrom by
  sorry

prove_correct textAt by
  sorry

prove_correct flagFrom by
  sorry

prove_correct flagAt by
  sorry

prove_correct numberOf by
  sorry

prove_correct textOf by
  sorry

prove_correct flagOf by
  sorry

prove_correct milestoneAt by
  sorry

prove_correct reachedFrom by
  sorry

prove_correct reachedAt by
  sorry

prove_correct reached by
  sorry

prove_correct repeated by
  sorry

prove_correct repeatOf by
  sorry

prove_correct glyph by
  sorry

prove_correct stationMark by
  sorry

prove_correct statusTone by
  sorry

prove_correct labelTone by
  sorry

prove_correct cut by
  sorry

prove_correct triesWord by
  sorry

prove_correct capNote by
  sorry

prove_correct hasLoopNote by
  sorry

prove_correct mayStop by
  sorry

prove_correct notesUnder by
  sorry

prove_correct redoneNote by
  sorry

prove_correct repairsNote by
  sorry

set_option maxHeartbeats 1600000 in
prove_correct noteTexts by
  sorry

prove_correct noteTones by
  sorry

prove_correct moveText by
  sorry

prove_correct tagText by
  sorry

prove_correct mapTexts by
  sorry

set_option maxHeartbeats 4000000 in
prove_correct stationWidth by
  sorry

prove_correct noteCount by
  sorry

prove_correct placeSnake by
  sorry

prove_correct stationColumns by
  sorry

prove_correct tagFrom by
  sorry

prove_correct tagIn by
  sorry

prove_correct crossesRows by
  sorry

prove_correct moveStarts by
  sorry

set_option maxHeartbeats 4000000 in
prove_correct textEnds by
  sorry

set_option maxHeartbeats 4000000 in
prove_correct layoutCandidate by
  sorry

set_option maxHeartbeats 4000000 in
prove_correct rowStarts by
  sorry

prove_correct crossings by
  sorry

prove_correct tagCountText by
  sorry

prove_correct nextTagFrom by
  sorry

set_option maxHeartbeats 1600000 in
prove_correct tagCounts by
  sorry

set_option maxHeartbeats 4000000 in
prove_correct chooseLayout by
  sorry

set_option maxHeartbeats 1600000 in
prove_correct metroLayout by
  sorry

prove_correct selectedFrom by
  sorry

prove_correct selectedMoveFrom by
  sorry

prove_correct firstSelected by
  sorry

prove_correct firstSelectedMove by
  sorry

prove_correct commandFrom by
  sorry

prove_correct commandAt by
  sorry

prove_correct markSelected by
  sorry

prove_correct lineCommand by
  sorry

prove_correct textCommand by
  sorry

prove_correct rowSegments by
  sorry

prove_correct turnInto by
  sorry

prove_correct turnOnward by
  sorry

set_option maxHeartbeats 4000000 in
prove_correct rowLines by
  sorry

set_option maxHeartbeats 8000000 in
prove_correct rowCommands by
  sorry

prove_correct stationLine by
  sorry

prove_correct lineOf by
  sorry

prove_correct labelCommands by
  sorry

prove_correct noteCommands by
  sorry

prove_correct markCommands by
  sorry

set_option maxHeartbeats 4000000 in
prove_correct metroDraw by
  velvet_vcgen [metroDraw] with (expose_names; try finish)
  all_goals first
    | (try simp only [natCast_def] at *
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
       exact if_cond (ensures_3_1 h0 h1 m2 m3))
    | (try simp only [natCast_def] at *
       intro _ h0 h1 h2 h3
       have hm := require_1 (moves[selMove.toNat]!.from).toNat (by omega)
       rw [Int.toNat_of_nonneg h2] at hm
       try simp only [Nat.cast_zero]
       omega)
    | (try simp only [natCast_def] at *
       intro h0 h1 h2 h3
       by_contra hneg
       have hs : sel < 0 := by omega
       have hr := invariant_3 hs h0 h1 h2 h3
       have hm := require_1 (moves[selMove.toNat]!.from).toNat (by omega)
       rw [Int.toNat_of_nonneg h2] at hm
       omega)
    | (try simp only [natCast_def] at *
       rw [ensures_1_4]; simp; omega)
    | (intro h; exfalso; simp [noStation] at h; done)
    | (try simp only [natCast_def] at *
       intro i hi
       have hs : (out ++ a_1 ++ a_2 ++ a_3).size = out.size + a_1.size + a_2.size + a_3.size := by simp; omega
       have hidx : ((out.size : Int) + (a_1.size : Int) + (a_2.size : Int) + (i : Int)) = ((out.size + a_1.size + a_2.size + i : Nat) : Int) := by push_cast; rfl
       rw [hidx, commandAt_eq, if_pos ⟨by omega, by omega⟩, Int.toNat_natCast]
       obtain ⟨k1, k2, k3, k4, k5, _, k7, _⟩ := ensures_2_3 (out.size + a_1.size + a_2.size + i) (by omega) (by omega)
       have hget : (out ++ a_1 ++ a_2 ++ a_3)[out.size + a_1.size + a_2.size + i]! = a_3[i]! := by
         rw [append_get_ge (by simp; omega) (by simp; omega)]
         congr 1; simp; omega
       rw [k1, k2, k3, k4, k5, k7, hget]
       obtain ⟨m1, m2, _, m4, m5, m6, m7⟩ := ensures_2_2 i (by omega) hi
       exact ⟨m1, m2, m4, m5, m6, m7⟩)
    | (try simp only [natCast_def] at *
       intro i hi
       have hs : (out ++ a_1 ++ a_2 ++ a_3).size = out.size + a_1.size + a_2.size + a_3.size := by simp; omega
       have hidx : ((out.size : Int) + (i : Int)) = ((out.size + i : Nat) : Int) := by push_cast; rfl
       rw [hidx, commandAt_eq, if_pos ⟨by omega, by omega⟩, Int.toNat_natCast]
       obtain ⟨k1, k2, k3, k4, k5, _, k7, _⟩ := ensures_2_3 (out.size + i) (by omega) (by omega)
       have hget : (out ++ a_1 ++ a_2 ++ a_3)[out.size + i]! = a_1[i]! := by
         rw [append_get_lt (by simp; omega), append_get_lt (by simp; omega), append_get_ge (by omega) (by omega)]
         congr 1; omega
       rw [k1, k2, k3, k4, k7, hget]
       obtain ⟨m1, m2, _, m4, m5, m6, _⟩ := ensures_2_1 i (by omega) hi
       exact ⟨m1, m2, m4, m5, by rw [m6, ensures_2 i hi]⟩)
    | (try simp only [natCast_def] at *
       intro _
       obtain ⟨h1, h2, h3, h4, h5⟩ := ensures_1_1 if_cond
       have hsel : ¬ 0 ≤ sel := by
         intro hs; rw [if_pos hs] at h2; simp [noStation] at h2
       rw [if_neg hsel] at h2 h5
       have hidx : ((out.size : Int) + a_1.selected).toNat = out.size + a_1.selected.toNat := by omega
       rw [hidx, append_get_ge (by omega) (by omega), show out.size + a_1.selected.toNat - out.size = a_1.selected.toNat by omega]
       exact ⟨by simp; omega, h2, h3, h4, h5⟩)
    | (try simp only [natCast_def] at *
       intro _ hs
       obtain ⟨h1, h2, h3, h4, h5⟩ := invariant_1 hs
       have hs4 : a_4.size = out.size + a_1.size + a_2.size + a_3.size := by rw [ensures_1_4]; simp; omega
       obtain ⟨k1, _, k3, _, _, _, k7, _⟩ := ensures_2_3 sel.toNat (by omega) (by simp; omega)
       have hget : (out ++ a_1 ++ a_2 ++ a_3)[sel.toNat]! = out[sel.toNat]! := by
         rw [append_get_lt (by simp; omega), append_get_lt (by simp; omega), append_get_lt (by omega)]
       exact ⟨h2, by rw [k1, hget]; exact h3, by rw [k7, hget]; exact h4, by rw [k3, hget]; exact h5⟩)
    | (simp only [Bool.and_eq_true, decide_eq_true_eq] at if_cond; omega)
    | (by_cases hs : 0 ≤ sel
       · have := (invariant_1 hs).1; omega
       · have := invariant_2 (by omega); simp only [noStation] at this; omega)
    | (trace_state; sorry)

prove_correct rowFrom by
  sorry

prove_correct rowAt by
  sorry

prove_correct ownersFrom by
  sorry

prove_correct ownersAt by
  sorry

prove_correct blankAt by
  sorry

prove_correct cellAt by
  sorry

prove_correct ownerAt by
  sorry

prove_correct rowOf by
  sorry

prove_correct ownersOf by
  sorry

prove_correct isControl by
  sorry

prove_correct plainCell by
  sorry

prove_correct paintCode by
  sorry

set_option maxHeartbeats 4000000 in
prove_correct putRow by
  sorry

prove_correct withRow by
  sorry

prove_correct withOwners by
  sorry

prove_correct startsAt by
  sorry

prove_correct downAction by
  sorry

prove_correct downGlyph by
  sorry

set_option maxHeartbeats 4000000 in
prove_correct canvasDown by
  sorry

prove_correct drawnLength by
  sorry

prove_correct shownCells by
  sorry

prove_correct ownersPrefix by
  sorry

prove_correct crossableOf by
  sorry

set_option maxHeartbeats 4000000 in
prove_correct metroCompose by
  sorry

set_option maxHeartbeats 4000000 in
prove_correct metroMap by
  sorry

prove_correct spotFourthStationWraps by
  sorry

prove_correct spotFifthStationSlot by
  sorry

prove_correct spotLeftwardRowStartsRight by
  sorry

prove_correct spotNarrowColumn by
  sorry

prove_correct spotSecondMarkColumn by
  sorry

prove_correct spotSecondMark by
  sorry

prove_correct spotSecondMarkAscii by
  sorry

prove_correct spotSelectedLabel by
  sorry

prove_correct spotPlainLabel by
  sorry

prove_correct spotRowCut by
  sorry

prove_correct spotHeight by
  sorry

prove_correct spotMarksUnicode by
  sorry

prove_correct spotMarksAscii by
  sorry

prove_correct spotMarkTones by
  sorry

prove_correct spotLabelTones by
  sorry

prove_correct spotEmptyMap by
  sorry

prove_correct spotLoneStationLayout by
  sorry

prove_correct spotEmptyLayout by
  sorry

prove_correct spotStoppedReached by
  sorry

prove_correct spotMayStop by
  sorry

prove_correct spotStoppedHasNoNotes by
  sorry

prove_correct spotFinishedTriesTone by
  sorry

prove_correct spotNarrowOneARow by
  sorry

prove_correct spotOwnedCell by
  sorry

prove_correct spotSameCellOverlaps by
  sorry

prove_correct spotSelectedToneOnlyThere by
  sorry

prove_correct spotNoControlCell by
  sorry

set_option maxHeartbeats 4000000 in
prove_correct spotMapMark by
  sorry

set_option maxHeartbeats 4000000 in
prove_correct spotMapSelection by
  sorry

prove_correct spotOneRepair by
  sorry

prove_correct spotTwoRepairs by
  sorry

prove_correct spotRedoneSix by
  sorry

prove_correct spotTriesUnicode by
  sorry

prove_correct spotTriesAscii by
  sorry

prove_correct spotTravelledTurnTone by
  sorry

prove_correct spotTagWordsUnicode by
  sorry

prove_correct spotTagWordsAscii by
  sorry

