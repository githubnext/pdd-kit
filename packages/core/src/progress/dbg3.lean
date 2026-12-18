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
  velvet_vcgen [metroLayout] with (expose_names)
  all_goals (try simp only [natCast_def] at *)
  all_goals first
    | omega
    | (simp; done)
    | (intro q hq; simp at hq; done)
    | (have h := h_loop_1; simp only [Bool.and_eq_true, decide_eq_true_eq] at h; omega)
    | (have h := h_loop_1; omega)
    | (have h := h_loop_1; rw [Int.toNat_lt_toNat (by omega)]; omega)
    | (have h : s < (stations.size : Int) := h_loop_1; omega)
    | (have := narrowMap_spec width; simpa using this)
    | (intro h; exact (ensures_9 (by omega)).1)
    | (intro i hi
       rcases ensures_10 i hi (by omega) with h | h
       · exact Or.inl h.1
       · exact Or.inr h.1)
    | (intro i hi
       obtain ⟨h1, h2⟩ := ensures_15 i hi
       rw [ensures_2 i hi] at h1
       rw [ensures_2_1 i hi] at h2
       exact ⟨h1, h2⟩)
    | (intro t ht
       obtain ⟨h1, h2⟩ := ensures_16 t ht
       rw [ensures_4 t ht] at h1
       rw [ensures_4_1 t ht] at h2
       exact ⟨h1, h2⟩)
    | (intro hw i hi
       have hx := ensures_14 i (by omega) (by omega)
       have hs := ensures_11 i (by omega)
       by_cases hn : narrowMap width = true
       · rw [if_pos hn] at hx; omega
       · rw [if_neg hn] at hx
         have hnw : 5 ≤ width := by
           have := narrowMap_spec width; simp only [hn, false_iff, not_lt, Bool.false_eq_true] at this; omega
         by_cases hp : 1 < a_2.perRow
         · have ht := ensures_5 hn hp
           have hl := (ensures_15 i (by omega)).1
           have h1 : 1 ≤ Pure.larger 1 ↑(Pure.textAt a.labels ↑i).length := by unfold Pure.larger; split_ifs <;> omega
           constructor
           · split_ifs at hx <;> omega
           · omega
         · have hp1 : a_2.perRow = 1 := by omega
           rw [hp1] at hx hs
           split_ifs at hx <;> omega)
    | (intro i hi
       obtain ⟨m0, m1, m2, m3⟩ := ensures_4_3 i (by omega)
       have hr : r = a_3.size := by omega
       rw [numberAt_in _ _ _ (by omega)]
       refine ⟨m0, m1, ?_, ?_⟩
       · rw [numberAt_eq, if_pos ⟨m0, m1⟩]; exact m2
       · rw [numberAt_eq, if_pos ⟨m0, m1⟩, numberAt_eq, if_pos ⟨m0, by omega⟩, invariant_7 _ (by omega)]
         split_ifs with hc
         · have h3 := m3 (by omega)
           rw [show (a_2.chosen.rows[i]! + 1).toNat = (a_2.chosen.rows[i]!).toNat + 1 by omega] at h3
           omega
         · omega)
    | (simp only [Array.size_push]; omega)
    | (intro q hq
       first
       | (have := invariant_6 q (by omega); omega)
       | (have := invariant_12 q (by omega); omega)
       | (have := invariant_17 q (by omega); omega))
    | (intro q hq
       simp only [Array.size_push] at hq
       by_cases hql : q < rowLine.size
       · rw [push_get_lt hql]
         first
         | (have := invariant_17 q hql; omega)
         | (have := invariant_12 q hql; omega)
         | (have := invariant_23 q hql; have := invariant_19; omega)
         | (have := invariant_6 q hql; omega)
       · rw [push_get_at (by omega)]
         first | omega | (have := invariant_19; omega))
    | (intro q hq
       simp only [Array.size_push] at hq
       by_cases hql : q < rowSize.size
       · rw [push_get_lt hql]; exact invariant_7 q hql
       · rw [push_get_at (by omega)]
         have hq' : q = r := by omega
         subst hq'
         rw [ensures_1_4, numberAt_in _ _ _ (by omega)]
         first
         | (rw [ensures_1_5, if_pos if_cond, show (↑q : Int) + 1 = ↑(q + 1) by push_cast; rfl, numberAt_in _ _ _ (by omega)])
         | (rw [if_neg (by omega)]))
    | (trace_state; sorry)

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
  sorry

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

