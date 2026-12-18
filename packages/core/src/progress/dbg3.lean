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
  velvet_vcgen [metroMap] with (expose_names; try finish)
  all_goals (try simp only [natCast_def] at *)
  all_goals first
    | assumption
    | (simp_all; done)
    | (simp [noStation]; done)
    | (intro h
       rw [selectedFrom_end _ _ (by omega)] at h
       simp [noStation] at h)
    | (intro _ h
       simp [noStation] at h)
    | (intro hov c hc hk ht hy0 hy1
       exact ensures_5_2 hov c hc hk ht hy0 (by omega))
    | (intro hs
       have ha : a < stations.size := by rw [ensures_1]; exact selectedFrom_lt stations _ 0 rfl hs
       have hsel := ensures_11_1 if_cond ha
       obtain ⟨l1, l2, l3, l4, l5⟩ := ensures_6_1 a.toNat (by omega)
       rw [commandAt_eq, if_pos ⟨by omega, by omega⟩] at l1 l2 l3 l4 l5
       rw [← ensures_1]
       have he : a_2.labelStart + ↑a.toNat = a_2.selected := by omega
       rw [he] at l1 l2 l3 l4 l5
       have ha' : ((a.toNat : Nat) : Int) = a := Int.toNat_of_nonneg if_cond
       rw [ha'] at l3 l4
       exact ⟨by omega, by omega, l1, l3, l4, l5⟩)
    | (intro h; have := ensures_23 h; omega)
    | (intro i hi
       obtain ⟨m0, m1, _, _⟩ := ensures_22 i hi
       have hrl := ensures_21 (Pure.numberAt a_1.stationRow ↑i 0).toNat (by omega)
       unfold Pure.stationLine
       rw [numberAt_eq a_1.rowLine, if_pos ⟨m0, by omega⟩]
       constructor <;> omega)
    | (intro hw i hi
       rw [numberAt_in _ _ _ (by omega)]
       exact ensures_18 hw i (by omega))
    | (intro hov i hi hw
       have hl : 0 ≤ Pure.stationLine a_1 ↑i ∧ Pure.stationLine a_1 ↑i + 1 < ↑a_3.cells.size := by
         obtain ⟨m0, m1, _, _⟩ := ensures_22 i hi
         have hrl := ensures_21 (Pure.numberAt a_1.stationRow ↑i 0).toNat (by omega)
         unfold Pure.stationLine
         rw [numberAt_eq a_1.rowLine, if_pos ⟨m0, by omega⟩]
         constructor <;> omega
       have hx : 0 ≤ Pure.numberAt a_1.stationX ↑i 0 ∧ Pure.numberAt a_1.stationX ↑i 0 < width := by
         rw [numberAt_in _ _ _ (by omega)]; exact ensures_18 hw i (by omega)
       obtain ⟨k1, k2, k3, k4, k5, k6⟩ := ensures_3_1 i hi
       have hM0 : 0 ≤ a_2.markStart + ↑i := by omega
       have hMl : a_2.markStart + ↑i < ↑a_2.commands.size := by omega
       rw [commandAt_eq, if_pos ⟨hM0, hMl⟩] at k1 k2 k3 k4 k5 k6
       have hsel : ¬a_2.commands[(a_2.markStart + ↑i).toNat]!.selected = true := by
         rw [ensures_7_1 _ (by omega)]; omega
       obtain ⟨mk1, mk2, mk3⟩ := mark_cell stations[i]!.status ascii
       have hpc : ¬Pure.plainCell (JSString.slice a_2.commands[(a_2.markStart + ↑i).toNat]!.text ↑(0:Nat) (↑(0:Nat) + 1)) = " " := by
         rw [k5]; simp only [Nat.cast_zero, zero_add]; rw [mk2]; exact mk3
       have h := ensures_5_2 hov _ (by omega) k1 k2 (by rw [k4]; exact hl.1) (by rw [k4]; omega) (by rw [k3]; exact hx.1) 0 (by rw [k5]; omega) hpc (by rw [k3]; simpa using hx.2)
       rw [k4, k3, k5] at h
       simp only [Nat.cast_zero, add_zero, zero_add] at h
       rw [mk2, tone_code _ _ hsel k6] at h
       refine ⟨h.1, h.2.1, ?_⟩
       rw [h.2.2]
       omega)
    | (intro h; have := ensures_23 h; omega)
    | (intro i hi
       obtain ⟨m0, m1, _, _⟩ := ensures_22 i hi
       have hrl := ensures_21 (Pure.numberAt a_2.stationRow ↑i 0).toNat (by omega)
       unfold Pure.stationLine
       rw [numberAt_eq a_2.rowLine, if_pos ⟨m0, by omega⟩]
       constructor <;> omega)
    | (intro hw i hi
       rw [numberAt_in _ _ _ (by omega)]
       exact ensures_18 hw i (by omega))
    | (intro hov i hi hw
       have hl : 0 ≤ Pure.stationLine a_2 ↑i ∧ Pure.stationLine a_2 ↑i + 1 < ↑a_4.cells.size := by
         obtain ⟨m0, m1, _, _⟩ := ensures_22 i hi
         have hrl := ensures_21 (Pure.numberAt a_2.stationRow ↑i 0).toNat (by omega)
         unfold Pure.stationLine
         rw [numberAt_eq a_2.rowLine, if_pos ⟨m0, by omega⟩]
         constructor <;> omega
       have hx : 0 ≤ Pure.numberAt a_2.stationX ↑i 0 ∧ Pure.numberAt a_2.stationX ↑i 0 < width := by
         rw [numberAt_in _ _ _ (by omega)]; exact ensures_18 hw i (by omega)
       obtain ⟨k1, k2, k3, k4, k5, k6⟩ := ensures_3_1 i hi
       have hM0 : 0 ≤ a_3.markStart + ↑i := by omega
       have hMl : a_3.markStart + ↑i < ↑a_3.commands.size := by omega
       rw [commandAt_eq, if_pos ⟨hM0, hMl⟩] at k1 k2 k3 k4 k5 k6
       have hsel : ¬a_3.commands[(a_3.markStart + ↑i).toNat]!.selected = true := by
         rw [ensures_7_1 _ (by omega)]; omega
       obtain ⟨mk1, mk2, mk3⟩ := mark_cell stations[i]!.status ascii
       have hpc : ¬Pure.plainCell (JSString.slice a_3.commands[(a_3.markStart + ↑i).toNat]!.text ↑(0:Nat) (↑(0:Nat) + 1)) = " " := by
         rw [k5]; simp only [Nat.cast_zero, zero_add]; rw [mk2]; exact mk3
       have h := ensures_5_2 hov _ (by omega) k1 k2 (by rw [k4]; exact hl.1) (by rw [k4]; omega) (by rw [k3]; exact hx.1) 0 (by rw [k5]; omega) hpc (by rw [k3]; simpa using hx.2)
       rw [k4, k3, k5] at h
       simp only [Nat.cast_zero, add_zero, zero_add] at h
       rw [mk2, tone_code _ _ hsel k6] at h
       refine ⟨h.1, h.2.1, ?_⟩
       rw [h.2.2]
       omega)
    | (constructor
       · intro _; left; rw [← ensures_1]; exact if_cond
       · intro _
         have ha : a < stations.size := by rw [ensures_1]; exact selectedFrom_lt stations _ 0 rfl (by rw [← ensures_1]; exact if_cond)
         have := ensures_11_1 if_cond ha
         omega)
    | (constructor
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
           try rw [Int.toNat_of_nonneg h0] at hr
           exact ensures_13_1 h0 hm hr.1 hr.2)
    | (trace_state; sorry)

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

