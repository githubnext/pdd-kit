import «metro-map.def»
import «metro-map.spec»

set_option velvet.semantics.termination "total"

open MetroMap

prove_correct larger by
  velvet_vcgen [larger] with (expose_names; try finish)
  all_goals (unfold Pure.larger; split_ifs <;> omega)

prove_correct smaller by
  velvet_vcgen [smaller] with (expose_names; try finish)
  all_goals (unfold Pure.smaller; split_ifs <;> omega)

prove_correct numberFrom by
  velvet_vcgen [numberFrom] with (expose_names; try finish)

prove_correct numberAt by
  velvet_vcgen [numberAt] with (expose_names; try finish)

prove_correct textFrom by
  velvet_vcgen [textFrom] with (expose_names; try finish)

prove_correct textAt by
  velvet_vcgen [textAt] with (expose_names; try finish)

prove_correct flagFrom by
  velvet_vcgen [flagFrom] with (expose_names; try finish)

prove_correct flagAt by
  velvet_vcgen [flagAt] with (expose_names; try finish)

prove_correct numberOf by
  velvet_vcgen [numberOf] with (expose_names; try finish)
  all_goals first
    | (intro _; exact ⟨rfl, by simp [Pure.numberAt]⟩)
    | (by_cases hh : hit = true
       · exact invariant_2 hh
       · obtain ⟨h1, h2⟩ := invariant_3 hh
         have hk : xs.size ≤ k := by simp [hh] at h_done_with; omega
         rw [← h2, numberFrom_end _ _ _ _ hk]
         exact h1)
    | (intro _
       have hl : k < xs.size ∧ hit = false := by simpa using h_loop
       obtain ⟨_, h2⟩ := invariant_3 (by simp [hl.2])
       rw [← h2, numberFrom_hit _ _ _ _ hl.1 if_cond])
    | (intro hh
       have hl : k < xs.size := by simp [hh] at h_loop; omega
       obtain ⟨h1, h2⟩ := invariant_3 hh
       exact ⟨h1, by rw [← h2, numberFrom_miss _ _ _ _ hl if_cond]⟩)

prove_correct textOf by
  velvet_vcgen [textOf] with (expose_names; try finish)
  all_goals first
    | (intro _; exact ⟨rfl, by simp [Pure.textAt]⟩)
    | (by_cases hh : hit = true
       · exact invariant_2 hh
       · obtain ⟨h1, h2⟩ := invariant_3 hh
         have hk : xs.size ≤ k := by simp [hh] at h_done_with; omega
         rw [← h2, textFrom_end _ _ _ hk]
         exact h1)
    | (intro _
       have hl : k < xs.size ∧ hit = false := by simpa using h_loop
       obtain ⟨_, h2⟩ := invariant_3 (by simp [hl.2])
       rw [← h2, textFrom_hit _ _ _ hl.1 if_cond])
    | (intro hh
       have hl : k < xs.size := by simp [hh] at h_loop; omega
       obtain ⟨h1, h2⟩ := invariant_3 hh
       exact ⟨h1, by rw [← h2, textFrom_miss _ _ _ hl if_cond]⟩)

prove_correct flagOf by
  velvet_vcgen [flagOf] with (expose_names; try finish)
  all_goals first
    | (intro _; refine ⟨Bool.false_ne_true, ?_⟩; simp [Pure.flagAt]; done)
    | (intro _; exact ⟨rfl, by simp [Pure.flagAt]⟩)
    | (by_cases hh : hit = true
       · exact invariant_2 hh
       · obtain ⟨h1, h2⟩ := invariant_3 hh
         have hk : xs.size ≤ k := by simp [hh] at h_done_with; omega
         rw [← h2, flagFrom_end _ _ _ hk]
         simpa using h1)
    | (intro _
       have hl : k < xs.size ∧ hit = false := by simpa using h_loop
       obtain ⟨_, h2⟩ := invariant_3 (by simp [hl.2])
       rw [← h2, flagFrom_hit _ _ _ hl.1 if_cond])
    | (intro hh
       have hl : k < xs.size := by simp [hh] at h_loop; omega
       obtain ⟨h1, h2⟩ := invariant_3 hh
       exact ⟨h1, by rw [← h2, flagFrom_miss _ _ _ hl if_cond]⟩)

prove_correct milestoneAt by
  velvet_vcgen [milestoneAt] with (expose_names; try finish)

prove_correct reached by
  velvet_vcgen [reached] with (expose_names; try finish)

prove_correct repeated by
  velvet_vcgen [repeated] with (expose_names; try finish)

prove_correct repeatOf by
  velvet_vcgen [repeatOf] with (expose_names; try finish)
  all_goals first
    | exact (repeated_none text 0 (by omega)).symm
    | (rcases invariant_2 with h | h
       · have : n = count := by omega
         subst this; exact invariant_3
       · subst h
         rw [invariant_3, repeated_none text 0 (by omega), repeated_none text count (by omega)])
    | (obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le invariant_1
       rw [invariant_3, repeated_snoc])

prove_correct glyph by
  velvet_vcgen [glyph] with (expose_names; try finish)
  all_goals (intro h; subst h; simp [Pure.glyph])

prove_correct stationMark by
  velvet_vcgen [stationMark] with (expose_names; try finish)
  all_goals first
    | (intro h; subst h; simp [Pure.stationMark])
    | (intro h1 h2 h3; simp [Pure.stationMark, h1, h2, h3])

prove_correct statusTone by
  velvet_vcgen [statusTone] with (expose_names; try finish)
  all_goals first
    | (intro h; subst h; simp [Pure.statusTone])
    | (intro h1 h2 h3; simp [Pure.statusTone, h1, h2, h3])

prove_correct labelTone by
  velvet_vcgen [labelTone] with (expose_names; try finish)
  all_goals first
    | (intro h; subst h; simp [Pure.labelTone])
    | (intro h1 h2; simp [Pure.labelTone, h1, h2])

prove_correct cut by
  velvet_vcgen [cut] with (expose_names; try finish)
  all_goals first
    | exact (cut_eq text room ascii).1
    | exact (cut_eq text room ascii).2.1
    | exact (cut_eq text room ascii).2.2
    | (intro h; exact (cut_eq text room ascii).2.1 h.1 h.2)
    | (intro h; exact (cut_eq text room ascii).2.2 h.1 h.2)

prove_correct triesWord by
  velvet_vcgen [triesWord] with (expose_names; try finish)

prove_correct capNote by
  velvet_vcgen [capNote] with (expose_names; try finish)

prove_correct redoneNote by
  velvet_vcgen [redoneNote] with (expose_names; try finish)

prove_correct repairsNote by
  velvet_vcgen [repairsNote] with (expose_names; try finish)

prove_correct hasLoopNote by
  velvet_vcgen [hasLoopNote] with (expose_names; try finish)

prove_correct mayStop by
  velvet_vcgen [mayStop] with (expose_names; try finish)

prove_correct notesUnder by
  velvet_vcgen [notesUnder] with (expose_names; try finish)

set_option maxHeartbeats 1600000 in
prove_correct noteTexts by
  velvet_vcgen [noteTexts] with (expose_names; try finish)
  all_goals first
    | (unfold Pure.notesUnder Pure.hasLoopNote Pure.mayStop
       simp only [Array.size_push, List.size_toArray, List.length_nil]
       split_ifs <;> first | omega | (simp_all; done) | (exfalso; simp_all))
    | (intro h
       have ha : a = Pure.glyph "loop" ascii := by rw [ensures_25 rfl]; simp [Pure.glyph]
       rw [ha]
       refine ⟨by simp, ?_⟩
       simp only [push_get_first, Array.size_push, List.size_toArray, List.length_nil]
       simp
       simp [Pure.triesWord])
    | (intro h1 h2 h3
       have ha : a = Pure.glyph "loop" ascii := by rw [ensures_25 rfl]; simp [Pure.glyph]
       rw [ha]
       refine ⟨by simp, ?_⟩
       simp only [push_get_first, Array.size_push, List.size_toArray, List.length_nil]
       simp
       simp [Pure.capNote])
    | (intro h; exfalso; simp [Pure.mayStop] at h; simp_all; done)
    | (intro h
       refine ⟨by simp, ?_⟩
       rw [push_get_at (by simp)]
       done)

prove_correct noteTones by
  velvet_vcgen [noteTones] with (expose_names; try finish)
  all_goals first
    | (unfold Pure.notesUnder Pure.hasLoopNote Pure.mayStop
       simp only [Array.size_push, List.size_toArray, List.length_nil]
       split_ifs <;> first | omega | (simp_all; done) | (exfalso; simp_all))
    | (simp_all [Pure.notesUnder, Pure.hasLoopNote, Pure.mayStop, Pure.capNote]; done)

prove_correct moveText by
  velvet_vcgen [moveText] with (expose_names; try finish)

prove_correct mapTexts by
  velvet_vcgen [mapTexts] with (expose_names; try finish)

prove_correct stationWidth by
  velvet_vcgen [stationWidth] with (expose_names; try finish)

prove_correct noteCount by
  velvet_vcgen [noteCount] with (expose_names; try finish)

prove_correct placeSnake by
  velvet_vcgen [placeSnake] with (expose_names; try finish)
  all_goals (have hl := rowLength_spec start count perRow)
  all_goals try (push_cast; omega)
  all_goals try (simp only [Array.size_push]; push_cast; omega)
  all_goals try exact snake_last rows slots start row slot invariant_15 invariant_16
  all_goals try exact snake_before rows start row slot invariant_15 invariant_23
  all_goals try exact snake_steps rows slots start row slot invariant_15 invariant_16 invariant_22 invariant_23 invariant_24
  all_goals try exact snake_slots slots start perRow _ slot invariant_16 h_loop_1 invariant_13 invariant_25
  all_goals try exact snake_rows rows row invariant_18 invariant_26
  all_goals try exact snake_full rows slots start row perRow count slot invariant_15 invariant_16 invariant_17 invariant_22 invariant_23 invariant_27 invariant_28
  all_goals try exact snake_keep slots _ start perRow count (by omega) invariant_27
  all_goals try exact snake_first rows slots start row slot (by omega) invariant_15 invariant_16 invariant_19 invariant_21
  all_goals (simp only [natCast_def] at *)
  all_goals try (push_cast; omega)
  all_goals try (simp only [Array.size_push]; push_cast; omega)
  all_goals try exact snake_last rows slots start row slot invariant_15 invariant_16
  all_goals try exact snake_before rows start row slot invariant_15 invariant_23
  all_goals try exact snake_steps rows slots start row slot invariant_15 invariant_16 invariant_22 invariant_23 invariant_24
  all_goals try exact snake_slots slots start perRow _ slot invariant_16 h_loop_1 invariant_13 invariant_25
  all_goals try exact snake_rows rows row invariant_18 invariant_26
  all_goals try exact snake_full rows slots start row perRow count slot invariant_15 invariant_16 invariant_17 invariant_22 invariant_23 invariant_27 invariant_28
  all_goals try exact snake_keep slots _ start perRow count (by omega) invariant_27
  all_goals try exact snake_first rows slots start row slot (by omega) invariant_15 invariant_16 invariant_19 invariant_21
  all_goals try (rw [natCast_def] at h_loop_1; rw [Int.toNat_lt_toNat (by omega)]; push_cast; omega)
  all_goals first
    | (intro h
       obtain ⟨a, b, _⟩ := invariant_6 (by omega)
       exact ⟨by omega, by omega, a, b⟩)
    | (intro h
       have hsl : (slot : Int) = rowLength start count perRow := by omega
       obtain ⟨_, _, a, b⟩ := invariant_21 (by omega)
       obtain ⟨_, _, c, _⟩ := invariant_22 (by omega)
       have e : (start + rowLength start count perRow - 1).toNat = rows.size - 1 := by omega
       rw [e]; exact ⟨a, b, by omega⟩)
    | (intro h hc
       have hsl : (slot : Int) = rowLength start count perRow := by omega
       have hp := invariant_29 hc
       obtain ⟨_, _, _, d⟩ := invariant_22 (by omega)
       have e : (start + rowLength start count perRow - 1).toNat = slots.size - 1 := by omega
       rw [e]; omega)

prove_correct stationColumns by
  velvet_vcgen [stationColumns] with (expose_names; try finish)

prove_correct tagFrom by
  velvet_vcgen [tagFrom] with (expose_names; try finish)

prove_correct tagIn by
  velvet_vcgen [tagIn] with (expose_names; try finish)
  all_goals first
    | (by_cases hf : found = true
       · rw [hf, invariant_2 hf]
       · have hk : tags.size ≤ t := by simp [hf] at h_done_with; omega
         rw [← invariant_3 hf, tagFrom_end _ _ _ _ hk]
         simpa using hf)
    | (intro _
       have hl : t < tags.size ∧ found = false := by simpa using h_loop
       rw [← invariant_3 (by simp [hl.2]), tagFrom_hit _ _ _ _ hl.1 (by simpa using if_cond)])
    | (intro hh
       have hl : t < tags.size := by simp [hh] at h_loop; omega
       rw [← invariant_3 hh, tagFrom_miss _ _ _ _ hl (by simpa using if_cond)])

prove_correct crossesRows by
  velvet_vcgen [crossesRows] with (expose_names; try finish)

prove_correct moveStarts by
  velvet_vcgen [moveStarts] with (expose_names; try finish)

prove_correct textEnds by
  velvet_vcgen [textEnds] with (expose_names; try finish)

prove_correct layoutFits by
  velvet_vcgen [layoutFits] with (expose_names; try finish)

prove_correct rowStarts by
  velvet_vcgen [rowStarts] with (expose_names; try finish)

prove_correct crossings by
  velvet_vcgen [crossings] with (expose_names; try finish)

prove_correct tagCountText by
  velvet_vcgen [tagCountText] with (expose_names; try finish)

prove_correct nextTagFrom by
  velvet_vcgen [nextTagFrom] with (expose_names; try finish)

set_option maxHeartbeats 1600000 in
prove_correct tagCounts by
  velvet_vcgen [tagCounts] with (expose_names)
  all_goals first
    | omega
    | rfl
    | (intro i hi; simp at hi; done)
    | (simp [Array.size_push]; omega)
    | (rw [← invariant_5, nextTagFrom_step _ _ _ _ _ _ _ h_loop_1, if_neg (by rw [← ensures_1_2, ← ensures_1_3]; simpa using if_cond)])
    | (rw [← invariant_5, nextTagFrom_step _ _ _ _ _ _ _ h_loop_1, if_pos (by rw [← ensures_1_2, ← ensures_1_3]; simpa using if_cond)]
       congr 1
       first | (rw [ensures_1_4]; unfold Pure.smaller; rfl) | (simp_all [Pure.smaller]))
    | (have hu : tags.size ≤ u := by omega
       have hn : nextTag = Pure.nextTagFrom tags rows xs a_1 a 0 turn := by
         rw [← invariant_5, nextTagFrom_end _ _ _ _ _ _ _ hu]
       intro i hi hti
       simp only [Array.size_push] at hi
       by_cases h : i < out.size
       · rw [push_get_lt h]; exact invariant_3 i h hti
       · have he : i = out.size := by omega
         rw [push_get_at he]
         have hit : i = t := by omega
         subst hit
         simp only [hn, ensures_1_4, ensures_1_5, ensures_1_6, ensures_1, ensures_1_1, ensures_1_2, ensures_1_3]
         simp [Pure.larger, Pure.tagCountText, and_assoc])

set_option maxHeartbeats 1600000 in
prove_correct metroLayout by
  velvet_vcgen [metroLayout] with (expose_names; try finish)
  all_goals first
    | (simp only [Pure.larger] at *; split_ifs at * <;> omega)

prove_correct putCommand by
  velvet_vcgen [putCommand] with (expose_names; try finish)

prove_correct rowCommands by
  velvet_vcgen [rowCommands] with (expose_names; try finish)

prove_correct stationLine by
  velvet_vcgen [stationLine] with (expose_names; try finish)

prove_correct lineOf by
  velvet_vcgen [lineOf] with (expose_names; try finish)
  all_goals (rw [ensures_1_1, ensures_1]; rfl)

prove_correct labelCode by
  velvet_vcgen [labelCode] with (expose_names; try finish)
  all_goals (intro h; simp [Pure.labelCode, h])

prove_correct labelCommands by
  velvet_vcgen [labelCommands] with (expose_names; try finish)
  all_goals (have hc := code_eq _ _ ensures_1_3 ensures_2)
  all_goals (
    intro m hm1 hm2
    simp only [Array.size_push] at hm1
    by_cases hlt : m < out.size
    · rw [push_get_lt hlt]; exact invariant_3 m hlt hm2
    · have he : m = out.size := by omega
      rw [push_get_at he]
      have hi : m = i := by omega
      subst hi
      exact ⟨rfl, ensures_1_1, by rw [ensures_1_2], ensures_1, by rw [ensures_1_4, hc, ensures_1]⟩)

prove_correct noteCommands by
  velvet_vcgen [noteCommands] with (expose_names; try finish)

prove_correct markCommands by
  velvet_vcgen [markCommands] with (expose_names; try finish)
  all_goals (have hm := mark_eq _ _ _ ensures_1_2 ensures_2 ensures_3 ensures_5)
  all_goals (have ht := tone_eq _ _ ensures_1_3 ensures_2_1 ensures_3_1 ensures_5_1)
  all_goals (
    intro m hm1 hm2
    simp only [Array.size_push] at hm1
    by_cases hlt : m < out.size
    · rw [push_get_lt hlt]; exact invariant_3 m hlt hm2
    · have he : m = out.size := by omega
      rw [push_get_at he]
      have hi : m = i := by omega
      subst hi
      exact ⟨rfl, ensures_1, ensures_1_1, hm, ht⟩)

prove_correct metroDraw by
  velvet_vcgen [metroDraw] with (expose_names; try finish)

prove_correct padded by
  velvet_vcgen [padded] with (expose_names; try finish)
  all_goals (have h1 : (" " : String).length = 1 := rfl
             simp only [String.length_append, h1, Nat.cast_add, Nat.cast_one]
             simp only [natCast_def] at *
             rw [Int.toNat_lt_toNat (by omega)]
             omega)

prove_correct withLine by
  velvet_vcgen [withLine] with (expose_names; try finish)

prove_correct canvasPut by
  velvet_vcgen [canvasPut] with (expose_names; try finish)

prove_correct startsAt by
  velvet_vcgen [startsAt] with (expose_names; try finish)

prove_correct canvasDown by
  velvet_vcgen [canvasDown] with (expose_names; try finish)

prove_correct drawnLength by
  velvet_vcgen [drawnLength] with (expose_names; try finish)

prove_correct metroCompose by
  velvet_vcgen [metroCompose] with (expose_names; try finish)
  all_goals (have hb := shown_bound a_2 width (ensures_2 (Int.natCast_nonneg _)))
  all_goals first
    | exact push_slice_bound _ _ _ _ (ensures_2_1 hb.1) (Int.le_trans ensures_1_3 hb.2) invariant_9
    | exact push_slice_bound _ _ _ _ (ensures_2_1 hb.1) (Int.le_trans ensures_1_3 hb.2) invariant_10

prove_correct metroDrawn by
  velvet_vcgen [metroDrawn] with (expose_names; try finish)

prove_correct metroMap by
  velvet_vcgen [metroMap] with (expose_names; try finish)

prove_correct spotFourthStationWraps by
  velvet_vcgen [spotFourthStationWraps] with (expose_names; try finish)

prove_correct spotFifthStationSlot by
  velvet_vcgen [spotFifthStationSlot] with (expose_names; try finish)

prove_correct spotLeftwardRowStartsRight by
  velvet_vcgen [spotLeftwardRowStartsRight] with (expose_names; try finish)

prove_correct spotNarrowColumn by
  velvet_vcgen [spotNarrowColumn] with (expose_names; try finish)

prove_correct spotSecondMarkColumn by
  velvet_vcgen [spotSecondMarkColumn] with (expose_names; try finish)
  all_goals first
    | (have hs : a.size = 2 := by rw [ensures_1]; rfl
       have h := ensures_2 1 (by omega) (by simp)
       simp only [show 1 < a.size by omega, ↓reduceIte, h.2.1]
       simp [Pure.numberAt, Pure.numberFrom])

prove_correct spotSecondMark by
  velvet_vcgen [spotSecondMark] with (expose_names; try finish)
  all_goals first
    | (have hs : a.size = 2 := by rw [ensures_1]; rfl
       have h := ensures_2 1 (by omega) (by simp)
       simp only [show 1 < a.size by omega, ↓reduceIte, h.2.2.2.1]
       simp [Pure.stationMark])

prove_correct spotSecondMarkAscii by
  velvet_vcgen [spotSecondMarkAscii] with (expose_names; try finish)
  all_goals first
    | (have hs : a.size = 2 := by rw [ensures_1]; rfl
       have h := ensures_2 1 (by omega) (by simp)
       simp only [show 1 < a.size by omega, ↓reduceIte, h.2.2.2.1]
       simp [Pure.stationMark])

prove_correct spotSelectedLabel by
  velvet_vcgen [spotSelectedLabel] with (expose_names; try finish)
  all_goals first
    | (have hs : a.size = 2 := by rw [ensures_1]; rfl
       have h := ensures_2 1 (by omega) (by simp)
       simp only [show 1 < a.size by omega, ↓reduceIte, h.2.2.2.2]
       simp [Pure.labelCode, Pure.labelTone, Pure.textAt, Pure.textFrom, repeated_nat]
       try rfl)

prove_correct spotPlainLabel by
  velvet_vcgen [spotPlainLabel] with (expose_names; try finish)
  all_goals first
    | (have hs : a.size = 2 := by rw [ensures_1]; rfl
       have h := ensures_2 0 (by omega) (by simp)
       simp only [show 0 < a.size by omega, ↓reduceIte, h.2.2.2.2]
       simp [Pure.labelCode, Pure.labelTone, Pure.textAt, Pure.textFrom, repeated_nat]
       try rfl)

prove_correct spotRowCut by
  velvet_vcgen [spotRowCut] with (expose_names; try finish)

prove_correct spotHeight by
  velvet_vcgen [spotHeight] with (expose_names; try finish)
  all_goals first
    | decide
    | (simp at ensures_1 ⊢; omega)
    | simp

prove_correct spotMarksUnicode by
  velvet_vcgen [spotMarksUnicode] with (expose_names; try finish)
  all_goals first
    | (have hs : a.size = 4 := by rw [ensures_1]; rfl
       have h0 := ensures_2 0 (by omega) (by simp)
       have h1 := ensures_2 1 (by omega) (by simp)
       have h2 := ensures_2 2 (by omega) (by simp)
       have h3 := ensures_2 3 (by omega) (by simp)
       simp only [hs, ↓reduceIte, h0.2.2.2.1, h1.2.2.2.1, h2.2.2.2.1, h3.2.2.2.1]
       simp [Pure.stationMark]
       try rfl)

prove_correct spotMarksAscii by
  velvet_vcgen [spotMarksAscii] with (expose_names; try finish)
  all_goals first
    | (have hs : a.size = 4 := by rw [ensures_1]; rfl
       have h0 := ensures_2 0 (by omega) (by simp)
       have h1 := ensures_2 1 (by omega) (by simp)
       have h2 := ensures_2 2 (by omega) (by simp)
       have h3 := ensures_2 3 (by omega) (by simp)
       simp only [hs, ↓reduceIte, h0.2.2.2.1, h1.2.2.2.1, h2.2.2.2.1, h3.2.2.2.1]
       simp [Pure.stationMark]
       try rfl)

prove_correct spotMarkTones by
  velvet_vcgen [spotMarkTones] with (expose_names; try finish)
  all_goals first
    | (have hs : a.size = 4 := by rw [ensures_1]; rfl
       have h0 := ensures_2 0 (by omega) (by simp)
       have h1 := ensures_2 1 (by omega) (by simp)
       have h2 := ensures_2 2 (by omega) (by simp)
       have h3 := ensures_2 3 (by omega) (by simp)
       simp only [hs, ↓reduceIte, h0.2.2.2.2, h1.2.2.2.2, h2.2.2.2.2, h3.2.2.2.2]
       simp [Pure.statusTone]
       try rfl)

prove_correct spotLabelTones by
  velvet_vcgen [spotLabelTones] with (expose_names; try finish)
  all_goals first
    | (have hs : a.size = 4 := by rw [ensures_1]; rfl
       have h0 := ensures_2 0 (by omega) (by simp)
       have h1 := ensures_2 1 (by omega) (by simp)
       have h2 := ensures_2 2 (by omega) (by simp)
       have h3 := ensures_2 3 (by omega) (by simp)
       simp only [hs, ↓reduceIte, h0.2.2.2.2, h1.2.2.2.2, h2.2.2.2.2, h3.2.2.2.2]
       simp [Pure.labelCode, Pure.labelTone, Pure.textAt, Pure.textFrom, repeated_nat]
       try rfl)

prove_correct spotEmptyMap by
  velvet_vcgen [spotEmptyMap] with (expose_names; try finish)
  all_goals (have h := ensures_3 (by simp); omega)

prove_correct spotOneStation by
  velvet_vcgen [spotOneStation] with (expose_names; try finish)

prove_correct spotEmptyLayout by
  velvet_vcgen [spotEmptyLayout] with (expose_names; try finish)
