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

prove_correct reachedFrom by
  velvet_vcgen [reachedFrom] with (expose_names; try finish)
  all_goals (trace_state; sorry)

prove_correct reachedAt by
  velvet_vcgen [reachedAt] with (expose_names; try finish)
  all_goals (trace_state; sorry)

prove_correct reached by
  velvet_vcgen [reached] with (expose_names; try finish)
  all_goals first
    | (rw [Bool.eq_iff_iff, reachedAt_iff]
       have hk : (k : Int) = stations.size := by omega
       rw [← hk]
       exact Iff.of_eq invariant_2)
    | (trace_state; sorry)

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

prove_correct hasLoopNote by
  velvet_vcgen [hasLoopNote] with (expose_names; try finish)

prove_correct mayStop by
  velvet_vcgen [mayStop] with (expose_names; try finish)

prove_correct notesUnder by
  velvet_vcgen [notesUnder] with (expose_names; try finish)

prove_correct redoneNote by
  velvet_vcgen [redoneNote] with (expose_names; try finish)
  all_goals (trace_state; sorry)

prove_correct repairsNote by
  velvet_vcgen [repairsNote] with (expose_names; try finish)
  all_goals (trace_state; sorry)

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
    | (intro _
       have r1 : Int.repr 1 ++ " repair" = "1 repair" := by decide
       have r2 : " repair" ++ "s" = " repairs" := by decide
       first
       | (simp_all [Pure.hasLoopNote, Pure.redoneNote, Pure.repairsNote, Pure.glyph]; done)
       | (by_cases hr : station.repairs = 1 <;> simp_all [Pure.hasLoopNote, Pure.redoneNote, Pure.repairsNote, Pure.glyph, String.append_assoc] <;> split_ifs <;> simp_all <;> first | omega | (exfalso; omega)))
    | (trace_state; sorry)

prove_correct noteTones by
  velvet_vcgen [noteTones] with (expose_names; try finish)
  all_goals first
    | (unfold Pure.notesUnder Pure.hasLoopNote Pure.mayStop
       simp only [Array.size_push, List.size_toArray, List.length_nil]
       split_ifs <;> first | omega | (simp_all; done) | (exfalso; simp_all))
    | (simp_all [Pure.notesUnder, Pure.hasLoopNote, Pure.mayStop, Pure.capNote]; done)

prove_correct moveText by
  velvet_vcgen [moveText] with (expose_names; try finish)

prove_correct tagText by
  velvet_vcgen [tagText] with (expose_names; try finish)
  all_goals (trace_state; sorry)

prove_correct mapTexts by
  velvet_vcgen [mapTexts] with (expose_names; try finish)
  all_goals (try simp only [natCast_def] at *)
  all_goals first
    | (intro j hj
       rw [textAt_eq, if_pos (by simp only [Array.size_push]; omega)]
       by_cases hlt : j < labels.size
       · have hold := invariant_3 j (by omega)
         rw [textAt_eq, if_pos (by omega)] at hold
         simp only [Int.toNat_natCast] at hold ⊢
         rw [push_get_lt hlt]; exact hold
       · simp only [Int.toNat_natCast]
         rw [push_get_at (by omega)]
         have hji : j = i := by omega
         subst hji
         exact cut_of _ _ _ _ ensures_1 ensures_2 ensures_3)
    | (intro j hj
       rw [textAt_eq, if_pos (by simp only [Array.size_push]; omega)]
       simp only [Int.toNat_natCast]
       by_cases hlt : j < tagTexts.size
       · rw [push_get_lt hlt]
         have hold := invariant_6 j (by omega)
         rw [textAt_eq, if_pos (by omega)] at hold
         simpa using hold
       · rw [push_get_at (by omega)]
         have hji : j = t := by omega
         subst hji
         have hname : a_1 = Pure.cut tags[j]!.name (labelRoom width - (a + 1)) ascii := cut_of _ _ _ _ ensures_1_1 ensures_2 ensures_3
         have hm : Pure.larger (↑(statusMarkOf tags[j]!.status false).length) (↑(statusMarkOf tags[j]!.status true).length) = a := by
           rw [ensures_1]; unfold Pure.larger; split_ifs <;> omega
         unfold Pure.tagText
         dsimp only
         rw [hm, ← hname]
         first
         | (rw [if_pos if_cond]; exact cut_of _ _ _ _ ensures_1_2 ensures_2_1 ensures_3_1)
         | (rw [if_neg if_cond]))
    | (trace_state; sorry)

set_option maxHeartbeats 4000000 in
prove_correct stationWidth by
  velvet_vcgen [stationWidth] with (expose_names; try finish)
  all_goals first
    | (rw [ensures_1_1, ensures_1]; unfold Pure.larger; split_ifs <;> omega)
    | (trace_state; sorry)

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

set_option maxHeartbeats 4000000 in
prove_correct textEnds by
  velvet_vcgen [textEnds] with (expose_names)
  all_goals (try simp only [natCast_def] at *)
  all_goals (try simp only [Array.size_push])
  all_goals first
    | omega
    | (simp; done)
    | assumption
    | (intro m hm; exact invariant_3 m (by omega))
    | (intro u hu; exact invariant_7 u (by omega))
    | (intro m hm
       try simp only [Array.size_push] at hm
       by_cases hlt : m < ends.size
       · rw [push_get_lt hlt]; exact invariant_3 m (by omega)
       · rw [push_get_at (by omega)]
         have hmi : m = i := by omega
         subst hmi
         rw [ensures_1, numberAt_in _ _ _ (by omega), sharedEnd_spec]
         split_ifs <;> constructor <;> omega)
    | (intro m hm
       rw [push_get_lt (by omega)]
       first | exact invariant_6 m hm | exact invariant_9 m hm)
    | (intro u hu
       by_cases hut : u < t
       · rw [push_get_lt (by omega)]; exact invariant_7 u hut
       · have hu' : u = t := by omega
         subst hu'
         rw [push_get_at (by omega), ensures_1_1, sharedEnd_spec, ensures_1_4, ensures_1_5, ← ensures_1_2, ← ensures_1_3]
         split_ifs <;> constructor <;> omega)
    | (intro u hu
       rw [push_get_lt (by omega)]
       exact invariant_10 u hu)
    | (trace_state; sorry)

set_option maxHeartbeats 4000000 in
prove_correct layoutCandidate by
  velvet_vcgen [layoutCandidate] with (expose_names; try finish)
  all_goals first
    | (intro i hi
       try simp only [natCast_def] at *
       obtain ⟨h1, h2⟩ := ensures_2_2 i (by omega)
       have ht := (turnColumn_spec a_3).1 i (by omega)
       exact ⟨by omega, by omega⟩)
    | (intro t ht
       obtain ⟨h1, h2⟩ := ensures_3_1 t ht
       have hc := (turnColumn_spec a_3).1 (a_1.size + t) (by omega)
       exact ⟨by omega, by omega⟩)
    | (trace_state; sorry)

set_option maxHeartbeats 4000000 in
prove_correct rowStarts by
  velvet_vcgen [rowStarts] with (expose_names)
  all_goals (try simp only [natCast_def] at *)
  all_goals first
    | omega
    | (simp; done)
    | (intro h; omega)
    | (intro h; simp at h; done)
    | (have hs : i = rows.size := by omega
       subst hs
       first
       | exact invariant_2
       | exact invariant_3
       | exact invariant_4
       | exact invariant_5)
    | (simp only [Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq, Decidable.not_not] at if_cond if_cond_1
       have hi0 : i = 0 := by omega
       subst hi0
       have h3 := invariant_3 rfl
       first
       | (intro _; simp [h3]; have := require_1 (by omega); omega)
       | (intro r hr
          simp only [Array.size_push] at hr
          have hr0 : r = starts.size := by omega
          rw [push_get_at hr0]; exact ⟨by omega, by omega⟩)
       | (intro m hm
          have hm0 : m = 0 := by omega
          subst hm0
          have h1 := require_1 (by omega)
          refine ⟨by omega, by simp only [Array.size_push]; omega, ?_, ?_⟩
          · rw [push_get_at (by omega)]; try simp
          · intro hc; simp only [Array.size_push] at hc; omega))
    | (have ha : 0 < i → a = rows[i - 1]! := by
         intro h; rw [ensures_1, numberAt_eq, if_pos (by omega)]; congr 1; omega
       simp only [Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq, Decidable.not_not] at if_cond if_cond_1
       have hi : 0 < i := by omega
       have hr := require_2 (i - 1) (by omega)
       rw [show i - 1 + 1 = i by omega] at hr
       have hprev := invariant_5 (i - 1) (by omega)
       have h2 := invariant_2 hi
       first
       | (have hstep : rows[i]! = rows[i - 1]! + 1 := by
            rcases hr with h | h
            · exact absurd (h.trans (ha hi).symm) if_cond_1
            · exact h
          first
          | (intro _; simp only [Array.size_push]; rw [show i + 1 - 1 = i by omega]; omega)
          | (intro r hr
             simp only [Array.size_push] at hr
             by_cases hrl : r < starts.size
             · rw [push_get_lt hrl]; obtain ⟨q1, q2⟩ := invariant_4 r hrl; exact ⟨q1, by omega⟩
             · rw [push_get_at (by omega)]; exact ⟨by omega, by omega⟩)
          | (intro m hm
             simp only [Array.size_push]
             by_cases hmi : m < i
             · obtain ⟨h0, h1, h2', h3⟩ := invariant_5 m hmi
               refine ⟨h0, by omega, ?_, ?_⟩
               · rw [push_get_lt (by omega)]; exact h2'
               · intro hc
                 by_cases hc' : rows[m]! + 1 < starts.size
                 · rw [push_get_lt (by omega)]; exact h3 hc'
                 · rw [push_get_at (by omega)]; omega
             · have hmi' : m = i := by omega
               subst hmi'
               refine ⟨by omega, by omega, ?_, ?_⟩
               · rw [push_get_at (by omega)]
               · intro hc; omega))
       | (have hsame : rows[i]! = rows[i - 1]! := by rw [ha hi] at if_cond_1; exact if_cond_1
          first
          | (intro _; rw [show i + 1 - 1 = i by omega]; omega)
          | (intro r hr; have := invariant_4 r hr; omega)
          | (intro m hm
             by_cases hmi : m < i
             · exact invariant_5 m hmi
             · have hmi' : m = i := by omega
               subst hmi'
               obtain ⟨h0, h1, h2', h3⟩ := hprev
               refine ⟨by omega, by omega, ?_, ?_⟩
               · rw [hsame]; omega
               · intro hc; omega)))
    | (trace_state; sorry)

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

set_option maxHeartbeats 4000000 in
prove_correct chooseLayout by
  velvet_vcgen [chooseLayout] with (expose_names; try finish)
  all_goals (try simp only [natCast_def] at *)
  all_goals first
    | (intro k hk
       simp only [Array.size_push] at hk
       simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at if_cond
       by_cases hkj : k < fits.size
       · rw [push_get_lt hkj, invariant_5 k hkj]
         constructor
         · rintro ⟨h, _⟩; rw [if_cond.1.2] at h; exact absurd h (by decide)
         · rintro ⟨_, h⟩; exfalso; have := perRowChoice_inj k j (by omega) (by omega) h; omega
       · have hk' : k = fits.size := by omega
         rw [push_get_at hk']
         subst hk'
         simp [invariant_2])
    | (intro k hk
       simp only [Array.size_push] at hk
       by_cases hkj : k < fits.size
       · rw [push_get_lt hkj, invariant_5 k hkj]
       · have hk' : k = fits.size := by omega
         rw [push_get_at hk']
         simp only [Bool.false_eq_true, false_iff, not_and]
         intro hf hc
         obtain ⟨k0, hk0, hc0⟩ := invariant_6 hf
         have := perRowChoice_inj k0 k (by omega) (by omega) (by rw [hc0, hc])
         omega)
    | (intro hf; obtain ⟨k0, hk0, hc0⟩ := invariant_6 hf; refine ⟨k0, ?_, hc0⟩; simp; omega)
    | (intro _; refine ⟨fits.size, ?_, ?_⟩ <;> simp [invariant_2]; done)
    | (have hpick := pick_perRow fits found picked invariant_5 invariant_6 invariant_3 (fun h => (invariant_4 h).2.1)
       have hper : (if narrow = true then 1 else stationsPerRow fits) = picked := by
         split_ifs with hn
         · have : ¬found = true := fun h => (invariant_4 h).1 hn
           exact (invariant_3 this).symm
         · exact hpick
       try simp only [] at *
       rw [hper]
       first
         | omega
         | (by_cases hf : found = true
            · have := (invariant_4 hf).2.1; omega
            · have := invariant_3 hf; omega)
         | (intro hn hp
            by_cases hf : found = true
            · first | exact (invariant_4 hf).2.2 | (exfalso; simp_all)
            · have := invariant_3 hf; omega)
         | assumption
         | (have hf : found = true := by simpa using if_cond
            first
              | exact invariant_7 hf
              | exact invariant_8 hf
              | exact invariant_9 hf
              | exact invariant_10 hf
              | exact invariant_11 hf
              | exact invariant_12 hf
              | exact invariant_13 hf
              | exact invariant_14 hf
              | exact invariant_15 hf))
    | (trace_state; sorry)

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
       | (have := invariant_13 q (by omega); omega)
       | (have := invariant_18 q (by omega); omega))
    | (intro q hq
       simp only [Array.size_push] at hq
       by_cases hql : q < rowLine.size
       · rw [push_get_lt hql]
         first
         | (have := invariant_18 q hql; omega)
         | (have := invariant_13 q hql; omega)
         | (have := invariant_24 q hql; have := invariant_20; omega)
         | (have := invariant_6 q hql; omega)
       · rw [push_get_at (by omega)]
         first | omega | (have := invariant_20; omega))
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
    | (intro h
       have h0 : a_3.size = 0 := ensures_2_3 (by omega)
       exact invariant_8 (by omega))
    | (trace_state; sorry)

prove_correct selectedFrom by
  velvet_vcgen [selectedFrom] with (expose_names; try finish)

prove_correct selectedMoveFrom by
  velvet_vcgen [selectedMoveFrom] with (expose_names; try finish)

prove_correct firstSelected by
  velvet_vcgen [firstSelected] with (expose_names; try finish)
  all_goals first
    | (intro h; exfalso; simp [noStation] at h; done)
    | (by_cases hf : found < 0
       · obtain ⟨h1, h2⟩ := invariant_2 hf
         have hk : stations.size ≤ k := by simp [hf] at h_done_with; omega
         rw [h1, ← h2, selectedFrom_end _ _ hk]
       · exact invariant_3 (by omega))
    | (intro _
       have hl : k < stations.size ∧ found < 0 := by simpa using h_loop
       obtain ⟨_, h2⟩ := invariant_2 hl.2
       rw [← h2, selectedFrom_hit _ _ hl.1 if_cond])
    | (intro hf
       have hl : k < stations.size := by simp [hf] at h_loop; omega
       obtain ⟨h1, h2⟩ := invariant_2 hf
       exact ⟨h1, by rw [← h2, selectedFrom_miss _ _ hl if_cond]⟩)

prove_correct firstSelectedMove by
  velvet_vcgen [firstSelectedMove] with (expose_names; try finish)
  all_goals first
    | (intro h; exfalso; simp [noStation] at h; done)
    | (by_cases hf : found < 0
       · obtain ⟨h1, h2⟩ := invariant_2 hf
         have hk : moves.size ≤ k := by simp [hf] at h_done_with; omega
         rw [h1, ← h2, selectedMoveFrom_end _ _ hk]
       · exact invariant_3 (by omega))
    | (intro _
       have hl : k < moves.size ∧ found < 0 := by simpa using h_loop
       obtain ⟨_, h2⟩ := invariant_2 hl.2
       rw [← h2, selectedMoveFrom_hit _ _ hl.1 if_cond])
    | (intro hf
       have hl : k < moves.size := by simp [hf] at h_loop; omega
       obtain ⟨h1, h2⟩ := invariant_2 hf
       exact ⟨h1, by rw [← h2, selectedMoveFrom_miss _ _ hl if_cond]⟩)

prove_correct commandFrom by
  velvet_vcgen [commandFrom] with (expose_names; try finish)

prove_correct commandAt by
  velvet_vcgen [commandAt] with (expose_names; try finish)

prove_correct markSelected by
  velvet_vcgen [markSelected] with (expose_names; try finish)

prove_correct lineCommand by
  velvet_vcgen [lineCommand] with (expose_names; try finish)
  all_goals (trace_state; sorry)

prove_correct textCommand by
  velvet_vcgen [textCommand] with (expose_names; try finish)
  all_goals (simp [Pure.textCommand])

prove_correct rowSegments by
  velvet_vcgen [rowSegments] with (expose_names; try finish)
  all_goals (trace_state; sorry)

prove_correct turnInto by
  velvet_vcgen [turnInto] with (expose_names; try finish)
  all_goals (trace_state; sorry)

prove_correct turnOnward by
  velvet_vcgen [turnOnward] with (expose_names; try finish)
  all_goals (trace_state; sorry)

set_option maxHeartbeats 4000000 in
prove_correct rowLines by
  velvet_vcgen [rowLines] with (expose_names; try finish)
  all_goals first
    | (intro c hc
       simp only [Array.size_append] at hc
       by_cases h1 : c < a.size
       · rw [append_get_lt (by simp; omega), append_get_lt h1]
         obtain ⟨k1, k2, k3, _⟩ := ensures_1 c h1
         exact ⟨k1, k2, k3⟩
       · by_cases h2 : c < a.size + a_1.size
         · rw [append_get_lt (by simp; omega), append_get_ge (by omega) (by omega)]
           obtain ⟨k1, k2, k3, _⟩ := ensures_2 (c - a.size) (by omega)
           exact ⟨k1, k2, k3⟩
         · rw [append_get_ge (by simp; omega) (by simp; omega)]
           obtain ⟨k1, k2, k3, _⟩ := ensures_2_1 (c - (a ++ a_1).size) (by simp; omega)
           exact ⟨k1, k2, k3⟩)
    | (trace_state; sorry)

set_option maxHeartbeats 8000000 in
prove_correct rowCommands by
  velvet_vcgen [rowCommands] with (expose_names; try finish)
  all_goals first
    | (intro h; simp [noStation] at h)
    | (trace_state; sorry)

prove_correct stationLine by
  velvet_vcgen [stationLine] with (expose_names; try finish)

prove_correct lineOf by
  velvet_vcgen [lineOf] with (expose_names; try finish)
  all_goals (rw [ensures_1_1, ensures_1]; rfl)

prove_correct labelCommands by
  velvet_vcgen [labelCommands] with (expose_names; try finish)
  all_goals first
    | (intro m hm hms
       simp only [Array.size_push] at hm
       by_cases hlt : m < out.size
       · rw [push_get_lt hlt]; exact invariant_3 m hlt hms
       · have he : m = out.size := by omega
         rw [push_get_at he]
         have hmi : m = i := by omega
         subst hmi
         refine ⟨ensures_1_5, ensures_6, ensures_7, by rw [ensures_2_1, ensures_1_1], by rw [ensures_3_1, ensures_1_2], by rw [ensures_4, ensures_1], ?_⟩
         rw [ensures_5, ensures_1_4, ensures_1, labelTone_of _ _ ensures_1_3 ensures_2 ensures_3])

prove_correct noteCommands by
  velvet_vcgen [noteCommands] with (expose_names; try finish)

prove_correct markCommands by
  velvet_vcgen [markCommands] with (expose_names; try finish)
  all_goals first
    | (intro m hm hms
       simp only [Array.size_push] at hm
       by_cases hlt : m < out.size
       · rw [push_get_lt hlt]; exact invariant_3 m hlt hms
       · have he : m = out.size := by omega
         rw [push_get_at he]
         have hmi : m = i := by omega
         subst hmi
         exact ⟨ensures_1_4, ensures_6, ensures_7, by rw [ensures_2_2, ensures_1], by rw [ensures_3_2, ensures_1_1], by rw [ensures_4_2]; exact mark_eq _ _ _ ensures_1_2 ensures_2 ensures_3 ensures_5, by rw [ensures_5_2]; exact tone_eq _ _ ensures_1_3 ensures_2_1 ensures_3_1 ensures_5_1⟩)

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
  velvet_vcgen [rowFrom] with (expose_names; try finish)

prove_correct rowAt by
  velvet_vcgen [rowAt] with (expose_names; try finish)

prove_correct ownersFrom by
  velvet_vcgen [ownersFrom] with (expose_names; try finish)

prove_correct ownersAt by
  velvet_vcgen [ownersAt] with (expose_names; try finish)

prove_correct blankAt by
  velvet_vcgen [blankAt] with (expose_names; try finish)

prove_correct cellAt by
  velvet_vcgen [cellAt] with (expose_names; try finish)

prove_correct ownerAt by
  velvet_vcgen [ownerAt] with (expose_names; try finish)

prove_correct rowOf by
  velvet_vcgen [rowOf] with (expose_names; try finish)
  all_goals (try simp only [natCast_def] at *)
  all_goals first
    | (intro _; exact ⟨rfl, rfl⟩)
    | (by_cases hf : hit = true
       · exact invariant_2 hf
       · obtain ⟨h1, h2⟩ := invariant_3 hf
         have hk : grid.size ≤ k := by simp [hf] at h_done_with; omega
         rw [← h2, rowFrom_eq _ _ _ k rfl, if_neg (by omega)]
         exact Array.eq_empty_of_size_eq_zero h1)
    | (intro _
       have hl : k < grid.size := by simp at h_loop; omega
       rw [rowAt_eq, if_pos ⟨by omega, by omega⟩]
       congr 1; omega)
    | (intro hh
       obtain ⟨h1, h2⟩ := invariant_3 hh
       refine ⟨h1, ?_⟩
       rw [← h2, rowFrom_eq _ _ _ (k + 1) rfl, rowFrom_eq _ _ _ k rfl]
       by_cases hc : (k : Int) ≤ y ∧ y < grid.size
       · rw [if_pos hc, if_pos (by omega)]
       · rw [if_neg hc, if_neg (by omega)])

prove_correct ownersOf by
  velvet_vcgen [ownersOf] with (expose_names; try finish)
  all_goals (try simp only [natCast_def] at *)
  all_goals first
    | (intro _; exact ⟨rfl, rfl⟩)
    | (by_cases hf : hit = true
       · exact invariant_2 hf
       · obtain ⟨h1, h2⟩ := invariant_3 hf
         have hk : grid.size ≤ k := by simp [hf] at h_done_with; omega
         rw [← h2, ownersFrom_eq _ _ _ k rfl, if_neg (by omega)]
         exact Array.eq_empty_of_size_eq_zero h1)
    | (intro _
       have hl : k < grid.size := by simp at h_loop; omega
       rw [ownersAt_eq, if_pos ⟨by omega, by omega⟩]
       congr 1; omega)
    | (intro hh
       obtain ⟨h1, h2⟩ := invariant_3 hh
       refine ⟨h1, ?_⟩
       rw [← h2, ownersFrom_eq _ _ _ (k + 1) rfl, ownersFrom_eq _ _ _ k rfl]
       by_cases hc : (k : Int) ≤ y ∧ y < grid.size
       · rw [if_pos hc, if_pos (by omega)]
       · rw [if_neg hc, if_neg (by omega)])

prove_correct isControl by
  velvet_vcgen [isControl] with (expose_names; try finish)

prove_correct plainCell by
  velvet_vcgen [plainCell] with (expose_names; try finish)
  all_goals first
    | exact plainCell_def ch

prove_correct paintCode by
  velvet_vcgen [paintCode] with (expose_names; try finish)
  all_goals first
    | exact paintCode_def command k

set_option maxHeartbeats 4000000 in
prove_correct putRow by
  velvet_vcgen [putRow] with (expose_names; try finish)
  all_goals (try dsimp only at *)
  all_goals first
    | omega
    | (rw [Int.toNat_lt_toNat (by omega)]; omega)
    | (have h2 : (m:Int) < a := h_loop
       have t1 : (a - ((m+1 : Nat) : Int)).toNat < (a - (m:Int)).toNat := by omega
       exact t1)
    | (intro j hj h1 h2 h3
       simp only [Array.size_push] at hj
       by_cases hlt : j < outCells.size
       · rw [push_get_lt hlt, push_get_lt (by omega), push_get_lt (by omega)]
         first | exact invariant_6 j hlt h1 h2 h3 | exact invariant_7 j hlt h1 h2 h3
       · have he : j = m := by omega
         subst he
         rw [push_get_at (by omega), push_get_at (by omega), push_get_at (by omega)]
         simp only [plainCell_def, paintCode_def] at *
         simp_all)
    | (intro j hj h1
       simp only [Array.size_push] at hj
       by_cases hlt : j < outCells.size
       · rw [push_get_lt hlt, push_get_lt (by omega), push_get_lt (by omega)]
         exact invariant_5 j hlt h1
       · have he : j = m := by omega
         subst he
         rw [push_get_at (by omega), push_get_at (by omega), push_get_at (by omega)]
         simp_all)
    | (intro j hj h1 h2 h3 h4 h5
       by_cases hlt : j < m
       · have := invariant_8 j hlt h1 h2 h3 h4 h5; simp_all
       · have he : j = m := by omega
         subst he
         simp only [plainCell_def, paintCode_def] at *
         simp_all)

prove_correct withRow by
  velvet_vcgen [withRow] with (expose_names; try finish)

prove_correct withOwners by
  velvet_vcgen [withOwners] with (expose_names; try finish)

prove_correct startsAt by
  velvet_vcgen [startsAt] with (expose_names; try finish)

prove_correct downAction by
  velvet_vcgen [downAction] with (expose_names; try finish)
  all_goals first
    | (unfold Pure.downAction; split_ifs <;> simp_all)

prove_correct downGlyph by
  velvet_vcgen [downGlyph] with (expose_names; try finish)
  all_goals first
    | (unfold Pure.downGlyph; split_ifs <;> simp)

set_option maxHeartbeats 4000000 in
prove_correct canvasDown by
  velvet_vcgen [canvasDown] with (expose_names; try finish)
  all_goals (try simp only [natCast_def] at *)
  all_goals first
    | (rw [Int.toNat_lt_toNat (by omega)]; omega)
    | (have hb : 0 ≤ below ∧ below < out.cells.size := by
         simp only [Bool.and_eq_true, decide_eq_true_eq] at if_cond_2; omega
       rw [ensures_1, ensures_1_1, rowAt_eq, rowAt_eq, if_pos ⟨hb.1, hb.2⟩, if_pos ⟨hb.1, by omega⟩]
       exact (invariant_4 below.toNat (by omega)).1)
    | (have hb : 0 ≤ below ∧ below < out.cells.size := by
         simp only [Bool.and_eq_true, decide_eq_true_eq] at if_cond_2; omega
       rw [ensures_1, ensures_1_2, rowAt_eq, ownersAt_eq, if_pos ⟨hb.1, hb.2⟩, if_pos ⟨hb.1, by omega⟩]
       exact (invariant_4 below.toNat (by omega)).2)
    | (intro i m hch
       have hb : 0 ≤ below ∧ below < out.cells.size ∧ 0 ≤ command.x := by
         simp only [Bool.and_eq_true, decide_eq_true_eq] at if_cond_2; omega
       have h7 : a_7.length = 1 := by rcases ensures_1_7 with h|h|h|h|h|h <;> subst h <;> rfl
       have hnz : ¬Pure.plainCell (JSString.slice a_7 0 1) = " " := by
         rcases ensures_1_7 with h|h|h|h|h|h <;> subst h <;> decide
       rw [cellAt_replace out.cells a_9 below a_8.cells ensures_1_9 ensures_2_2,
         cellAt_replace out.tones a_10 below a_8.tones ensures_1_10 ensures_2_3,
         ownerAt_replace out.owners a_11 below a_8.owners ensures_1_11 ensures_2_4] at hch
       rw [cellAt_replace out.cells a_9 below a_8.cells ensures_1_9 ensures_2_2,
         cellAt_replace out.tones a_10 below a_8.tones ensures_1_10 ensures_2_3]
       by_cases hrow : (i : Int) = below
       · have hsz1 : out.tones.size = out.cells.size := by omega
         have hsz2 : out.owners.size = out.cells.size := by omega
         rw [if_pos ⟨hrow, by omega, by omega⟩, if_pos ⟨hrow, by omega, by omega⟩,
           if_pos ⟨hrow, by omega, by omega⟩] at hch
         rw [if_pos ⟨hrow, by omega, by omega⟩, if_pos ⟨hrow, by omega, by omega⟩]
         -- row `below` of out is grid's row: a change there would sit above `below`
         have hsame : ∀ m' : Nat, Pure.cellAt out.cells i m' = Pure.cellAt grid.cells i m' ∧
             Pure.cellAt out.tones i m' = Pure.cellAt grid.tones i m' ∧
             Pure.ownerAt out.owners i m' = Pure.ownerAt grid.owners i m' := by
           intro m'
           by_contra hne
           rw [not_and_or, not_and_or] at hne
           have := (invariant_5 i m' hne).1
           omega
         obtain ⟨s1, s2, s3⟩ := hsame m
         have hra : a.size = a_1.size ∧ a.size = a_2.size := by
           rw [ensures_1, ensures_1_1, ensures_1_2, rowAt_eq, rowAt_eq, ownersAt_eq, if_pos ⟨hb.1, hb.2.1⟩,
             if_pos ⟨hb.1, by omega⟩, if_pos ⟨hb.1, by omega⟩]
           exact invariant_4 below.toNat (by omega)
         by_cases hm : (m : Int) = command.x
         · have hm' : m < a_8.cells.size := by omega
           have hk : (m : Int) - command.x = 0 := by omega
           obtain ⟨e1, e2, e3⟩ := ensures_6 m hm' (by omega) (by omega) (by rw [hk]; exact hnz)
           -- the owner this line draws over may be crossed
           have hown : Pure.ownerAt grid.owners i m = a_4 := by
             rw [← s3, ownerAt_row, hrow, ← ensures_1_2, hm, ← ensures_1_4]
           refine ⟨by omega, ?_, ?_, ?_⟩
           · rw [hown]
             by_contra hn
             exact if_cond_1 (ensures_1_6 (by rw [ensures_1_5]; simpa using hn))
           · rw [blankAt_in _ _ (by omega), e2, hk]
             simp [paintCode_def]
             decide
           · rw [blankAt_in _ _ (by omega), e1]
             split_ifs
             · decide
             · simp [plainCell_ok]
         · have k1 := blank_keep a a_8.cells m (by omega) (fun h => (ensures_5 m h (by omega)).1)
           have k2 := blank_keep a_1 a_8.tones m (by omega) (fun h => (ensures_5 m (by omega) (by omega)).2.1)
           have k3 := number_keep a_2 a_8.owners m (by omega) (fun h => (ensures_5 m (by omega) (by omega)).2.2)
           rw [k1, k2, k3, ensures_1, ensures_1_1, ensures_1_2, ← cellAt_row, ← cellAt_row, ← ownerAt_row, ← hrow] at hch
           have := (invariant_5 i m hch).1
           omega
       · rw [if_neg (fun h => hrow h.1), if_neg (fun h => hrow h.1), if_neg (fun h => hrow h.1)] at hch
         rw [if_neg (fun h => hrow h.1), if_neg (fun h => hrow h.1)]
         obtain ⟨h1, h2, h3, h4⟩ := invariant_5 i m hch
         exact ⟨by omega, h2, h3, h4⟩)

prove_correct drawnLength by
  velvet_vcgen [drawnLength] with (expose_names; try finish)

prove_correct shownCells by
  velvet_vcgen [shownCells] with (expose_names; try finish)
  all_goals (try simp only [natCast_def] at *)
  all_goals first
    | (have h := h_done_with; simp only [Bool.and_eq_true, decide_eq_true_eq, not_and, not_lt] at h; split_ifs <;> omega)
    | (intro j hj
       simp only [Array.size_push] at hj
       by_cases hlt : j < out.size
       · rw [push_get_lt hlt]; exact invariant_4 j hlt
       · have he : j = m := by omega
         have hm : m < row.size := by simp at h_loop; omega
         rw [push_get_at (by omega), he, blankAt_in _ _ hm])

prove_correct ownersPrefix by
  velvet_vcgen [ownersPrefix] with (expose_names; try finish)
  all_goals (try simp only [natCast_def] at *)
  all_goals first
    | (have h := h_done_with; simp only [Bool.and_eq_true, decide_eq_true_eq, not_and, not_lt] at h; split_ifs <;> omega)

prove_correct crossableOf by
  velvet_vcgen [crossableOf] with (expose_names; try finish)

set_option maxHeartbeats 4000000 in
prove_correct metroCompose by
  velvet_vcgen [metroCompose] with (expose_names; try finish)
  all_goals (try simp only [natCast_def] at *)
  all_goals first
    | (have hy : 0 ≤ commands[c]!.y ∧ commands[c]!.y < grid.cells.size := by
         simp only [Bool.and_eq_true, decide_eq_true_eq] at if_cond_1; omega
       rw [ensures_1_1, ensures_1_2, rowAt_eq, rowAt_eq, if_pos hy, if_pos ⟨hy.1, by omega⟩]
       exact (invariant_10 _ (by omega)).1)
    | (have hy : 0 ≤ commands[c]!.y ∧ commands[c]!.y < grid.cells.size := by
         simp only [Bool.and_eq_true, decide_eq_true_eq] at if_cond_1; omega
       rw [ensures_1_1, ensures_1_3, rowAt_eq, ownersAt_eq, if_pos hy, if_pos ⟨hy.1, by omega⟩]
       exact (invariant_10 _ (by omega)).2)
    | (intro i hi
       rw [ensures_2_2 i hi (by omega), ensures_2_3 i (by omega) (by omega), ensures_2_4 i (by omega) (by omega)]
       split_ifs
       · exact ⟨ensures_1_4, ensures_2_1⟩
       · exact invariant_10 i (by omega))
    | (omega)
    | (intro i m
       rw [cellAt_eq]
       split_ifs with h
       · have h0 := invariant_4 i (by omega)
         rw [blankAt_eq, if_neg (by simp only [Int.toNat_natCast]; omega)]
         decide
       · decide)
    | (intro hov d hd hdc hk ht hy0 hy1 hx k hkl hpc
       have hdlt : d < c := by
         rcases Nat.lt_succ_iff_lt_or_eq.mp hd with h | h
         · exact h
         · subst h; exact absurd hk if_cond
       obtain ⟨e1, e2, e3⟩ := invariant_11 (fun h => hov (ensures_6 h)) d hdlt hdc hk ht hy0 hy1 hx k hkl hpc
       have hY : ((commands[d]!.y.toNat : Nat) : Int) = commands[d]!.y := by omega
       have hX : (((commands[d]!.x + (k : Int)).toNat : Nat) : Int) = commands[d]!.x + (k : Int) := by omega
       have h5 := ensures_5 commands[d]!.y.toNat (commands[d]!.x + (k : Int)).toNat
       rw [hY, hX] at h5
       by_cases hsame : Pure.cellAt a_1.cells commands[d]!.y (commands[d]!.x + ↑k) = Pure.cellAt grid.cells commands[d]!.y (commands[d]!.x + ↑k) ∧
           Pure.cellAt a_1.tones commands[d]!.y (commands[d]!.x + ↑k) = Pure.cellAt grid.tones commands[d]!.y (commands[d]!.x + ↑k) ∧
           Pure.ownerAt a_1.owners commands[d]!.y (commands[d]!.x + ↑k) = Pure.ownerAt grid.owners commands[d]!.y (commands[d]!.x + ↑k)
       · rw [hsame.1, hsame.2.1, hsame.2.2]; exact ⟨e1, e2, e3⟩
       · rw [not_and_or, not_and_or] at hsame
         have h := (h5 hsame).1
         rw [e3] at h
         rcases h with h | h
         · exact absurd h (Int.not_lt.mpr (Int.natCast_nonneg d))
         · rw [flagAt_eq, if_pos ⟨by omega, by omega⟩] at h
           have h2 := ensures_2 d (by omega) hdc
           simp only [Int.toNat_natCast] at h
           rw [h] at h2
           have : commands[d]!.kind = "down" ∨ commands[d]!.track = true := by rw [← h2]
           rcases this with h3 | h3
           · rw [hk] at h3; exact absurd h3 (by decide)
           · exact absurd h3 ht)
    | (intro i m hs
       by_cases hsame : Pure.cellAt a_1.tones ↑i ↑m = Pure.cellAt grid.tones ↑i ↑m
       · rw [hsame] at hs; exact invariant_12 i m hs
       · exact absurd hs (ensures_5 i m (Or.inr (Or.inl hsame))).2.1)
    | (have hb : 0 ≤ commands[c]!.y ∧ commands[c]!.y < height ∧ 0 ≤ commands[c]!.x := by
         simp only [Bool.and_eq_true, decide_eq_true_eq] at if_cond_1; omega
       have key : ∀ m < a_1.size, ¬a_1[m]! = "" → ¬Pure.isControl a_1[m]! = true := by
         intro m hm hne
         have h := invariant_13 commands[c]!.y.toNat m
         rw [show ((commands[c]!.y.toNat : Nat) : Int) = commands[c]!.y by omega, cellAt_row, ← ensures_1_1,
           blankAt_in _ _ hm, if_neg hne] at h
         exact h
       intro i m
       rw [cellAt_replace grid.cells a_5 commands[c]!.y a_4.cells ensures_1_5 ensures_2_2]
       split_ifs with hi
       · rw [blankAt_eq]
         split_ifs with hm h0
         · decide
         · simp only [Int.toNat_natCast] at h0 ⊢
           have hm' : m < a_4.cells.size := by omega
           by_cases hin : commands[c]!.x ≤ (m : Int) ∧ (m : Int) < commands[c]!.x + commands[c]!.text.length
           · by_cases hpc : Pure.plainCell (JSString.slice commands[c]!.text (↑m - commands[c]!.x) (↑m - commands[c]!.x + 1)) = " "
             · have h7 := ensures_7 m hm' hin.1 hin.2 hpc
               split_ifs at h7 with ho
               · rw [h7.1]; rw [h7.1] at h0; exact key m ho.1 h0
               all_goals (rw [h7.1]; decide)
             · rw [(ensures_6 m hm' hin.1 hin.2 hpc).1, plainCell_ok]; decide
           · have h5 := (ensures_5 m hm' (by omega)).1
             split_ifs at h5 with ho
             · rw [h5]; rw [h5] at h0; exact key m ho h0
             · rw [h5]; decide
         · decide
       · exact invariant_13 i m)
    | (have hb : 0 ≤ commands[c]!.y ∧ commands[c]!.y < height ∧ 0 ≤ commands[c]!.x := by
         simp only [Bool.and_eq_true, decide_eq_true_eq] at if_cond_1; omega
       intro i m hs
       rw [cellAt_replace grid.tones a_6 commands[c]!.y a_4.tones ensures_1_6 ensures_2_3] at hs
       split_ifs at hs with hi
       · have toS : ∀ n : Nat, n < a_2.size → a_2[n]! = "S" → Pure.cellAt grid.tones ↑i ↑m = "S" → Pure.cellAt grid.tones ↑i ↑m = "S" := fun _ _ _ h => h
         have fromA2 : m < a_2.size → a_2[m]! = "S" → Pure.cellAt grid.tones ↑i ↑m = "S" := by
           intro hm h
           rw [cellAt_row, hi.1, ← ensures_1_2, blankAt_in _ _ hm, h]; rfl
         have selOf : ∀ k : Int, Pure.paintCode commands[c]! k = "S" → commands[c]!.x ≤ ↑m → ↑m < commands[c]!.x + ↑commands[c]!.text.length →
             0 ≤ selected ∧ selected < ↑commands.size ∧ commands[selected.toNat]!.y = ↑i ∧
               commands[selected.toNat]!.x ≤ ↑m ∧ ↑m < commands[selected.toNat]!.x + ↑commands[selected.toNat]!.text.length := by
           intro k hk h1 h2
           have hsel := require_2 c h_loop (paintCode_S _ _ hk)
           rw [← hsel, Int.toNat_natCast]
           exact ⟨by omega, by omega, hi.1.symm, h1, h2⟩
         rw [blankAt_eq] at hs
         split_ifs at hs with hm h0
         · exact absurd hs (by decide)
         · simp only [Int.toNat_natCast] at hs hm
           have hm' : m < a_4.cells.size := by omega
           by_cases hin : commands[c]!.x ≤ (m : Int) ∧ (m : Int) < commands[c]!.x + commands[c]!.text.length
           · by_cases hpc : Pure.plainCell (JSString.slice commands[c]!.text (↑m - commands[c]!.x) (↑m - commands[c]!.x + 1)) = " "
             · have h7 := ensures_7 m hm' hin.1 hin.2 hpc
               split_ifs at h7 with ho
               · rw [h7.2.1] at hs
                 have hm2 : m < a_2.size := by
                   have := (invariant_10 commands[c]!.y.toNat (by omega)).1
                   rw [ensures_1_1, rowAt_eq, if_pos ⟨hb.1, by omega⟩] at ho
                   rw [ensures_1_2, rowAt_eq, if_pos ⟨hb.1, by omega⟩]
                   omega
                 exact invariant_12 i m (fromA2 hm2 hs)
               all_goals (rw [h7.2.1] at hs; exact selOf _ hs hin.1 hin.2)
             · rw [(ensures_6 m hm' hin.1 hin.2 hpc).2.1] at hs
               exact selOf _ hs hin.1 hin.2
           · have h5 := (ensures_5 m hm' (by omega)).2.1
             split_ifs at h5 with ho
             · rw [h5] at hs; exact invariant_12 i m (fromA2 ho hs)
             · rw [h5] at hs; exact absurd hs (by decide)
         · exact absurd hs (by decide)
       · exact invariant_12 i m hs)
    | (have hb : 0 ≤ commands[c]!.y ∧ commands[c]!.y < height ∧ 0 ≤ commands[c]!.x := by
         simp only [Bool.and_eq_true, decide_eq_true_eq] at if_cond_1; omega
       have hrow1 : a_1 = grid.cells[commands[c]!.y.toNat]! := by rw [ensures_1_1, rowAt_eq, if_pos ⟨hb.1, by omega⟩]
       have hrow2 : a_2 = grid.tones[commands[c]!.y.toNat]! := by rw [ensures_1_2, rowAt_eq, if_pos ⟨hb.1, by omega⟩]
       have hrow3 : a_3 = grid.owners[commands[c]!.y.toNat]! := by rw [ensures_1_3, ownersAt_eq, if_pos ⟨hb.1, by omega⟩]
       have hsz := invariant_10 commands[c]!.y.toNat (by omega)
       rw [← hrow1, ← hrow2, ← hrow3] at hsz
       intro hov d hd hdc hk ht hy0 hy1 hx k hkl hpc
       have hno : ¬grid.overlap = true ∧ ¬a_4.clash = true := by
         constructor <;> intro h <;> apply hov <;> simp [h]
       obtain ⟨Xn, hX⟩ : ∃ n : Nat, (n : Int) = commands[d]!.x + ↑k := ⟨_, Int.toNat_of_nonneg (by omega)⟩
       rw [cellAt_replace grid.cells a_5 commands[c]!.y a_4.cells ensures_1_5 ensures_2_2,
         cellAt_replace grid.tones a_6 commands[c]!.y a_4.tones ensures_1_6 ensures_2_3,
         ownerAt_replace grid.owners a_7 commands[c]!.y a_4.owners ensures_1_7 ensures_2_4, ← hX]
       rcases Nat.lt_succ_iff_lt_or_eq.mp hd with hlt | heq
       · obtain ⟨e1, e2, e3⟩ := invariant_11 hno.1 d hlt hdc hk ht hy0 hy1 hx k hkl hpc
         rw [← hX] at e1 e2 e3
         by_cases hrow : commands[d]!.y = commands[c]!.y
         · rw [if_pos ⟨hrow, hy0, by omega⟩, if_pos ⟨hrow, hy0, by omega⟩, if_pos ⟨hrow, hy0, by omega⟩]
           rw [cellAt_row, hrow, ← ensures_1_1] at e1
           rw [cellAt_row, hrow, ← ensures_1_2] at e2
           rw [ownerAt_row, hrow, ← ensures_1_3] at e3
           have hpc' : Pure.blankAt a_1 ↑Xn ≠ " " := by rw [e1]; exact hpc
           obtain ⟨hx1, hb1⟩ := blankAt_hit a_1 Xn hpc'
           obtain ⟨hx3, hb3⟩ := numberAt_hit a_3 Xn d (by omega) e3
           have hx4 : Xn < a_4.cells.size := by omega
           have keep : a_4.cells[Xn]! = a_1[Xn]! ∧ a_4.tones[Xn]! = a_2[Xn]! ∧ a_4.owners[Xn]! = a_3[Xn]! := by
             by_cases hin : commands[c]!.x ≤ (Xn : Int) ∧ (Xn : Int) < commands[c]!.x + commands[c]!.text.length
             · by_cases hcp : Pure.plainCell (JSString.slice commands[c]!.text (↑Xn - commands[c]!.x) (↑Xn - commands[c]!.x + 1)) = " "
               · have h7 := ensures_7 Xn hx4 hin.1 hin.2 hcp
                 have hne : ¬a_1[Xn]! = " " := by rw [← hb1, e1]; exact hpc
                 rw [if_pos ⟨hx1, hne⟩] at h7
                 exact h7
               · exact absurd (ensures_8 Xn hx3 hin.1 hin.2 hcp (by rw [hb3]; omega)) hno.2
             · have h5 := ensures_5 Xn hx4 (by omega)
               rw [if_pos hx1, if_pos (by omega), if_pos hx3] at h5
               exact h5
           have hne1 : a_1[Xn]! ≠ "" := by
             rw [← hb1, e1]; exact plainCell_ne _ (slice_one_ne _ _ (by omega))
           refine ⟨?_, ?_, ?_⟩
           · rw [blankAt_of _ _ hx4 (by rw [keep.1]; exact hne1), keep.1, ← hb1, e1]
           · have hx2 : Xn < a_2.size := by omega
             have ht2 : Pure.blankAt a_4.tones ↑Xn = Pure.blankAt a_2 ↑Xn := by
               rw [blankAt_in _ _ (by omega), blankAt_in _ _ hx2, keep.2.1]
             rw [ht2, e2]
           · rw [numberAt_in _ _ _ (by omega), keep.2.2, hb3]
         · rw [if_neg (fun h => hrow h.1), if_neg (fun h => hrow h.1), if_neg (fun h => hrow h.1)]
           exact ⟨e1, e2, e3⟩
       · subst heq
         have hXk : (Xn : Int) - commands[d]!.x = ↑k := by omega
         have hx4 : Xn < a_4.cells.size := by omega
         have hpc2 : ¬Pure.plainCell (JSString.slice commands[d]!.text (↑Xn - commands[d]!.x) (↑Xn - commands[d]!.x + 1)) = " " := by
           rw [hXk]; exact hpc
         obtain ⟨g1, g2, g3⟩ := ensures_6 Xn hx4 (by omega) (by omega) hpc2
         rw [hXk] at g1 g2
         rw [if_pos ⟨rfl, hy0, by omega⟩, if_pos ⟨rfl, hy0, by omega⟩, if_pos ⟨rfl, hy0, by omega⟩]
         refine ⟨?_, ?_, ?_⟩
         · rw [blankAt_of _ _ hx4 (by rw [g1]; exact plainCell_ne _ (slice_one_ne _ _ (by omega))), g1]
         · rw [blankAt_of _ _ (by omega) (by rw [g2]; exact paintCode_ne _ _), g2]
         · rw [numberAt_in _ _ _ (by omega), g3])
    | (intro i m hs
       exfalso
       rw [cellAt_eq] at hs
       split_ifs at hs with h
       · have h0 := invariant_4 i (by omega)
         rw [blankAt_eq, if_neg (by simp only [Int.toNat_natCast]; omega)] at hs
         exact absurd hs (by decide)
       · exact absurd hs (by decide))
    | (intro hov c' hc hk ht hy0 hy1 hx k hkl hpc hw
       obtain ⟨e1, e2, e3⟩ := invariant_11 hov c' (by omega) hc hk ht hy0 hy1 hx k hkl hpc
       obtain ⟨Yn, hY⟩ : ∃ n : Nat, (n : Int) = commands[c']!.y := ⟨_, Int.toNat_of_nonneg hy0⟩
       obtain ⟨Xn, hX⟩ : ∃ n : Nat, (n : Int) = commands[c']!.x + ↑k := ⟨_, Int.toNat_of_nonneg (by omega)⟩
       rw [← hY, ← hX] at e1 e2 e3 ⊢
       have hYc : Yn < cells.size := by omega
       have hne : ¬Pure.cellAt grid.cells ↑Yn ↑Xn = " " := by rw [e1]; exact hpc
       have hlen := invariant_20 Yn Xn hYc (by omega) hne
       obtain ⟨f1, f2, f3⟩ := invariant_19 Yn Xn hYc hlen
       obtain ⟨_, g2, g3⟩ := invariant_18 Yn hYc
       have hp : Pure.plainCell (JSString.slice commands[c']!.text ↑k (↑k + 1)) ≠ "" := plainCell_ne _ (slice_one_ne _ _ (by omega))
       refine ⟨?_, ?_, ?_⟩
       · rw [cellAt_eq, if_pos ⟨by omega, by omega⟩, Int.toNat_natCast, blankAt_of _ _ hlen (by rw [f1, e1]; exact hp), f1, e1]
       · rw [cellAt_eq, if_pos ⟨by omega, by omega⟩, Int.toNat_natCast, blankAt_of _ _ (by omega) (by rw [f2, e2]; exact paintCode_ne _ _), f2, e2]
       · rw [ownerAt_eq, if_pos ⟨by omega, by omega, by omega, by simp only [Int.toNat_natCast]; omega⟩]
         simp only [Int.toNat_natCast]
         rw [f3, e3])
    | (intro yy xx hy hx hs
       have hc : xx < cells[yy]!.size := by have := (invariant_18 yy (by omega)).2.1; omega
       obtain ⟨_, f2, _⟩ := invariant_19 yy xx (by omega) hc
       rw [f2] at hs
       exact invariant_12 yy xx hs)
    | (have hr1 : a_1 = grid.cells[y]! := by rw [ensures_1_1, rowAt_eq, if_pos ⟨by omega, by omega⟩, Int.toNat_natCast]
       have hr2 : a_2 = grid.tones[y]! := by rw [ensures_1_2, rowAt_eq, if_pos ⟨by omega, by omega⟩, Int.toNat_natCast]
       have hr7 : a_7 = grid.owners[y]! := by rw [ensures_1_7, ownersAt_eq, if_pos ⟨by omega, by omega⟩, Int.toNat_natCast]
       have hs := invariant_10 y h_loop
       rw [← hr1, ← hr2, ← hr7] at hs
       have h5 : a_5.size = a_6.size ∧ a_5.size = a_8.size ∧ (a_5.size : Int) ≤ a_4 ∧ a_5.size ≤ a_1.size ∧ (a_4 < a_1.size → (a_5.size : Int) = a_4) := by
         split_ifs at ensures_1_5 ensures_1_6 ensures_1_8 <;> omega
       have hsw := shownWidth_spec a_3 width
       intro j hj
       simp only [Array.size_push] at hj
       by_cases hlt : j < cells.size
       · rw [push_get_lt hlt, push_get_lt (by omega), push_get_lt (by omega)]; exact invariant_18 j hlt
       · rw [push_get_at (by omega), push_get_at (by omega), push_get_at (by omega)]
         have hw : a_4 ≤ (if 0 < width then width else 0) := by
           by_cases ha : a_3 ≤ width
           · rw [hsw.1 ha] at ensures_3_1
             have := ensures_3_1 ensures_1_3
             split_ifs <;> omega
           · rw [hsw.2 (by omega)] at ensures_3_1
             split_ifs at ensures_3_1 with hw0 <;> split_ifs <;> omega
         exact ⟨by omega, h5.1.symm, h5.2.1.symm⟩)
    | (have hr1 : a_1 = grid.cells[y]! := by rw [ensures_1_1, rowAt_eq, if_pos ⟨by omega, by omega⟩, Int.toNat_natCast]
       have hr2 : a_2 = grid.tones[y]! := by rw [ensures_1_2, rowAt_eq, if_pos ⟨by omega, by omega⟩, Int.toNat_natCast]
       have hr7 : a_7 = grid.owners[y]! := by rw [ensures_1_7, ownersAt_eq, if_pos ⟨by omega, by omega⟩, Int.toNat_natCast]
       have hs := invariant_10 y h_loop
       rw [← hr1, ← hr2, ← hr7] at hs
       have h5 : a_5.size = a_6.size ∧ a_5.size = a_8.size ∧ (a_5.size : Int) ≤ a_4 ∧ a_5.size ≤ a_1.size ∧ (a_4 < a_1.size → (a_5.size : Int) = a_4) := by
         split_ifs at ensures_1_5 ensures_1_6 ensures_1_8 <;> omega
       have hsw := shownWidth_spec a_3 width
       intro j m hj hm
       simp only [Array.size_push] at hj
       by_cases hlt : j < cells.size
       · rw [push_get_lt hlt] at hm ⊢
         rw [push_get_lt (by omega), push_get_lt (by omega)]
         exact invariant_19 j m hlt hm
       · have he : j = y := by omega
         subst he
         rw [push_get_at (by omega)] at hm ⊢
         rw [push_get_at (by omega), push_get_at (by omega)]
         refine ⟨?_, ?_, ?_⟩
         · rw [ensures_2_3 m hm, cellAt_row, ← ensures_1_1]
         · rw [ensures_2_4 m (by omega), cellAt_row, ← ensures_1_2]
         · rw [ensures_2_5 m (by omega) (by omega), ownerAt_row, ← ensures_1_7, numberAt_in _ _ _ (by omega)])
    | (have hr1 : a_1 = grid.cells[y]! := by rw [ensures_1_1, rowAt_eq, if_pos ⟨by omega, by omega⟩, Int.toNat_natCast]
       have hr2 : a_2 = grid.tones[y]! := by rw [ensures_1_2, rowAt_eq, if_pos ⟨by omega, by omega⟩, Int.toNat_natCast]
       have hr7 : a_7 = grid.owners[y]! := by rw [ensures_1_7, ownersAt_eq, if_pos ⟨by omega, by omega⟩, Int.toNat_natCast]
       have hs := invariant_10 y h_loop
       rw [← hr1, ← hr2, ← hr7] at hs
       have h5 : a_5.size = a_6.size ∧ a_5.size = a_8.size ∧ (a_5.size : Int) ≤ a_4 ∧ a_5.size ≤ a_1.size ∧ (a_4 < a_1.size → (a_5.size : Int) = a_4) := by
         split_ifs at ensures_1_5 ensures_1_6 ensures_1_8 <;> omega
       have hsw := shownWidth_spec a_3 width
       intro j m hj hw' hne
       simp only [Array.size_push] at hj
       by_cases hlt : j < cells.size
       · rw [push_get_lt hlt]; exact invariant_20 j m hlt hw' hne
       · have he : j = y := by omega
         subst he
         rw [push_get_at (by omega)]
         rw [cellAt_row, ← ensures_1_1] at hne
         obtain ⟨hm1, _⟩ := blankAt_hit a_1 m hne
         have hne' : ¬a_1[m]! = " " := by
           intro h; apply hne; rw [blankAt_in _ _ hm1, h]; rfl
         have h1 := ensures_4 m (by omega) hm1 (by omega) (fun h => hne' h.1)
         have hsm : (m : Int) < shownWidth a_3 width := by
           by_cases ha : a_3 ≤ width
           · rw [hsw.1 ha]; exact h1
           · rw [hsw.2 (by omega)]; split_ifs <;> omega
         have h2 := ensures_4_1 m hsm hm1 (by omega) (fun h => hne' h.1)
         by_cases h4 : a_4 < a_1.size
         · have := h5.2.2.2.2 h4; omega
         · have : a_5.size = a_1.size := by split_ifs at ensures_1_5 <;> omega
           omega)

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
  velvet_vcgen [spotFourthStationWraps] with (expose_names; try finish)
  all_goals (trace_state; sorry)

prove_correct spotFifthStationSlot by
  velvet_vcgen [spotFifthStationSlot] with (expose_names; try finish)
  all_goals (trace_state; sorry)

prove_correct spotLeftwardRowStartsRight by
  velvet_vcgen [spotLeftwardRowStartsRight] with (expose_names; try finish)
  all_goals (trace_state; sorry)

prove_correct spotNarrowColumn by
  velvet_vcgen [spotNarrowColumn] with (expose_names; try finish)
  all_goals (trace_state; sorry)

prove_correct spotSecondMarkColumn by
  velvet_vcgen [spotSecondMarkColumn] with (expose_names; try finish)
  all_goals first
    | (have hs : a.size = 2 := by rw [ensures_1]; rfl
       have h := ensures_2 1 (by omega) (by simp)
       simp only [show 1 < a.size by omega, ↓reduceIte, h.2.2.2.1]
       simp [Pure.numberAt, Pure.numberFrom])
    | (trace_state; sorry)

prove_correct spotSecondMark by
  velvet_vcgen [spotSecondMark] with (expose_names; try finish)
  all_goals first
    | (have hs : a.size = 2 := by rw [ensures_1]; rfl
       have h := ensures_2 1 (by omega) (by simp)
       simp only [show 1 < a.size by omega, ↓reduceIte, h.2.2.2.2.2.1]
       simp [Pure.stationMark])
    | (trace_state; sorry)

prove_correct spotSecondMarkAscii by
  velvet_vcgen [spotSecondMarkAscii] with (expose_names; try finish)
  all_goals first
    | (have hs : a.size = 2 := by rw [ensures_1]; rfl
       have h := ensures_2 1 (by omega) (by simp)
       simp only [show 1 < a.size by omega, ↓reduceIte, h.2.2.2.2.2.1]
       simp [Pure.stationMark])
    | (trace_state; sorry)

prove_correct spotSelectedLabel by
  velvet_vcgen [spotSelectedLabel] with (expose_names; try finish)
  all_goals (trace_state; sorry)

prove_correct spotPlainLabel by
  velvet_vcgen [spotPlainLabel] with (expose_names; try finish)
  all_goals first
    | (have hs : a.size = 2 := by rw [ensures_1]; rfl
       have h := ensures_2 0 (by omega) (by simp)
       simp only [show 0 < a.size by omega, ↓reduceIte, h.2.2.2.2.2.2]
       simp [Pure.labelTone, Pure.textAt, Pure.textFrom, repeated_nat]
       try rfl)
    | (trace_state; sorry)

prove_correct spotRowCut by
  velvet_vcgen [spotRowCut] with (expose_names; try finish)
  all_goals (trace_state; sorry)

prove_correct spotHeight by
  velvet_vcgen [spotHeight] with (expose_names; try finish)
  all_goals (trace_state; sorry)

prove_correct spotMarksUnicode by
  velvet_vcgen [spotMarksUnicode] with (expose_names; try finish)
  all_goals first
    | (have hs : a.size = 4 := by rw [ensures_1]; rfl
       have h0 := ensures_2 0 (by omega) (by simp)
       have h1 := ensures_2 1 (by omega) (by simp)
       have h2 := ensures_2 2 (by omega) (by simp)
       have h3 := ensures_2 3 (by omega) (by simp)
       simp only [hs, ↓reduceIte, h0.2.2.2.2.2.1, h1.2.2.2.2.2.1, h2.2.2.2.2.2.1, h3.2.2.2.2.2.1]
       simp [Pure.stationMark]
       try rfl)
    | (trace_state; sorry)

prove_correct spotMarksAscii by
  velvet_vcgen [spotMarksAscii] with (expose_names; try finish)
  all_goals first
    | (have hs : a.size = 4 := by rw [ensures_1]; rfl
       have h0 := ensures_2 0 (by omega) (by simp)
       have h1 := ensures_2 1 (by omega) (by simp)
       have h2 := ensures_2 2 (by omega) (by simp)
       have h3 := ensures_2 3 (by omega) (by simp)
       simp only [hs, ↓reduceIte, h0.2.2.2.2.2.1, h1.2.2.2.2.2.1, h2.2.2.2.2.2.1, h3.2.2.2.2.2.1]
       simp [Pure.stationMark]
       try rfl)
    | (trace_state; sorry)

prove_correct spotMarkTones by
  velvet_vcgen [spotMarkTones] with (expose_names; try finish)
  all_goals first
    | (have hs : a.size = 4 := by rw [ensures_1]; rfl
       have h0 := ensures_2 0 (by omega) (by simp)
       have h1 := ensures_2 1 (by omega) (by simp)
       have h2 := ensures_2 2 (by omega) (by simp)
       have h3 := ensures_2 3 (by omega) (by simp)
       simp only [hs, ↓reduceIte, h0.2.2.2.2.2.2, h1.2.2.2.2.2.2, h2.2.2.2.2.2.2, h3.2.2.2.2.2.2]
       simp [Pure.statusTone]
       try rfl)
    | (trace_state; sorry)

prove_correct spotLabelTones by
  velvet_vcgen [spotLabelTones] with (expose_names; try finish)
  all_goals first
    | (have hs : a.size = 4 := by rw [ensures_1]; rfl
       have h0 := ensures_2 0 (by omega) (by simp)
       have h1 := ensures_2 1 (by omega) (by simp)
       have h2 := ensures_2 2 (by omega) (by simp)
       have h3 := ensures_2 3 (by omega) (by simp)
       simp only [hs, ↓reduceIte, h0.2.2.2.2.2.2, h1.2.2.2.2.2.2, h2.2.2.2.2.2.2, h3.2.2.2.2.2.2]
       simp [Pure.labelTone, Pure.textAt, Pure.textFrom, repeated_nat]
       try rfl)
    | (trace_state; sorry)

prove_correct spotEmptyMap by
  velvet_vcgen [spotEmptyMap] with (expose_names; try finish)
  all_goals (trace_state; sorry)

prove_correct spotLoneStationLayout by
  velvet_vcgen [spotLoneStationLayout] with (expose_names; try finish)
  all_goals (trace_state; sorry)

prove_correct spotEmptyLayout by
  velvet_vcgen [spotEmptyLayout] with (expose_names; try finish)
  all_goals (trace_state; sorry)

prove_correct spotStoppedReached by
  velvet_vcgen [spotStoppedReached] with (expose_names; try finish)
  all_goals (trace_state; sorry)

prove_correct spotMayStop by
  velvet_vcgen [spotMayStop] with (expose_names; try finish)
  all_goals
    have hm : Pure.mayStop { milestone := 6, status := "now", selected := false, tries := "", cap := 0, redone := 0, repairs := 0 } = true := by
      simp [Pure.mayStop]
    obtain ⟨h0, h1⟩ := ensures_4 hm
    rw [if_pos h0]; exact h1
  all_goals (trace_state; sorry)

prove_correct spotStoppedHasNoNotes by
  velvet_vcgen [spotStoppedHasNoNotes] with (expose_names; try finish)
  all_goals
    rw [ensures_1]
    simp [Pure.notesUnder, Pure.mayStop, Pure.hasLoopNote]
  all_goals (trace_state; sorry)

prove_correct spotFinishedTriesTone by
  velvet_vcgen [spotFinishedTriesTone] with (expose_names; try finish)
  all_goals (trace_state; sorry)

prove_correct spotNarrowOneARow by
  velvet_vcgen [spotNarrowOneARow] with (expose_names; try finish)
  all_goals (trace_state; sorry)

prove_correct spotOwnedCell by
  velvet_vcgen [spotOwnedCell] with (expose_names; try finish)
  all_goals
    try simp only [natCast_def] at *
    have hc1 : a.cells.size = 1 := by omega
    by_cases hov : a.overlap = true
    · simp [hov]
    · have h := (ensures_5 hov 0 (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) 1 (by decide) (by decide) (by simp)).1
      simp only [List.getElem!_toArray, List.getElem!_cons_zero] at h
      have hb : Pure.plainCell (JSString.slice "ab" ((1 : Nat) : Int) (((1 : Nat) : Int) + 1)) = "b" := by decide
      rw [hb, cellAt_eq, if_pos (by omega)] at h
      have h2 : Pure.blankAt a.cells[0]! ((2 : Nat) : Int) = "b" := by simpa using h
      obtain ⟨hl, hv⟩ := blankAt_hit a.cells[0]! 2 (by rw [h2]; decide)
      rw [h2] at hv
      have hv' : a.cells[0]![2]! = "b" := hv.symm
      have hc : 0 < a.cells.size := by omega
      rw [if_pos]
      simp only [Bool.or_eq_true, if_pos hc, Bool.and_eq_true, decide_eq_true_eq]
      exact Or.inr ⟨hl, hv'⟩
  all_goals (trace_state; sorry)

prove_correct spotSameCellOverlaps by
  velvet_vcgen [spotSameCellOverlaps] with (expose_names; try finish)
  all_goals
    by_cases hov : a.overlap = true
    · simp [hov]
    · exfalso
      have h0 := (ensures_5 hov 0 (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) 0 (by decide) (by decide) (by simp)).2.2
      have h1 := (ensures_5 hov 1 (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) 0 (by decide) (by decide) (by simp)).2.2
      simp at h0 h1
      rw [h0] at h1
      exact absurd h1 (by decide)
  all_goals (trace_state; sorry)

prove_correct spotSelectedToneOnlyThere by
  velvet_vcgen [spotSelectedToneOnlyThere] with (expose_names; try finish)
  all_goals
    try simp only [natCast_def] at *
    rw [if_neg]
    intro h
    have hc : 0 < a.tones.size := by omega
    simp only [if_pos hc, Bool.and_eq_true, decide_eq_true_eq] at h
    exact absurd (ensures_6 0 2 hc h.1 h.2) (by decide)
  all_goals (trace_state; sorry)

prove_correct spotNoControlCell by
  velvet_vcgen [spotNoControlCell] with (expose_names; try finish)
  all_goals
    try simp only [natCast_def] at *
    first
    | rfl
    | (split_ifs with h
       · exfalso
         simp only [decide_eq_true_eq] at if_cond h
         have hc : 0 < a.cells.size := by omega
         rw [if_pos hc] at if_cond h ensures_1_1
         rw [ensures_1_1, plainCell_def, if_neg (ensures_7 0 0 hc if_cond)] at h
         exact h rfl
       · rfl)
  all_goals (trace_state; sorry)

set_option maxHeartbeats 4000000 in
prove_correct spotMapMark by
  velvet_vcgen [spotMapMark] with (expose_names; try finish)
  all_goals
    try simp only [natCast_def] at *
    have key : ¬a.overlap = true → 0 ≤ a_1 → a_1 < a.cells.size → 0 ≤ a_2 → a_2 < 40 → Pure.textAt a_3 a_2 = "●" := by
      intro hov h1 h2 h3 h4
      rw [ensures_1_1] at h1 h2
      rw [ensures_1_2] at h3 h4
      have h := (ensures_5 hov 1 (by decide) (by simpa using h1) (by simpa using h2) (by simpa using h3) (by simpa using h4)).1
      simp only [Nat.cast_one] at h
      rw [← ensures_1_1, ← ensures_1_2, cellAt_row, ← ensures_1_3] at h
      have hm : Pure.blankAt a_3 a_2 = "●" := by rw [h]; decide
      unfold Pure.blankAt at hm
      split_ifs at hm
      · exact absurd hm (by decide)
      · exact hm
    first
    | rfl
    | (split_ifs with hc
       · rfl
       · exfalso
         have h0 : ¬a.overlap = true := by intro h; simp [h] at if_cond
         have h1 : 0 ≤ a_1 := by by_contra h; simp [show a_1 < 0 by omega] at if_cond
         have h2 : a_1 < ↑a.cells.size := by by_contra h; simp [show ↑a.cells.size ≤ a_1 by omega] at if_cond
         have h3 : 0 ≤ a_2 := by by_contra h; simp [show a_2 < 0 by omega] at if_cond
         have h4 : a_2 < 40 := by by_contra h; simp [show 40 ≤ a_2 by omega] at if_cond
         simp only [decide_eq_true_eq] at hc
         exact hc (by rw [ensures_1_4]; exact key h0 h1 h2 h3 h4))
  all_goals (trace_state; sorry)

set_option maxHeartbeats 4000000 in
prove_correct spotMapSelection by
  velvet_vcgen [spotMapSelection] with (expose_names; try finish)
  all_goals
    try simp only [natCast_def] at *
    have hs : Pure.selectedFrom #[{ milestone := 0, status := "done", selected := false, tries := "", cap := 0, redone := 0, repairs := 0 },
        { milestone := 1, status := "now", selected := true, tries := "", cap := 0, redone := 0, repairs := 0 }] 0 = 1 := by
      rw [selectedFrom_miss _ 0 (by decide) (by decide), selectedFrom_hit _ 1 (by decide) (by decide)]; rfl
    obtain ⟨h1, h2, _⟩ := ensures_9 (by rw [hs]; decide)
    rw [if_pos (by simp only [Bool.and_eq_true, decide_eq_true_eq]; exact ⟨h1, h2⟩)]
  all_goals (trace_state; sorry)

prove_correct spotOneRepair by
  velvet_vcgen [spotOneRepair] with (expose_names; try finish)
  all_goals first
    | (have h1 := ensures_1
       have h6 := ensures_6
       try specialize h6 (by decide)
       simp [Pure.notesUnder, Pure.hasLoopNote, Pure.mayStop, Pure.repairsNote, Pure.glyph] at h1 h6
       rw [if_pos (by omega)]
       rw [h6]; try decide)
    | (have h1 := ensures_1
       have h5 := ensures_5
       try specialize h5 (by decide)
       simp [Pure.notesUnder, Pure.hasLoopNote, Pure.mayStop, Pure.redoneNote, Pure.glyph] at h1 h5
       rw [if_pos (by omega)]
       rw [h5]; try decide)
    | (have h2 := ensures_2
       try specialize h2 (by decide)
       obtain ⟨h0, h2⟩ := h2
       rw [if_pos h0, h2]
       simp [Pure.glyph, Pure.triesWord]
       try decide)
    | (trace_state; sorry)

prove_correct spotTwoRepairs by
  velvet_vcgen [spotTwoRepairs] with (expose_names; try finish)
  all_goals first
    | (have h1 := ensures_1
       have h6 := ensures_6
       try specialize h6 (by decide)
       simp [Pure.notesUnder, Pure.hasLoopNote, Pure.mayStop, Pure.repairsNote, Pure.glyph] at h1 h6
       rw [if_pos (by omega)]
       rw [h6]; try decide)
    | (have h1 := ensures_1
       have h5 := ensures_5
       try specialize h5 (by decide)
       simp [Pure.notesUnder, Pure.hasLoopNote, Pure.mayStop, Pure.redoneNote, Pure.glyph] at h1 h5
       rw [if_pos (by omega)]
       rw [h5]; try decide)
    | (have h2 := ensures_2
       try specialize h2 (by decide)
       obtain ⟨h0, h2⟩ := h2
       rw [if_pos h0, h2]
       simp [Pure.glyph, Pure.triesWord]
       try decide)
    | (trace_state; sorry)

prove_correct spotRedoneSix by
  velvet_vcgen [spotRedoneSix] with (expose_names; try finish)
  all_goals first
    | (have h1 := ensures_1
       have h6 := ensures_6
       try specialize h6 (by decide)
       simp [Pure.notesUnder, Pure.hasLoopNote, Pure.mayStop, Pure.repairsNote, Pure.glyph] at h1 h6
       rw [if_pos (by omega)]
       rw [h6]; try decide)
    | (have h1 := ensures_1
       have h5 := ensures_5
       try specialize h5 (by decide)
       simp [Pure.notesUnder, Pure.hasLoopNote, Pure.mayStop, Pure.redoneNote, Pure.glyph] at h1 h5
       rw [if_pos (by omega)]
       rw [h5]; try decide)
    | (have h2 := ensures_2
       try specialize h2 (by decide)
       obtain ⟨h0, h2⟩ := h2
       rw [if_pos h0, h2]
       simp [Pure.glyph, Pure.triesWord]
       try decide)
    | (trace_state; sorry)

prove_correct spotTriesUnicode by
  velvet_vcgen [spotTriesUnicode] with (expose_names; try finish)
  all_goals first
    | (have h1 := ensures_1
       have h6 := ensures_6
       try specialize h6 (by decide)
       simp [Pure.notesUnder, Pure.hasLoopNote, Pure.mayStop, Pure.repairsNote, Pure.glyph] at h1 h6
       rw [if_pos (by omega)]
       rw [h6]; try decide)
    | (have h1 := ensures_1
       have h5 := ensures_5
       try specialize h5 (by decide)
       simp [Pure.notesUnder, Pure.hasLoopNote, Pure.mayStop, Pure.redoneNote, Pure.glyph] at h1 h5
       rw [if_pos (by omega)]
       rw [h5]; try decide)
    | (have h2 := ensures_2
       try specialize h2 (by decide)
       obtain ⟨h0, h2⟩ := h2
       rw [if_pos h0, h2]
       simp [Pure.glyph, Pure.triesWord]
       try decide)
    | (trace_state; sorry)

prove_correct spotTriesAscii by
  velvet_vcgen [spotTriesAscii] with (expose_names; try finish)
  all_goals first
    | (have h1 := ensures_1
       have h6 := ensures_6
       try specialize h6 (by decide)
       simp [Pure.notesUnder, Pure.hasLoopNote, Pure.mayStop, Pure.repairsNote, Pure.glyph] at h1 h6
       rw [if_pos (by omega)]
       rw [h6]; try decide)
    | (have h1 := ensures_1
       have h5 := ensures_5
       try specialize h5 (by decide)
       simp [Pure.notesUnder, Pure.hasLoopNote, Pure.mayStop, Pure.redoneNote, Pure.glyph] at h1 h5
       rw [if_pos (by omega)]
       rw [h5]; try decide)
    | (have h2 := ensures_2
       try specialize h2 (by decide)
       obtain ⟨h0, h2⟩ := h2
       rw [if_pos h0, h2]
       simp [Pure.glyph, Pure.triesWord]
       try decide)
    | (trace_state; sorry)

prove_correct spotTravelledTurnTone by
  velvet_vcgen [spotTravelledTurnTone] with (expose_names; try finish)
  all_goals first
    | (have h := (ensures_2 (a.size - 1) (by omega)).2.2.2
       simp [reachedAt_iff, numberAt_eq] at h
       rw [if_pos (by simp [h, ensures_1_1])])
    | (trace_state; sorry)

prove_correct spotTagWordsUnicode by
  velvet_vcgen [spotTagWordsUnicode] with (expose_names; try finish)
  all_goals first
    | (have hs := ensures_3
       have h : Pure.textAt a.tags 0 = (if false = true then "[x] P." else "✓ P…") := by
         have h0 := ensures_4 0 (by simp)
         rw [← tagText_plan10]
         simpa using h0
       simp only [List.size_toArray, List.length_cons, List.length_nil] at hs
       rw [textAt_eq, if_pos (by omega)] at h
       simp only [Int.toNat_zero] at h
       rw [if_pos (by omega), h]
       decide)
    | (trace_state; sorry)

prove_correct spotTagWordsAscii by
  velvet_vcgen [spotTagWordsAscii] with (expose_names; try finish)
  all_goals first
    | (have hs := ensures_3
       have h : Pure.textAt a.tags 0 = (if true = true then "[x] P." else "✓ P…") := by
         have h0 := ensures_4 0 (by simp)
         rw [← tagText_plan10]
         simpa using h0
       simp only [List.size_toArray, List.length_cons, List.length_nil] at hs
       rw [textAt_eq, if_pos (by omega)] at h
       simp only [Int.toNat_zero] at h
       rw [if_pos (by omega), h]
       decide)
    | (trace_state; sorry)
