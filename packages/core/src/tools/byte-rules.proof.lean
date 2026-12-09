import «byte-rules.def»

set_option velvet.semantics.termination "total"

namespace ByteRules

theorem set_get (a : Array Int) (j i : Nat) (v : Int) (hi : i < a.size) :
    (a.setIfInBounds j v)[i]! = if j = i then v else a[i]! := by
  rw [getElem!_pos (a.setIfInBounds j v) i (by simp [hi]), getElem!_pos a i hi]
  exact Array.getElem_setIfInBounds hi

/-- The generated Lean writes a natural number's cast to an integer as the class's own `NatCast.natCast`, which `omega`
reads only as `Nat.cast`: the two are the same term, unfolded. -/
theorem natCast_eq (n : Nat) : (NatCast.natCast n : Int) = (n : Int) := rfl

theorem toNat_ne (x : Int) (i : Nat) (h : ¬x.toNat = i) : x ≠ (i : Int) := by
  intro hx
  apply h
  rw [hx]
  simp

theorem toNat_eq (x : Int) (i : Nat) (hx : 0 ≤ x) (h : x.toNat = i) : x = (i : Int) := by
  rw [← Int.toNat_of_nonneg hx, h]

theorem first_nonneg (s : Int) : 0 ≤ (if s < 0 then 0 else s) := by split <;> omega

theorem first_ge (s : Int) : s ≤ (if s < 0 then 0 else s) := by split <;> omega

theorem first_le (s : Int) (i : Nat) (h : s ≤ i) : (if s < 0 then 0 else s) ≤ (i : Int) := by split <;> omega

end ByteRules

prove_correct windowIndex by
  velvet_vcgen [windowIndex] with finish [Pure.windowIndex]

prove_correct byteWindow by
  velvet_vcgen [byteWindow] with (expose_names; try finish)
  all_goals (simp only [Pure.byteWindow, Pure.windowIndex] at *; split_ifs at * <;> omega)

/-- The window lies inside the buffer and never ends before it starts, so `textOfBytes` turns its bounds into numbers exactly. -/
theorem byteWindow_inside_buffer (length start «end» : Int) (h : length ≥ 0) :
    0 ≤ (Pure.byteWindow length start «end»).«from» ∧
      (Pure.byteWindow length start «end»).«from» ≤ (Pure.byteWindow length start «end»).«to» ∧
      (Pure.byteWindow length start «end»).«to» ≤ length := by
  simp only [Pure.byteWindow, Pure.windowIndex]
  split_ifs <;> omega

prove_correct compareBytes by
  velvet_vcgen [compareBytes] with (expose_names; try finish)
  all_goals (simp only [Pure.compareBytes] at *; split_ifs at * <;> omega)

set_option linter.unusedTactic false in
prove_correct blankedBytes by
  velvet_vcgen [blankedBytes] with (expose_names)
  all_goals (try dsimp only at *)
  all_goals (try simp only [Bool.and_eq_true, decide_eq_true_eq, Array.set!_eq_setIfInBounds,
    Array.size_setIfInBounds] at *)
  all_goals (try have hf0 := ByteRules.first_nonneg ranges[next]!.start)
  all_goals (try have hfs := ByteRules.first_ge ranges[next]!.start)
  all_goals (try have hfl : ∀ i : Nat, ranges[next]!.start ≤ (i : Int) →
    (if ranges[next]!.start < 0 then 0 else ranges[next]!.start) ≤ (i : Int) := fun i h => ByteRules.first_le _ i h)
  all_goals (try generalize (if ranges[next]!.start < 0 then 0 else ranges[next]!.start) = f at *)
  all_goals (try (have hl1 := h_loop_1; simp only [Bool.and_eq_true, decide_eq_true_eq] at hl1))
  all_goals (try simp only [ByteRules.natCast_eq, Nat.cast_add, Nat.cast_one] at *)
  all_goals (try omega)
  all_goals first
    | (right; trivial; done)
    | (intros; trivial; done)
    -- The loop ends with every range blanked.
    | (intro i hi
       have hn : next = ranges.size := by omega
       subst hn
       first | exact invariant_3 i hi | exact invariant_4 i hi
       done)
    -- A range's inner loop starts with nothing of it blanked yet.
    | (intro i hi h h10 h13
       rcases h with hA | ⟨hs, hlt⟩
       · exact invariant_3 i hi hA h10 h13
       · exfalso
         have := hfl i hs
         omega
       done)
    | (intro i hi h
       apply invariant_4 i hi
       rintro ⟨hA, h10, h13⟩
       exact h ⟨Or.inl hA, h10, h13⟩
       done)
    -- After a range's inner loop, the ranges before the next one are blanked.
    | (rintro i hi ⟨k, hk, hks, hke⟩ h10 h13
       apply invariant_7 i hi _ h10 h13
       by_cases hkn : k < next
       · exact Or.inl ⟨k, hkn, hks, hke⟩
       · have hkeq : k = next := by omega
         rw [hkeq] at hks hke
         have hlt : (i : Int) < f + ↑step := by omega
         exact Or.inr ⟨hks, hlt⟩
       done)
    | (intro i hi h
       apply invariant_8 i hi
       rintro ⟨hAB, h10, h13⟩
       apply h
       refine ⟨?_, h10, h13⟩
       rcases hAB with ⟨k, hk, hks, hke⟩ | ⟨hs, hlt⟩
       · exact ⟨k, by omega, hks, hke⟩
       · have := hfl i hs
         have hie : (i : Int) < ranges[next]!.end := by omega
         exact ⟨next, by omega, hs, hie⟩
       done)
    -- A step of the inner loop blanks the byte it reaches, unless it is a line break.
    | (intro i hi h h10 h13
       have hio : i < out.size := by omega
       rw [ByteRules.set_get out _ i 32 hio]
       by_cases heq : (f + ↑step).toNat = i
       · simp only [heq, ↓reduceIte]
       · simp only [heq, ↓reduceIte]
         have hne := ByteRules.toNat_ne _ i heq
         apply invariant_7 i hi _ h10 h13
         rcases h with hA | ⟨hs, hlt⟩
         · exact Or.inl hA
         · have hlt' : (i : Int) < f + ↑step := by omega
           exact Or.inr ⟨hs, hlt'⟩
       done)
    | (intro i hi h
       have hio : i < out.size := by omega
       rw [ByteRules.set_get out _ i 32 hio]
       by_cases heq : (f + ↑step).toNat = i
       · simp only [heq, ↓reduceIte]
         exfalso
         have hx := ByteRules.toNat_eq _ i (by omega) heq
         apply h
         rw [← heq]
         have hs : ranges[next]!.start ≤ ((f + ↑step).toNat : Int) := by omega
         have hlt : (((f + ↑step).toNat : Nat) : Int) < f + (↑step + 1) := by omega
         exact ⟨Or.inr ⟨hs, hlt⟩, if_cond.1, if_cond.2⟩
       · simp only [heq, ↓reduceIte]
         have hne := ByteRules.toNat_ne _ i heq
         apply invariant_8 i hi
         rintro ⟨hAB, h10, h13⟩
         apply h
         refine ⟨?_, h10, h13⟩
         rcases hAB with hA | ⟨hs, hlt⟩
         · exact Or.inl hA
         · have hlt' : (i : Int) < f + (↑step + 1) := by omega
           exact Or.inr ⟨hs, hlt'⟩
       done)
    -- A step at a line break leaves the byte as it was.
    | (intro i hi h h10 h13
       by_cases heq : (f + ↑step).toNat = i
       · exfalso
         rw [heq] at if_cond
         exact if_cond ⟨h10, h13⟩
       · have hne := ByteRules.toNat_ne _ i heq
         apply invariant_7 i hi _ h10 h13
         rcases h with hA | ⟨hs, hlt⟩
         · exact Or.inl hA
         · have hlt' : (i : Int) < f + ↑step := by omega
           exact Or.inr ⟨hs, hlt'⟩
       done)
    | (intro i hi h
       apply invariant_8 i hi
       rintro ⟨hAB, h10, h13⟩
       apply h
       refine ⟨?_, h10, h13⟩
       rcases hAB with hA | ⟨hs, hlt⟩
       · exact Or.inl hA
       · have hlt' : (i : Int) < f + (↑step + 1) := by omega
         exact Or.inr ⟨hs, hlt'⟩
       done)
