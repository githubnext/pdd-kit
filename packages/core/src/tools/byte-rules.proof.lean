import «byte-rules.def»

set_option velvet.semantics.termination "total"

namespace ByteRules

theorem set_get (a : Array Int) (j i : Nat) (v : Int) (hi : i < a.size) :
    (a.setIfInBounds j v)[i]! = if j = i then v else a[i]! := by
  rw [getElem!_pos (a.setIfInBounds j v) i (by simp [hi]), getElem!_pos a i hi]
  exact Array.getElem_setIfInBounds hi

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

prove_correct spanIndex by
  velvet_vcgen [spanIndex] with finish [Pure.spanIndex]

prove_correct byteSpan by
  velvet_vcgen [byteSpan] with (expose_names; try finish)
  all_goals (simp only [Pure.byteSpan, Pure.spanIndex] at *; split_ifs at * <;> omega)

/-- The span lies inside the buffer, and a byte of the buffer is in it exactly when it is in the range from `start` up to
`end`: so `blankBytes` blanks, range by range, exactly the bytes of each range that are in the file. -/
theorem byteSpan_keeps_range (length start «end» : Int) (h : length ≥ 0) :
    0 ≤ (Pure.byteSpan length start «end»).«from» ∧
      (Pure.byteSpan length start «end»).«from» ≤ (Pure.byteSpan length start «end»).«to» ∧
      (Pure.byteSpan length start «end»).«to» ≤ length ∧
      ∀ i : Nat, (i : Int) < length →
        ((Pure.byteSpan length start «end»).«from» ≤ i ∧ (i : Int) < (Pure.byteSpan length start «end»).«to» ↔
          start ≤ i ∧ (i : Int) < «end») := by
  simp only [Pure.byteSpan, Pure.spanIndex]
  split_ifs <;> refine ⟨by omega, by omega, by omega, fun i hi => by omega⟩

prove_correct compareBytes by
  velvet_vcgen [compareBytes] with (expose_names; try finish)
  all_goals (simp only [Pure.compareBytes] at *; split_ifs at * <;> omega)

prove_correct blankedBytes by
  velvet_vcgen [blankedBytes] with (expose_names)
  all_goals (try simp only [Bool.and_eq_true, decide_eq_true_eq, Array.set!_eq_setIfInBounds,
    Array.size_setIfInBounds] at *)
  all_goals (try omega)
  all_goals first
    | (intros; trivial)
    -- The loop ends with every byte blanked or kept.
    | (intro i hi h10 h13
       exact invariant_3 i (by omega) h10 h13)
    | (intro i hi h
       exact invariant_4 i hi (h.elim Or.inl (fun h => Or.inr (Or.inl h))))
    -- A step blanks the byte it reaches, unless it is a line break, and leaves every other byte.
    | (intro i hi h10 h13
       rw [ByteRules.set_get out _ i 32 (by omega)]
       split
       · rfl
       · exact invariant_3 i (by omega) h10 h13)
    | (intro i hi h
       rw [ByteRules.set_get out _ i 32 (by omega)]
       split
       · rename_i heq
         subst heq
         rcases h with h | h | h
         · exact absurd h if_cond.1
         · exact absurd h if_cond.2
         · omega
       · rename_i hne
         apply invariant_4 i hi
         rcases h with h | h | h
         · exact Or.inl h
         · exact Or.inr (Or.inl h)
         · exact Or.inr (Or.inr (by omega)))
    | (intro i hi h10 h13
       by_cases heq : i = «at»
       · subst heq
         exact absurd ⟨h10, h13⟩ if_cond
       · exact invariant_3 i (by omega) h10 h13)
    | (intro i hi h
       apply invariant_4 i hi
       rcases h with h | h | h
       · exact Or.inl h
       · exact Or.inr (Or.inl h)
       · exact Or.inr (Or.inr (by omega)))
