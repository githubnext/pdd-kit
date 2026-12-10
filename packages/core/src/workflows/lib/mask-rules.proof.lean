import «mask-rules.def»

set_option velvet.semantics.termination "total"

namespace MaskRulesProof

theorem bb_nonneg (u : Array String) (f a : Nat) : 0 ≤ Pure.backslashesBefore u f a := by
  induction a with
  | zero => rw [Pure.backslashesBefore]; simp
  | succ n ih =>
    rw [Pure.backslashesBefore]
    split_ifs <;> (simp_all; try omega)

theorem bb_le (u : Array String) (f a : Nat) (h : a ≤ f) : Pure.backslashesBefore u f a = 0 := by
  rw [Pure.backslashesBefore]; simp; omega

theorem bb_succ_bs (u : Array String) (f a : Nat) (hb : u[a]! = "\\") (hf : f ≤ a) :
    Pure.backslashesBefore u f (a + 1) = 1 + Pure.backslashesBefore u f a := by
  rw [Pure.backslashesBefore]; simp [hb]; omega

theorem bb_succ_nbs (u : Array String) (f a : Nat) (hb : ¬ u[a]! = "\\") :
    Pure.backslashesBefore u f (a + 1) = 0 := by
  rw [Pure.backslashesBefore]; simp [hb]

theorem tmod2 (n : Int) (h : 0 ≤ n) : n.tmod 2 = n % 2 := by
  exact Int.tmod_eq_emod_of_nonneg h

/-- A stop is a unit Lean compares as `units[at]` with its open quote, or a line break where the quote isn't a backtick. -/
theorem stopsAt_iff (u : Array String) (o a : Nat) (ho : o < u.size) (ha : a < u.size) :
    Pure.stopsAt u o a = true ↔ (u[a]! = u[o]! ∨ (¬ u[o]! = "`" ∧ u[a]! = "\n")) := by
  simp [Pure.stopsAt, ho, ha]

theorem pairAt_size {u : Array String} {a : Int} {x y : String} (h : Pure.pairAt u a x y = true) :
    0 ≤ a ∧ a + 2 ≤ u.size := by
  simp [Pure.pairAt, Pure.unitIs] at h
  omega

theorem blockOpenAt_size {u : Array String} {a : Int} {l : String} (h : Pure.blockOpenAt u a l = true) :
    0 ≤ a ∧ a + 2 ≤ u.size := by
  simp only [Pure.blockOpenAt, decide_eq_true_eq] at h
  rcases h with h | h | h
  · exact pairAt_size h.2
  · exact pairAt_size h.2
  · exact pairAt_size h.2

theorem blockCloseAt_size {u : Array String} {a : Int} {l : String} (h : Pure.blockCloseAt u a l = true) :
    0 ≤ a ∧ a + 2 ≤ u.size := by
  simp only [Pure.blockCloseAt, decide_eq_true_eq] at h
  rcases h with h | h | h
  · exact pairAt_size h.2
  · exact pairAt_size h.2
  · exact pairAt_size h.2.2.2

theorem blockOpenAt_nat {u : Array String} {a : Nat} {l : String} (h : Pure.blockOpenAt u (↑a) l = true) :
    a + 2 ≤ u.size := by
  have := blockOpenAt_size h; omega

theorem blockCloseAt_nat {u : Array String} {a : Nat} {l : String} (h : Pure.blockCloseAt u (↑a) l = true) :
    a + 2 ≤ u.size := by
  have := blockCloseAt_size h; omega

theorem unitIs_pred {u : Array String} {p : Nat} {x : String} (h : Pure.unitIs u (↑p - 1) x = true) :
    1 ≤ p ∧ p - 1 < u.size ∧ u[p - 1]! = x := by
  simp only [Pure.unitIs, decide_eq_true_eq] at h
  obtain ⟨h1, h2, h3⟩ := h
  have hp : 1 ≤ p := by omega
  refine ⟨hp, by omega, ?_⟩
  have : ((↑p : Int) - 1).toNat = p - 1 := by omega
  rw [this] at h3
  exact h3

theorem cast_pred (p : Nat) (h : 1 ≤ p) : ((p - 1 : Nat) : Int) = (p : Int) - 1 := by omega

theorem br_end (u : Array String) (l : String) (scan d : Nat) (h : u.size ≤ scan ∨ d = 0) :
    Pure.blockRule u l scan d = scan := by
  rw [Pure.blockRule]
  rcases h with h | h
  · simp [h]
  · simp [h]

theorem br_open (u : Array String) (l : String) (scan d : Nat) (hs : scan < u.size) (hd : 0 < d)
    (hn : Pure.nests l = true) (ho : Pure.blockOpenAt u scan l = true) :
    Pure.blockRule u l scan d = Pure.blockRule u l (scan + 2) (d + 1) := by
  rw [Pure.blockRule]
  simp [show ¬ u.size ≤ scan by omega, show d ≠ 0 by omega, hn, ho]

theorem br_close (u : Array String) (l : String) (scan d : Nat) (hs : scan < u.size) (hd : 0 < d)
    (hn : ¬(Pure.nests l = true ∧ Pure.blockOpenAt u scan l = true)) (hc : Pure.blockCloseAt u scan l = true) :
    Pure.blockRule u l scan d = Pure.blockRule u l (scan + 2) (d - 1) := by
  rw [Pure.blockRule]
  simp only [show ¬ u.size ≤ scan by omega, show d ≠ 0 by omega, if_false, ge_iff_le]
  rw [if_neg (by simpa using hn), if_pos (by simpa using hc)]

theorem br_skip (u : Array String) (l : String) (scan d : Nat) (hs : scan < u.size) (hd : 0 < d)
    (hn : ¬(Pure.nests l = true ∧ Pure.blockOpenAt u scan l = true)) (hc : ¬Pure.blockCloseAt u scan l = true) :
    Pure.blockRule u l scan d = Pure.blockRule u l (scan + 1) d := by
  rw [Pure.blockRule]
  simp only [show ¬ u.size ≤ scan by omega, show d ≠ 0 by omega, if_false, ge_iff_le]
  rw [if_neg (by simpa using hn), if_neg (by simpa using hc)]

end MaskRulesProof

open MaskRulesProof

prove_correct unitIs by
  velvet_vcgen [unitIs] with finish [Pure.unitIs]

prove_correct pairAt by
  velvet_vcgen [pairAt] with finish [Pure.pairAt]

prove_correct hexAt by
  velvet_vcgen [hexAt] with finish [Pure.hexAt]

prove_correct lineUnitAt by
  velvet_vcgen [lineUnitAt] with finish [Pure.lineUnitAt]

prove_correct charLiteralAt by
  velvet_vcgen [charLiteralAt] with finish [Pure.charLiteralAt]

prove_correct cLike by
  velvet_vcgen [cLike] with finish [Pure.cLike]

prove_correct nests by
  velvet_vcgen [nests] with finish [Pure.nests]

prove_correct specLineAt by
  velvet_vcgen [specLineAt] with finish [Pure.specLineAt]

prove_correct lineCommentAt by
  velvet_vcgen [lineCommentAt] with finish [Pure.lineCommentAt]

prove_correct blockOpenAt by
  velvet_vcgen [blockOpenAt] with finish [Pure.blockOpenAt]

prove_correct blockCloseAt by
  velvet_vcgen [blockCloseAt] with finish [Pure.blockCloseAt]

prove_correct tripleAt by
  velvet_vcgen [tripleAt] with finish [Pure.tripleAt]

prove_correct quoteAt by
  velvet_vcgen [quoteAt] with finish [Pure.quoteAt]

prove_correct opensAt by
  velvet_vcgen [opensAt] with finish [Pure.opensAt]

prove_correct backslashesBefore by
  velvet_vcgen [backslashesBefore] with finish [Pure.backslashesBefore]

prove_correct stopsAt by
  velvet_vcgen [stopsAt] with finish [Pure.stopsAt]

prove_correct spaceAt by
  velvet_vcgen [spaceAt] with finish [Pure.spaceAt]

prove_correct lineEnd by
  velvet_vcgen [lineEnd] with expose_names
  all_goals try (first | assumption | omega | (simp; done))
  all_goals try simp only [Bool.and_eq_true, decide_eq_true_eq] at h_loop
  · intro h
    by_contra hc
    apply h_done_with
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨h, hc⟩
  · omega
  · omega
  · intro p hp1 hp2
    by_cases hpe : p < «end»
    · exact invariant_3 p hp1 hpe
    · obtain rfl : p = «end» := by omega
      exact h_loop.2

prove_correct blockEnd by
  velvet_vcgen [blockEnd] with expose_names
  all_goals subst_vars
  all_goals try simp only [Bool.and_eq_true, decide_eq_true_eq] at h_loop
  all_goals try (first | assumption | omega | (simp; done))
  · exact blockOpenAt_nat require_1
  · have h : units.size ≤ scan ∨ depth = 0 := by
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h_done_with; omega
    rw [← invariant_3, br_end _ _ _ _ h]
  · intro h
    apply invariant_4
    by_contra hd
    exact h_done_with (by simp only [Bool.and_eq_true, decide_eq_true_eq]; omega)
  · intro hn p hp1 hp2
    rcases invariant_5 hn with hd | hd
    · exact invariant_6 hn hd p hp1 (by omega)
    · exact invariant_7 hn hd p hp1 (by omega)
  all_goals first
    | exact blockOpenAt_nat if_cond_1
    | exact blockCloseAt_nat if_cond_2
    | (rw [← invariant_3, br_open _ _ _ _ h_loop.1 h_loop.2 if_cond if_cond_1])
    | (rw [← invariant_3, br_close _ _ _ _ h_loop.1 h_loop.2 (fun h => if_cond_1 h.2) if_cond_2])
    | (rw [← invariant_3, br_close _ _ _ _ h_loop.1 h_loop.2 (fun h => if_cond h.1) if_cond_2])
    | (rw [← invariant_3, br_skip _ _ _ _ h_loop.1 h_loop.2 (fun h => if_cond_1 h.2) if_cond_2])
    | (rw [← invariant_3, br_skip _ _ _ _ h_loop.1 h_loop.2 (fun h => if_cond h.1) if_cond_2])
    | (intro hn; exact absurd if_cond hn)
    | (intro _; simpa using if_cond_2)
    | simpa using h_loop
    | (intro hn; rcases invariant_5 hn with hd | hd <;> omega)
    | (intro hn hd; rcases invariant_5 hn with hd' | hd' <;> omega)
    | (intro hn _ p hp1 hp2
       rcases invariant_5 hn with hd | hd
       · exact invariant_6 hn hd p hp1 (by omega)
       · omega)
    | (intro hn hd p hp1 hp2
       by_cases hps : p < scan
       · exact invariant_6 hn hd p hp1 hps
       · obtain rfl : p = scan := by omega
         exact if_cond_2)

prove_correct tripleEnd by
  velvet_vcgen [tripleEnd] with expose_names
  all_goals try (first | assumption | omega | (simp; done))
  all_goals try simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', Bool.and_eq_false_imp] at h_loop
  · split_ifs <;> omega
  · split_ifs <;> omega
  · intro h
    split_ifs at h ⊢ with hs
    · have hm : units[scan]! = units[«at»]! ∧ units[scan + 1]! = units[«at»]! ∧ units[scan + 2]! = units[«at»]! := by
        by_contra hc
        apply h_done_with
        simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true']
        refine ⟨hs, ?_⟩
        simpa [Bool.and_eq_false_iff, not_and_or] using hc
      have e1 : scan + 3 - 3 = scan := by omega
      have e2 : scan + 3 - 2 = scan + 1 := by omega
      have e3 : scan + 3 - 1 = scan + 2 := by omega
      rw [e1, e2, e3]
      exact ⟨by omega, hm.1, hm.2.1, hm.2.2⟩
    · omega
  · intro p hp1 hp2
    apply invariant_3 p hp1
    split_ifs at hp2 with hs
    · omega
    · omega
  · omega
  · omega
  · intro p hp1 hp2
    by_cases hps : p < scan
    · exact invariant_3 p hp1 hps
    · obtain rfl : p = scan := by omega
      intro hm
      simp [hm.1, hm.2.1, hm.2.2] at h_loop

prove_correct quoteEnd by
  velvet_vcgen [quoteEnd] with expose_names
  all_goals try (first | assumption | omega | (simp; done))
  all_goals try simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h_loop
  · rw [bb_le _ _ _ (le_refl _)]; rfl
  · intro h
    refine ⟨?_, invariant_3⟩
    rw [stopsAt_iff _ _ _ require_1 h]
    by_contra hc
    apply h_done_with
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]
    push_neg at hc
    refine ⟨⟨h, hc.1⟩, ?_⟩
    by_cases hb : units[«at»]! = "`"
    · exact Or.inl hb
    · exact Or.inr (hc.2 hb)
  · split_ifs <;> omega
  · split_ifs <;> omega
  · have hnn := bb_nonneg units («at» + 1) scan
    rw [tmod2 _ hnn] at invariant_3
    split_ifs with hb
    · have h1 : scan + 2 = (scan + 1) + 1 := by omega
      rw [h1]
      by_cases hb2 : units[scan + 1]! = "\\"
      · rw [bb_succ_bs _ _ _ hb2 (by omega), bb_succ_bs _ _ _ hb (by omega)]
        have := bb_nonneg units («at» + 1) scan
        rw [tmod2 _ (by omega)]
        omega
      · rw [bb_succ_nbs _ _ _ hb2]; rfl
    · rw [bb_succ_nbs _ _ _ hb]; rfl
  · intro q hq1 hq2 hq3
    by_cases hqs : q < scan
    · exact invariant_4 q hq1 hqs hq3
    · by_cases hqe : q = scan
      · subst hqe
        rw [stopsAt_iff _ _ _ require_1 h_loop.1.1]
        rintro (h | ⟨h1, h2⟩)
        · exact h_loop.1.2 h
        · rcases h_loop.2 with h | h
          · exact h1 h
          · exact h h2
      · split_ifs at hq2 with hb
        · obtain rfl : q = scan + 1 := by omega
          rw [bb_succ_bs _ _ _ hb (by omega)] at hq3
          have hnn := bb_nonneg units («at» + 1) scan
          rw [tmod2 _ hnn] at invariant_3
          rw [tmod2 _ (by omega)] at hq3
          omega
        · omega

prove_correct blockRule by
  velvet_vcgen [blockRule] with finish [Pure.blockRule]

prove_correct bracketBefore by
  velvet_vcgen [bracketBefore] with finish [Pure.bracketBefore]

prove_correct namedBefore by
  velvet_vcgen [namedBefore] with finish [Pure.namedBefore]

prove_correct attributeNamedBefore by
  velvet_vcgen [attributeNamedBefore] with finish [Pure.attributeNamedBefore]

prove_correct attributeOpenBefore by
  velvet_vcgen [attributeOpenBefore] with finish [Pure.attributeOpenBefore]

prove_correct specAttributeBefore by
  velvet_vcgen [specAttributeBefore] with finish [Pure.specAttributeBefore]

