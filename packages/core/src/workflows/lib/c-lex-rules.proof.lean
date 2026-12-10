import «c-lex-rules.def»
import Mathlib.Tactic.IntervalCases

set_option velvet.semantics.termination "total"

namespace CLexProof

theorem lr_end (u : Array String) (a : Nat) (h : u.size ≤ a) : Pure.lineRule u a = u.size := by
  rw [Pure.lineRule]; simp [show a ≥ u.size by omega]

theorem lr_nl (u : Array String) (a : Nat) (h : a < u.size) (hn : u[a]! = "\n") : Pure.lineRule u a = a := by
  rw [Pure.lineRule]; simp [show ¬ a ≥ u.size by omega, hn]

theorem lr_step (u : Array String) (a : Nat) (h : a < u.size) (hn : ¬u[a]! = "\n") :
    Pure.lineRule u a = Pure.lineRule u (a + 1) := by
  rw [Pure.lineRule]; simp [show ¬ a ≥ u.size by omega, hn]

theorem pair_iff (u : Array String) (a : Nat) (x y : String) (h : a + 1 < u.size) :
    Pure.pairAt u (↑a) x y = true ↔ u[a]! = x ∧ u[a + 1]! = y := by
  simp only [Pure.pairAt, Pure.unitIs, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨_, _, h1⟩, _, _, h2⟩
    refine ⟨by simpa using h1, ?_⟩
    have e : ((↑a : Int) + 1).toNat = a + 1 := by omega
    rw [e] at h2; exact h2
  · rintro ⟨h1, h2⟩
    refine ⟨⟨by omega, by omega, by simpa using h1⟩, by omega, by omega, ?_⟩
    have e : ((↑a : Int) + 1).toNat = a + 1 := by omega
    rw [e]; exact h2

theorem cr_end (u : Array String) (a : Nat) (h : u.size ≤ a + 1) : Pure.closeRule u a = u.size := by
  rw [Pure.closeRule]; simp [show a + 1 ≥ u.size by omega]

theorem cr_close (u : Array String) (a : Nat) (h : a + 1 < u.size) (hp : u[a]! = "*" ∧ u[a + 1]! = "/") :
    Pure.closeRule u a = a + 2 := by
  rw [Pure.closeRule]
  simp only [show ¬ a + 1 ≥ u.size by omega, ite_false, (pair_iff u a "*" "/" h).2 hp, ite_true]

theorem cr_step (u : Array String) (a : Nat) (h : a + 1 < u.size) (hp : ¬(u[a]! = "*" ∧ u[a + 1]! = "/")) :
    Pure.closeRule u a = Pure.closeRule u (a + 1) := by
  rw [Pure.closeRule]
  have : ¬ Pure.pairAt u (↑a) "*" "/" = true := fun h' => hp ((pair_iff u a "*" "/" h).1 h')
  simp only [show ¬ a + 1 ≥ u.size by omega, ite_false]
  rw [ite_eq_right this]

theorem qr_end (u : Array String) (o s : Nat) (h : u.size ≤ s) : Pure.quoteRule u o s = u.size := by
  rw [Pure.quoteRule]; simp [show s ≥ u.size by omega]

theorem qr_stop (u : Array String) (o s : Nat) (h : s < u.size) (hs : u[s]! = u[o]! ∨ u[s]! = "\n") :
    Pure.quoteRule u o s = s + 1 := by
  rw [Pure.quoteRule]; simp [show ¬ s ≥ u.size by omega, hs]

theorem qr_step (u : Array String) (o s : Nat) (h : s < u.size) (h1 : ¬u[s]! = u[o]!) (h2 : ¬u[s]! = "\n") :
    Pure.quoteRule u o s = Pure.quoteRule u o (s + if u[s]! = "\\" then 2 else 1) := by
  rw [Pure.quoteRule]
  simp only [show ¬ s ≥ u.size by omega, ite_false]
  rw [ite_eq_right (by simp [h1, h2])]
  split_ifs <;> rfl

theorem nr_end (u : Array String) (n w : Array Bool) (a : Nat) (h : u.size ≤ a) : Pure.nameRule u n w a = a := by
  rw [Pure.nameRule]; simp [show a ≥ u.size by omega]

theorem nr_stop (u : Array String) (n w : Array Bool) (a : Nat) (h : a < u.size) (hn : ¬n[a]! = true) :
    Pure.nameRule u n w a = a := by
  rw [Pure.nameRule]; simp [show ¬ a ≥ u.size by omega, hn]

theorem nr_step (u : Array String) (n w : Array Bool) (a : Nat) (h : a < u.size) (hn : n[a]! = true) :
    Pure.nameRule u n w a = Pure.nameRule u n w (a + if (w[a]! && decide (a + 1 < u.size)) = true then 2 else 1) := by
  rw [Pure.nameRule]
  simp only [show ¬ a ≥ u.size by omega, ite_false, hn, not_true, Bool.and_eq_true, decide_eq_true_eq]
  split_ifs <;> rfl

end CLexProof

namespace CLexProof

theorem push_lt {α : Type} [Inhabited α] {a : Array α} (x : α) {k : Nat} (h : k < a.size) :
    (a.push x)[k]! = a[k]! := by
  simp [getElem!_def, Array.getElem?_push, h, Nat.ne_of_lt h]

theorem push_at {α : Type} [Inhabited α] {a : Array α} (x : α) {k : Nat} (h : k = a.size) :
    (a.push x)[k]! = x := by
  subst h; simp

theorem nc (n : Nat) : @NatCast.natCast Int instNatCastInt n = @Nat.cast Int instNatCastInt n := rfl

end CLexProof

open CLexProof

prove_correct unitIs by
  velvet_vcgen [unitIs] with finish [Pure.unitIs]

prove_correct pairAt by
  velvet_vcgen [pairAt] with finish [Pure.pairAt]

prove_correct spliceAt by
  velvet_vcgen [spliceAt] with finish [Pure.spliceAt]

prove_correct spaceAt by
  velvet_vcgen [spaceAt] with finish [Pure.spaceAt]

prove_correct lineRule by
  velvet_vcgen [lineRule] with finish [Pure.lineRule]

prove_correct closeRule by
  velvet_vcgen [closeRule] with finish [Pure.closeRule]

prove_correct quoteRule by
  velvet_vcgen [quoteRule] with finish [Pure.quoteRule]

prove_correct nameRule by
  velvet_vcgen [nameRule] with finish [Pure.nameRule]

prove_correct punctLength by
  velvet_vcgen [punctLength] with finish [Pure.punctLength]

prove_correct kindAt by
  velvet_vcgen [kindAt] with finish [Pure.kindAt]

prove_correct endAt by
  velvet_vcgen [endAt] with finish [Pure.endAt]

prove_correct lineEnd by
  velvet_vcgen [lineEnd] with expose_names
  all_goals try simp only [Bool.and_eq_true, decide_eq_true_eq] at h_loop
  all_goals try (first | assumption | omega | (simp; done))
  · rw [← invariant_3]
    by_cases hlt : «end» < units.size
    · have hn : units[«end»]! = "\n" := by
        by_contra hc; exact h_done_with (by simp only [Bool.and_eq_true, decide_eq_true_eq]; exact ⟨hlt, hc⟩)
      rw [lr_nl _ _ hlt hn]
    · rw [lr_end _ _ (by omega)]; congr 1; omega
  · rw [← invariant_3, lr_step _ _ h_loop.1 h_loop.2]
  · simpa using h_loop

prove_correct closeEnd by
  velvet_vcgen [closeEnd] with expose_names
  all_goals try (first | assumption | omega | (simp; done))
  · rw [← invariant_3]
    split_ifs with hlt
    · have hp : units[scan]! = "*" ∧ units[scan + 1]! = "/" := by
        simpa [hlt] using h_done_with
      rw [cr_close _ _ hlt hp]; push_cast; rfl
    · rw [cr_end _ _ (by omega)]
  all_goals try simp only [Bool.and_eq_true, decide_eq_true_eq] at h_loop
  all_goals try (first | assumption | omega)
  · rw [← invariant_3, cr_step _ _ h_loop.1 (by simp only [not_and_or]; simpa using h_loop.2)]

prove_correct quoteEnd by
  velvet_vcgen [quoteEnd] with expose_names
  all_goals try (first | assumption | omega | (simp; done))
  · rw [← invariant_2]
    split_ifs with hlt
    · have hs : units[scan]! = units[«at»]! ∨ units[scan]! = "\n" := by
        by_contra hc
        push Not at hc
        exact h_done_with (by simp only [Bool.and_eq_true, decide_eq_true_eq]; exact ⟨⟨hlt, hc.1⟩, hc.2⟩)
      rw [qr_stop _ _ _ hlt hs]; push_cast; rfl
    · rw [qr_end _ _ _ (by omega)]
  all_goals try simp only [Bool.and_eq_true, decide_eq_true_eq] at h_loop
  · split_ifs <;> omega
  · rw [← invariant_2, qr_step _ _ _ h_loop.1.1 h_loop.1.2 h_loop.2]

prove_correct nameEnd by
  velvet_vcgen [nameEnd] with expose_names
  all_goals try (first | assumption | omega | (simp; done))
  · rw [← invariant_3]
    by_cases hlt : «end» < units.size
    · have hn : ¬names[«end»]! = true := by
        intro h; exact h_done_with (by simp only [Bool.and_eq_true, decide_eq_true_eq]; exact ⟨hlt, h⟩)
      rw [nr_stop _ _ _ _ hlt hn]
    · rw [nr_end _ _ _ _ (by omega)]
  all_goals try simp only [Bool.and_eq_true, decide_eq_true_eq] at h_loop
  · split_ifs <;> omega
  · split_ifs with h
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at h; omega
    · omega
  · rw [← invariant_3, nr_step _ _ _ _ h_loop.1 h_loop.2]

prove_correct spliceOffsets by
  velvet_vcgen [spliceOffsets] with expose_names
  all_goals subst_vars
  all_goals try simp only [nc] at *
  all_goals try simp only [Bool.not_eq_eq_eq_not, Bool.not_true] at if_cond
  all_goals try (first | assumption | omega | (simp; done))
  · intro k hk
    have := invariant_2 k hk
    exact ⟨this.1, by omega, this.2.2⟩
  · intro p hp hs
    exact invariant_4 p (by omega) hs
  · intro k hk
    rw [Array.size_push] at hk
    rcases Nat.lt_or_ge k offsets.size with h1 | h1
    · rw [push_lt _ h1]
      have := invariant_2 k h1
      exact ⟨this.1, by omega, this.2.2⟩
    · rw [push_at _ (by omega)]
      exact ⟨by omega, by omega, by simp [if_cond]⟩
  · intro k hk
    rw [Array.size_push] at hk
    rcases Nat.lt_or_ge (k + 1) offsets.size with h1 | h1
    · rw [push_lt _ h1, push_lt _ (by omega)]
      exact invariant_3 k h1
    · rw [push_at _ (show k + 1 = offsets.size by omega), push_lt _ (by omega)]
      have := invariant_2 k (by omega)
      omega
  · intro p hp hs
    rcases Nat.lt_or_ge p «at» with h1 | h1
    · obtain ⟨k, hk, hv⟩ := invariant_4 p h1 hs
      exact ⟨k, by simp; omega, by rw [push_lt _ hk]; exact hv⟩
    · exact ⟨offsets.size, by simp, by rw [push_at _ rfl]; congr 1; omega⟩
  · intro k hk
    have := invariant_2 k hk
    exact ⟨this.1, by omega, this.2.2⟩
  · intro p hp hs
    rcases Nat.lt_or_ge p «at» with h1 | h1
    · exact invariant_4 p h1 hs
    · obtain rfl : p = «at» := by omega
      exact absurd (by simpa using if_cond) hs

namespace CLexProof

theorem lr_bounds (u : Array String) (a : Nat) (h : a ≤ u.size) : a ≤ Pure.lineRule u a ∧ Pure.lineRule u a ≤ u.size := by
  induction h' : u.size - a generalizing a with
  | zero => rw [lr_end _ _ (by omega)]; omega
  | succ m ih =>
    by_cases hn : u[a]! = "\n"
    · rw [lr_nl _ _ (by omega) hn]; omega
    · rw [lr_step _ _ (by omega) hn]; have := ih (a + 1) (by omega) (by omega); omega

theorem cr_bounds (u : Array String) (a : Nat) (h : a ≤ u.size) : a ≤ Pure.closeRule u a ∧ Pure.closeRule u a ≤ u.size := by
  induction h' : u.size - a generalizing a with
  | zero => rw [cr_end _ _ (by omega)]; omega
  | succ m ih =>
    by_cases hlt : a + 1 < u.size
    · by_cases hp : u[a]! = "*" ∧ u[a + 1]! = "/"
      · rw [cr_close _ _ hlt hp]; omega
      · rw [cr_step _ _ hlt hp]; have := ih (a + 1) (by omega) (by omega); omega
    · rw [cr_end _ _ (by omega)]; omega

theorem qr_bounds (u : Array String) (o s : Nat) (h : s < u.size) : s + 1 ≤ Pure.quoteRule u o s ∧ Pure.quoteRule u o s ≤ u.size := by
  induction hm : u.size - s using Nat.strong_induction_on generalizing s with
  | _ m ih =>
    by_cases hs : u[s]! = u[o]! ∨ u[s]! = "\n"
    · rw [qr_stop _ _ _ h hs]; omega
    · push Not at hs
      rw [qr_step _ _ _ h hs.1 hs.2]
      split_ifs with hb
      · by_cases h2 : s + 2 < u.size
        · have := ih (u.size - (s + 2)) (by omega) (s + 2) h2 rfl; omega
        · rw [qr_end _ _ _ (by omega)]; omega
      · by_cases h2 : s + 1 < u.size
        · have := ih (u.size - (s + 1)) (by omega) (s + 1) h2 rfl; omega
        · rw [qr_end _ _ _ (by omega)]; omega

theorem nr_bounds (u : Array String) (n w : Array Bool) (a : Nat) (h : a ≤ u.size) :
    a ≤ Pure.nameRule u n w a ∧ Pure.nameRule u n w a ≤ u.size := by
  induction hm : u.size - a using Nat.strong_induction_on generalizing a with
  | _ m ih =>
    by_cases hlt : a < u.size
    · by_cases hn : n[a]! = true
      · rw [nr_step _ _ _ _ hlt hn]
        split_ifs with hw
        · simp only [Bool.and_eq_true, decide_eq_true_eq] at hw
          have := ih (u.size - (a + 2)) (by omega) (a + 2) (by omega) rfl; omega
        · have := ih (u.size - (a + 1)) (by omega) (a + 1) (by omega) rfl; omega
      · rw [nr_stop _ _ _ _ hlt hn]; omega
    · rw [nr_end _ _ _ _ (by omega)]; omega

theorem nr_gt (u : Array String) (n w : Array Bool) (a : Nat) (h : a < u.size) (hn : n[a]! = true) :
    a + 1 ≤ Pure.nameRule u n w a := by
  rw [nr_step _ _ _ _ h hn]
  split_ifs with hw
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at hw
    have := nr_bounds u n w (a + 2) (by omega); omega
  · have := nr_bounds u n w (a + 1) (by omega); omega

end CLexProof

namespace CLexProof

theorem pairAt_size {u : Array String} {a : Int} {x y : String} (h : Pure.pairAt u a x y = true) :
    0 ≤ a ∧ a + 2 ≤ u.size := by
  simp [Pure.pairAt, Pure.unitIs] at h
  omega

theorem unitIs_size {u : Array String} {a : Int} {x : String} (h : Pure.unitIs u a x = true) : 0 ≤ a ∧ a < u.size := by
  simp [Pure.unitIs] at h
  omega

theorem off_add (a : Nat) (b : Offset) :
    (@HAdd.hAdd Nat Offset Nat (@instHAdd Nat instAddNat) a b) = (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) a b) := rfl

theorem pl_bounds (u : Array String) (a : Nat) (h : a < u.size) :
    a < a + Pure.punctLength u ↑a ∧ a + Pure.punctLength u ↑a ≤ u.size := by
  unfold Pure.punctLength
  split_ifs with h1 h2 h3 <;> simp_all [Pure.pairAt, Pure.unitIs] <;> omega

theorem endAt_space {u : Array String} {n w : Array Bool} {a : Nat} (h : Pure.spaceAt u ↑a = true) :
    Pure.endAt u n w a = a + 1 := by
  rw [Pure.endAt]; simp [h]

theorem endAt_line {u : Array String} {n w : Array Bool} {a : Nat} (h0 : ¬Pure.spaceAt u ↑a = true)
    (h1 : Pure.pairAt u (↑a) "/" "/" = true) : Pure.endAt u n w a = Pure.lineRule u a := by
  rw [Pure.endAt]; simp [h0, h1]

theorem endAt_block {u : Array String} {n w : Array Bool} {a : Nat} (h0 : ¬Pure.spaceAt u ↑a = true)
    (h1 : ¬Pure.pairAt u (↑a) "/" "/" = true) (h2 : Pure.pairAt u (↑a) "/" "*" = true) :
    Pure.endAt u n w a = Pure.closeRule u (a + 2) := by
  rw [Pure.endAt]; simp [h0, h1, h2]

theorem endAt_quote {u : Array String} {n w : Array Bool} {a : Nat} (h0 : ¬Pure.spaceAt u ↑a = true)
    (h1 : ¬Pure.pairAt u (↑a) "/" "/" = true) (h2 : ¬Pure.pairAt u (↑a) "/" "*" = true)
    (h3 : Pure.unitIs u (↑a) "\"" = true ∨ Pure.unitIs u (↑a) "'" = true) :
    Pure.endAt u n w a = Pure.quoteRule u a (a + 1) := by
  rw [Pure.endAt]; simp only [h0, h1, h2, Bool.false_eq_true, ite_false]
  rw [ite_eq_left (by simpa using h3)]

theorem endAt_name {u : Array String} {n w : Array Bool} {a : Nat} (h0 : ¬Pure.spaceAt u ↑a = true)
    (h1 : ¬Pure.pairAt u (↑a) "/" "/" = true) (h2 : ¬Pure.pairAt u (↑a) "/" "*" = true)
    (h3 : ¬Pure.unitIs u (↑a) "\"" = true) (h4 : ¬Pure.unitIs u (↑a) "'" = true) (h5 : a < u.size) (hn : n[a]! = true) :
    Pure.endAt u n w a = Pure.nameRule u n w
      (if (Pure.pairAt u (↑a) "r" "#" && decide (a + 2 < u.size) && n[a + 2]!) = true then a + 2 else a) := by
  rw [Pure.endAt]; simp [h0, h1, h2, h3, h4, h5, hn, and_assoc]

theorem endAt_punct {u : Array String} {n w : Array Bool} {a : Nat} (h0 : ¬Pure.spaceAt u ↑a = true)
    (h1 : ¬Pure.pairAt u (↑a) "/" "/" = true) (h2 : ¬Pure.pairAt u (↑a) "/" "*" = true)
    (h3 : ¬Pure.unitIs u (↑a) "\"" = true) (h4 : ¬Pure.unitIs u (↑a) "'" = true) (hn : ¬n[a]! = true) :
    Pure.endAt u n w a = a + Pure.punctLength u a := by
  rw [Pure.endAt]; simp [h0, h1, h2, h3, h4, hn]

end CLexProof

set_option hygiene false in
/-- The end a branch of the scan pushes, as a natural `y`: past `at`, within the text, and what endAt says. -/
macro "endfacts" : tactic => `(tactic| first
  | (have hE : (((«at» + 1 : Nat)) : Int) = Pure.endAt units names wides «at» := by rw [endAt_space if_cond]; push_cast; rfl
     have hlo : «at» < «at» + 1 := by omega
     have hhi : «at» + 1 ≤ units.size := by omega)
  | (have hsz := pairAt_size if_cond_1
     have hu : units[«at»]! = "/" := ((pair_iff units «at» "/" "/" (by omega)).1 if_cond_1).1
     have hE : ((a_2 : Nat) : Int) = Pure.endAt units names wides «at» := by rw [endAt_line if_cond if_cond_1, ensures_1_2]
     have h1 := lr_bounds units («at» + 1) (by omega)
     rw [lr_step _ _ h_loop (by rw [hu]; decide)] at ensures_1_2
     have hlo : «at» < a_2 := by omega
     have hhi : a_2 ≤ units.size := by omega)
  | (have hsz := pairAt_size if_cond_2
     have hE : ((a_3 : Nat) : Int) = Pure.endAt units names wides «at» := by rw [endAt_block if_cond if_cond_1 if_cond_2, ensures_1_3]
     have h1 := cr_bounds units («at» + 2) (by omega)
     have hlo : «at» < a_3 := by omega
     have hhi : a_3 ≤ units.size := by omega)
  | (have hE : ((a_5 : Nat) : Int) = Pure.endAt units names wides «at» := by
       rw [endAt_quote if_cond if_cond_1 if_cond_2 (Or.inr if_cond_4), ensures_1_5]
     have h1 : «at» + 1 ≤ Pure.quoteRule units «at» («at» + 1) ∧ Pure.quoteRule units «at» («at» + 1) ≤ units.size := by
       by_cases h2 : «at» + 1 < units.size
       · have := qr_bounds units «at» («at» + 1) h2; omega
       · rw [qr_end _ _ _ (by omega)]; omega
     have hlo : «at» < a_5 := by omega
     have hhi : a_5 ≤ units.size := by omega)
  | (have hE : ((a_4 : Nat) : Int) = Pure.endAt units names wides «at» := by
       rw [endAt_quote if_cond if_cond_1 if_cond_2 (Or.inl if_cond_4), ensures_1_4]
     have h1 : «at» + 1 ≤ Pure.quoteRule units «at» («at» + 1) ∧ Pure.quoteRule units «at» («at» + 1) ≤ units.size := by
       by_cases h2 : «at» + 1 < units.size
       · have := qr_bounds units «at» («at» + 1) h2; omega
       · rw [qr_end _ _ _ (by omega)]; omega
     have hlo : «at» < a_4 := by omega
     have hhi : a_4 ≤ units.size := by omega)
  | (have hE : ((a_6 : Nat) : Int) = Pure.endAt units names wides «at» := by
       rw [endAt_name if_cond if_cond_1 if_cond_2 (by simpa using if_cond_3) if_cond_4 h_loop if_cond_5, ensures_1_6]
     have h1 : «at» + 1 ≤ ((a_6 : Nat) : Int) ∧ ((a_6 : Nat) : Int) ≤ units.size := by
       rw [ensures_1_6]
       split_ifs with hr
       · simp only [Bool.and_eq_true, decide_eq_true_eq] at hr
         have := nr_bounds units names wides («at» + 2) (by omega); omega
       · have := nr_gt units names wides «at» h_loop if_cond_5
         have := nr_bounds units names wides «at» (by omega); omega
     have hlo : «at» < a_6 := by omega
     have hhi : a_6 ≤ units.size := by omega)
  | (have hE : (((«at» + (Pure.punctLength units ↑«at» : Nat) : Nat)) : Int) = Pure.endAt units names wides «at» := by
       rw [endAt_punct if_cond if_cond_1 if_cond_2 (by simpa using if_cond_3) if_cond_4 if_cond_5]
       exact Nat.cast_add _ _
     have h1 := pl_bounds units «at» h_loop
     have hlo : «at» < «at» + Pure.punctLength units ↑«at» := h1.1
     have hhi : «at» + Pure.punctLength units ↑«at» ≤ units.size := h1.2))

prove_correct cSegments by
  velvet_vcgen [cSegments] with expose_names
  all_goals subst_vars
  all_goals try simp only [nc] at *
  all_goals try (first | assumption | omega | (simp; done))
  case ensures_3 =>
    intro hn
    by_contra hne
    have h5 := invariant_5 (by omega)
    have h8 := invariant_8 0 0 (by omega) (by rw [h5.1]; rfl)
    omega
  repeat (case require_1 =>
    first
      | (have := pairAt_size if_cond_2; omega)
      | (split_ifs with hr
         · simp only [Bool.and_eq_true, decide_eq_true_eq] at hr; omega
         · omega))
  all_goals try endfacts
  all_goals first
    | omega
    | (simp only [Array.size_push]; omega)
    | (intro k hk
       rw [Array.size_push] at hk
       rcases Nat.lt_or_ge k starts.size with h1 | h1
       · rw [push_lt _ h1, push_lt _ (by omega)]; exact invariant_7 k h1
       · rw [push_at _ (by omega), push_at _ (by omega)]; omega)
    | (intro k hk
       rw [Array.size_push] at hk
       rcases Nat.lt_or_ge (k + 1) starts.size with h1 | h1
       · rw [push_lt _ h1, push_lt _ (by omega)]; exact invariant_6 k h1
       · have hk0 : k = ends.size - 1 := by omega
         rw [push_at _ (show k + 1 = starts.size by omega), push_lt _ (by omega), hk0]
         exact (invariant_5 (by omega)).2)
    | (intro _
       refine ⟨?_, ?_⟩
       · by_cases h0 : 0 < starts.size
         · rw [push_lt _ h0]; exact (invariant_5 h0).1
         · rw [push_at _ (by omega)]; have := invariant_4 (by omega); simp [this]
       · simp only [Array.size_push, Nat.add_sub_cancel]
         rw [push_at _ rfl])
    | (intro k s hk hs
       rw [Array.size_push] at hk
       rcases Nat.lt_or_ge k starts.size with h1 | h1
       · rw [push_lt _ h1] at hs
         rw [push_lt _ (by omega), push_lt _ (by omega)]
         exact invariant_8 k s h1 hs
       · rw [push_at _ (by omega)] at hs
         have hs' : s = «at» := by exact_mod_cast hs
         subst hs'
         rw [push_at _ (by omega), push_at _ (by omega)]
         exact ⟨h_loop, rfl, hE⟩)

namespace CLexProof

/-- The start of the scan's `k`th segment: 0, then each segment's end. -/
def chain (u : Array String) (n w : Array Bool) : Nat → Nat
  | 0 => 0
  | k + 1 => (Pure.endAt u n w (chain u n w k)).toNat

theorem chain_spec {u : Array String} {n w : Array Bool} {S E : Array Int} {K : Array String}
    (h4 : 0 < u.size → 0 < S.size ∧ S[0]! = 0 ∧ E[E.size - 1]! = ↑u.size)
    (h5 : ∀ k : Nat, k + 1 < S.size → E[k]! = S[k + 1]!)
    (h6 : ∀ k < S.size, S[k]! < E[k]!)
    (h7 : ∀ (k s : Nat), k < S.size → ↑s = S[k]! → s < u.size ∧ K[k]! = Pure.kindAt u n s ∧ E[k]! = Pure.endAt u n w s)
    (hu : 0 < u.size) :
    ∀ k < S.size, S[k]! = ↑(chain u n w k) ∧ K[k]! = Pure.kindAt u n (chain u n w k) ∧
      E[k]! = Pure.endAt u n w (chain u n w k) := by
  intro k hk
  induction k with
  | zero =>
    have h0 := (h4 hu).2.1
    have := h7 0 0 hk (by rw [h0]; rfl)
    exact ⟨by rw [h0]; rfl, this.2⟩
  | succ k ih =>
    obtain ⟨hs, _, he⟩ := ih (by omega)
    have hc := h5 k hk
    have hnn : 0 ≤ Pure.endAt u n w (chain u n w k) := by have := h6 k (by omega); omega
    have hS : S[k + 1]! = ↑(chain u n w (k + 1)) := by
      simp only [chain]; rw [← hc, he, Int.toNat_of_nonneg hnn]
    exact ⟨hS, (h7 (k + 1) _ hk hS.symm).2⟩

theorem toList7 {α : Type} [Inhabited α] (a : Array α) (h : a.size = 7) :
    a.toList = [a[0]!, a[1]!, a[2]!, a[3]!, a[4]!, a[5]!, a[6]!] := by
  rcases a with ⟨l⟩
  simp only [List.size_toArray] at h
  match l, h with
  | [x0, x1, x2, x3, x4, x5, x6], _ => rfl

end CLexProof

attribute [local simp] chain Pure.endAt Pure.kindAt Pure.lineRule Pure.closeRule Pure.quoteRule Pure.nameRule
  Pure.punctLength Pure.spaceAt Pure.pairAt Pure.unitIs Pure.spliceAt

/-- Evaluates the scan's rules on an example's units. -/
macro "ev" : tactic => `(tactic| simp (config := {decide := true}))

prove_correct spotArrowIsOneToken by
  velvet_vcgen [spotArrowIsOneToken] with expose_names
  have hc := chain_spec ensures_4 ensures_5 ensures_6 ensures_7 (by decide)
  have h1 : 1 < a.starts.size := by
    by_contra hlt
    have h0 := ensures_4 (by decide)
    have hsz : a.starts.size = 1 := by omega
    have := (hc 0 (by omega)).2.2
    rw [show a.ends.size - 1 = 0 by omega] at h0
    rw [h0.2.2] at this
    revert this; ev
  rw [(hc 1 h1).2.2]
  ev

prove_correct spotLineCommentEndsBeforeNewline by
  velvet_vcgen [spotLineCommentEndsBeforeNewline] with expose_names
  have hc := chain_spec ensures_4 ensures_5 ensures_6 ensures_7 (by decide)
  rw [(hc 0 (ensures_4 (by decide)).1).2.2]
  ev

prove_correct spotBlockCommentClosesAtFirstClose by
  velvet_vcgen [spotBlockCommentClosesAtFirstClose] with expose_names
  have hc := chain_spec ensures_4 ensures_5 ensures_6 ensures_7 (by decide)
  rw [(hc 0 (ensures_4 (by decide)).1).2.2]
  ev

prove_correct spotEscapedQuoteStaysInString by
  velvet_vcgen [spotEscapedQuoteStaysInString] with expose_names
  have hc := chain_spec ensures_4 ensures_5 ensures_6 ensures_7 (by decide)
  rw [(hc 0 (ensures_4 (by decide)).1).2.2]
  ev

prove_correct spotOpenCharTakesItsNewline by
  velvet_vcgen [spotOpenCharTakesItsNewline] with expose_names
  have hc := chain_spec ensures_4 ensures_5 ensures_6 ensures_7 (by decide)
  rw [(hc 0 (ensures_4 (by decide)).1).2.2]
  ev

prove_correct spotLongestPunctuation by
  velvet_vcgen [spotLongestPunctuation] with expose_names
  have hc := chain_spec ensures_4 ensures_5 ensures_6 ensures_7 (by decide)
  rw [(hc 0 (ensures_4 (by decide)).1).2.2]
  ev

prove_correct spotWideNameCharacterTakesTwoUnits by
  velvet_vcgen [spotWideNameCharacterTakesTwoUnits] with expose_names
  have hc := chain_spec ensures_4 ensures_5 ensures_6 ensures_7 (by decide)
  rw [(hc 0 (ensures_4 (by decide)).1).2.2]
  ev

prove_correct spotRawNameIsOneWord by
  velvet_vcgen [spotRawNameIsOneWord] with expose_names
  have hc := chain_spec ensures_4 ensures_5 ensures_6 ensures_7 (by decide)
  rw [(hc 0 (ensures_4 (by decide)).1).2.2]
  ev

set_option hygiene false in
/-- The mixed text reads as seven segments: past the seventh start the text has ended, and before it it hasn't. -/
macro "seven" : tactic => `(tactic| (
  have hc := chain_spec ensures_4 ensures_5 ensures_6 ensures_7 (by decide)
  have hpos := (ensures_4 (by decide)).1
  have hsz : a.starts.size = 7 := by
    by_contra hne
    rcases Nat.lt_or_ge a.starts.size 7 with hlt | hge
    · have hlast := (ensures_4 (by decide)).2.2
      rw [← ensures_1] at hlast
      have he := (hc (a.starts.size - 1) (by omega)).2.2
      rw [hlast] at he
      generalize hm : a.starts.size = m at he hpos hlt
      interval_cases m <;> (revert he; ev)
    · have h7 := ensures_7 7 (chain _ _ _ 7) (by omega) (hc 7 (by omega)).1.symm
      revert h7; ev))

prove_correct spotMixedTextKinds by
  velvet_vcgen [spotMixedTextKinds] with expose_names
  seven
  rw [toList7 a.kinds (by omega), (hc 0 (by omega)).2.1, (hc 1 (by omega)).2.1, (hc 2 (by omega)).2.1,
    (hc 3 (by omega)).2.1, (hc 4 (by omega)).2.1, (hc 5 (by omega)).2.1, (hc 6 (by omega)).2.1]
  ev

prove_correct spotMixedTextSegments by
  velvet_vcgen [spotMixedTextSegments] with expose_names
  seven
  rw [toList7 a.kinds (by omega), (hc 0 (by omega)).2.1, (hc 1 (by omega)).2.1, (hc 2 (by omega)).2.1,
    (hc 3 (by omega)).2.1, (hc 4 (by omega)).2.1, (hc 5 (by omega)).2.1, (hc 6 (by omega)).2.1,
    (hc 0 (by omega)).1, (hc 1 (by omega)).1, (hc 2 (by omega)).1, (hc 3 (by omega)).1, (hc 4 (by omega)).1,
    (hc 5 (by omega)).1, (hc 6 (by omega)).1, hsz]
  ev

prove_correct spotSpliceLeftOut by
  velvet_vcgen [spotSpliceLeftOut] with expose_names
  have hmem : ∀ k < a.size, a[k]! = 0 ∨ a[k]! = 3 := by
    intro k hk
    obtain ⟨h0, h1, h2⟩ := ensures_1 k hk
    have hlt : a[k]!.toNat < 4 := by simp at h1; omega
    generalize hv : a[k]!.toNat = v at hlt
    have hk' : a[k]! = ↑v := by omega
    rw [hk'] at h2 ⊢
    interval_cases v <;> first | (left; rfl) | (right; rfl) | (exfalso; revert h2; ev)
  obtain ⟨j0, hj0, hv0⟩ := ensures_3 0 (by decide) (by ev)
  obtain ⟨j3, hj3, hv3⟩ := ensures_3 3 (by decide) (by ev)
  have h2 : 1 < a.size := by
    by_contra hle
    have : j0 = j3 := by omega
    subst this
    rw [hv0] at hv3
    revert hv3; decide
  have hord := ensures_2 0 h2
  rcases hmem 0 (by omega) with h | h <;> rcases hmem 1 h2 with h' | h' <;> simp only [h, h'] at hord ⊢ <;> omega

prove_correct spotCrLfSpliceLeftOut by
  velvet_vcgen [spotCrLfSpliceLeftOut] with expose_names
  by_contra hne
  have hpos : 0 < a.size := by simp only [nc] at hne; omega
  obtain ⟨h0, h1, h2⟩ := ensures_1 0 hpos
  have hlt : a[0]!.toNat < 3 := by simp at h1; omega
  generalize hv : a[0]!.toNat = v at hlt
  have hk' : a[0]! = ↑v := by omega
  rw [hk'] at h2
  interval_cases v <;> (revert h2; ev)

prove_correct spotBackslashBeforeSpliceKept by
  velvet_vcgen [spotBackslashBeforeSpliceKept] with expose_names
  have hmem : ∀ k < a.size, a[k]! = 0 := by
    intro k hk
    obtain ⟨h0, h1, h2⟩ := ensures_1 k hk
    have hlt : a[k]!.toNat < 3 := by simp at h1; omega
    generalize hv : a[k]!.toNat = v at hlt
    have hk' : a[k]! = ↑v := by omega
    rw [hk'] at h2 ⊢
    interval_cases v <;> first | rfl | (exfalso; revert h2; ev)
  obtain ⟨j0, hj0, hv0⟩ := ensures_3 0 (by decide) (by ev)
  have : a.size = 1 := by
    by_contra hne
    have h2 : 1 < a.size := by omega
    have hord := ensures_2 0 h2
    rw [hmem 0 (by omega), hmem 1 h2] at hord
    omega
  rw [this]; rfl
