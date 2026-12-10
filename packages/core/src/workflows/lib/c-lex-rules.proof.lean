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
  simp only [show ¬ a + 1 ≥ u.size by omega, if_false, (pair_iff u a "*" "/" h).2 hp, if_true]

theorem cr_step (u : Array String) (a : Nat) (h : a + 1 < u.size) (hp : ¬(u[a]! = "*" ∧ u[a + 1]! = "/")) :
    Pure.closeRule u a = Pure.closeRule u (a + 1) := by
  rw [Pure.closeRule]
  have : ¬ Pure.pairAt u (↑a) "*" "/" = true := fun h' => hp ((pair_iff u a "*" "/" h).1 h')
  simp only [show ¬ a + 1 ≥ u.size by omega, if_false]
  rw [if_neg this]

theorem qr_end (u : Array String) (o s : Nat) (h : u.size ≤ s) : Pure.quoteRule u o s = u.size := by
  rw [Pure.quoteRule]; simp [show s ≥ u.size by omega]

theorem qr_stop (u : Array String) (o s : Nat) (h : s < u.size) (hs : u[s]! = u[o]! ∨ u[s]! = "\n") :
    Pure.quoteRule u o s = s + 1 := by
  rw [Pure.quoteRule]; simp [show ¬ s ≥ u.size by omega, hs]

theorem qr_step (u : Array String) (o s : Nat) (h : s < u.size) (h1 : ¬u[s]! = u[o]!) (h2 : ¬u[s]! = "\n") :
    Pure.quoteRule u o s = Pure.quoteRule u o (s + if u[s]! = "\\" then 2 else 1) := by
  rw [Pure.quoteRule]
  simp only [show ¬ s ≥ u.size by omega, if_false]
  rw [if_neg (by simp [h1, h2])]
  split_ifs <;> rfl

theorem nr_end (u : Array String) (n w : Array Bool) (a : Nat) (h : u.size ≤ a) : Pure.nameRule u n w a = a := by
  rw [Pure.nameRule]; simp [show a ≥ u.size by omega]

theorem nr_stop (u : Array String) (n w : Array Bool) (a : Nat) (h : a < u.size) (hn : ¬n[a]! = true) :
    Pure.nameRule u n w a = a := by
  rw [Pure.nameRule]; simp [show ¬ a ≥ u.size by omega, hn]

theorem nr_step (u : Array String) (n w : Array Bool) (a : Nat) (h : a < u.size) (hn : n[a]! = true) :
    Pure.nameRule u n w a = Pure.nameRule u n w (a + if (w[a]! && decide (a + 1 < u.size)) = true then 2 else 1) := by
  rw [Pure.nameRule]
  simp only [show ¬ a ≥ u.size by omega, if_false, hn, not_true, Bool.and_eq_true, decide_eq_true_eq]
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
  all_goals try (first | assumption | omega | (simp; done))
  · rw [← invariant_3, cr_step _ _ h_loop.1 (by simp only [not_and_or]; simpa using h_loop.2)]

prove_correct quoteEnd by
  velvet_vcgen [quoteEnd] with expose_names
  all_goals try (first | assumption | omega | (simp; done))
  · rw [← invariant_2]
    split_ifs with hlt
    · have hs : units[scan]! = units[«at»]! ∨ units[scan]! = "\n" := by
        by_contra hc
        push_neg at hc
        exact h_done_with (by simp only [Bool.and_eq_true, decide_eq_true_eq]; exact ⟨⟨hlt, hc.1⟩, hc.2⟩)
      rw [qr_stop _ _ _ hlt hs]; push_cast; rfl
    · rw [qr_end _ _ _ (by omega)]
  all_goals try simp only [Bool.and_eq_true, decide_eq_true_eq] at h_loop
  all_goals try (first | assumption | omega | (simp; done))
  · split_ifs <;> omega
  · rw [← invariant_2, qr_step _ _ _ h_loop.1.1 h_loop.1.2 h_loop.2]
  all_goals try simpa using h_loop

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
  all_goals try (first | assumption | omega | (simp; done))
  · split_ifs <;> omega
  · split_ifs with h
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at h; omega
    · omega
  · rw [← invariant_3, nr_step _ _ _ _ h_loop.1 h_loop.2]
  all_goals try simpa using h_loop

prove_correct spliceOffsets by
  velvet_vcgen [spliceOffsets] with expose_names
  all_goals subst_vars
  all_goals try simp only [nc] at *
  all_goals try simp only [Bool.not_eq_true', Bool.not_eq_eq_eq_not, Bool.not_true] at if_cond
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
