import «install-rules.types»

/-!
Lemmas for the proofs of `install-rules.ts`: one step of `Pure.atLeastFrom`, which the loop in `glibcAtLeast` follows,
and a bound over two floors, which a spot's contract names.
-/

namespace InstallRules

theorem atLeastFrom_end (h n : String) (k : Nat) (hk : h.length + n.length < k) :
    Pure.atLeastFrom h n k = true := by
  rw [Pure.atLeastFrom]
  simp [hk]

theorem atLeastFrom_bad (h n : String) (k : Nat) (hk : k ≤ h.length + n.length)
    (hb : Pure.fieldAt h k < 0 ∨ Pure.fieldAt n k < 0) : Pure.atLeastFrom h n k = false := by
  rw [Pure.atLeastFrom]
  simp only [show ¬ (k > h.length + n.length) by omega, ↓reduceIte]
  simp [hb]

theorem atLeastFrom_diff (h n : String) (k : Nat) (hk : k ≤ h.length + n.length)
    (hg : ¬ (Pure.fieldAt h k < 0 ∨ Pure.fieldAt n k < 0)) (hd : Pure.fieldAt h k ≠ Pure.fieldAt n k) :
    Pure.atLeastFrom h n k = decide (Pure.fieldAt n k < Pure.fieldAt h k) := by
  rw [Pure.atLeastFrom]
  simp only [show ¬ (k > h.length + n.length) by omega, ↓reduceIte]
  simp [hg, hd]

theorem atLeastFrom_same (h n : String) (k : Nat) (hk : k ≤ h.length + n.length)
    (hg : ¬ (Pure.fieldAt h k < 0 ∨ Pure.fieldAt n k < 0)) (he : Pure.fieldAt h k = Pure.fieldAt n k) :
    Pure.atLeastFrom h n k = Pure.atLeastFrom h n (k + 1) := by
  conv_lhs => rw [Pure.atLeastFrom]
  have hn : ¬ Pure.fieldAt n k < 0 := fun hlt => hg (Or.inr hlt)
  simp only [show ¬ (k > h.length + n.length) by omega, ↓reduceIte]
  simp [he, hn]

theorem forall_le_one (P : Nat → Prop) : (∀ j, j ≤ 1 → P j) ↔ P 0 ∧ P 1 := by
  constructor
  · intro h; exact ⟨h 0 (by omega), h 1 (by omega)⟩
  · intro ⟨h0, h1⟩ j hj
    match j, hj with
    | 0, _ => exact h0
    | 1, _ => exact h1

end InstallRules
