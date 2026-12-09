import «unit-rules.types»

/-!
Lemmas for the proofs of `unit-rules.ts`.
-/

namespace UnitRules

theorem moduleWordsPrefix_zero (name : String) : Pure.moduleWordsPrefix name 0 = "" := by
  rw [Pure.moduleWordsPrefix]; simp

theorem moduleWordsPrefix_succ (name : String) (n : Nat) :
    Pure.moduleWordsPrefix name (n + 1) =
      if Pure.isModuleChar (JSString.slice name n (n + 1)) = false then Pure.moduleWordsPrefix name n
      else Pure.moduleWordsPrefix name n ++
        (if n = 0 ∨ Pure.isModuleChar (JSString.slice name ((n : Int) - 1) n) = false
          then Pure.capitalOf (JSString.slice name n (n + 1)) else JSString.slice name n (n + 1)) := by
  rw [Pure.moduleWordsPrefix]
  have h2 : (n : Int) + 1 - 2 = (n : Int) - 1 := by omega
  have h3 : ((n + 1 : Nat) : Int) = (n : Int) + 1 := by omega
  simp only [Nat.add_one_ne_zero, ↓reduceIte, h3]
  by_cases hc : Pure.isModuleChar (JSString.slice name n (n + 1)) = true
  · simp [hc, h2]
  · simp [hc]

/-- Two indices that are each the first place `P` holds, or `n` when it holds nowhere before `n`, are the same index. -/
theorem first_index_unique (P : Nat → Prop) (n k₁ k₂ : Nat) (h₁ : k₁ ≤ n) (h₂ : k₂ ≤ n)
    (c₁ : k₁ = n ∨ P k₁) (c₂ : k₂ = n ∨ P k₂) (a₁ : ∀ j < k₁, ¬ P j) (a₂ : ∀ j < k₂, ¬ P j) : k₁ = k₂ := by
  rcases Nat.lt_trichotomy k₁ k₂ with h | h | h
  · exfalso
    rcases c₁ with c | c
    · omega
    · exact a₂ k₁ h c
  · exact h
  · exfalso
    rcases c₂ with c | c
    · omega
    · exact a₁ k₂ h c

end UnitRules
