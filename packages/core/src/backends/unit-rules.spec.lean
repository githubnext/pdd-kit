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

/-- How many UTF-16 code units a character takes: one up to U+FFFF, two past it. -/
def codeUnits (c : Char) : Int := if c.val ≤ 0xFFFF then 1 else 2

theorem slice_prev (t : String) (n : Nat) :
    JSString.slice t (↑(n + 1) - 1) (↑(n + 1)) = String.ofList (t.toList[n]?.toList) := by
  have h : ((↑(n + 1) : Int) - 1) = ↑n := by omega
  rw [h]
  simp only [JSString.slice]
  have h2 : ((↑(n + 1) : Int).toNat - (n : Int).toNat) = 1 := by omega
  rw [h2, List.take_one, List.head?_drop]
  simp

theorem unitWidth_char (c : Char) : Pure.unitWidth (String.ofList [c]) = codeUnits c := by
  have h : (String.ofList [c] > "\uFFFF") ↔ ¬ c.val ≤ 0xFFFF := by
    show "\uFFFF" < String.ofList [c] ↔ _
    rw [String.lt_iff]
    simp [List.cons_lt_cons_iff, Char.lt_def]
  unfold Pure.unitWidth codeUnits
  by_cases hc : c.val ≤ 0xFFFF
  · have : ¬ (String.ofList [c] > "\uFFFF") := by rw [h]; exact not_not.mpr hc
    simp only [this, hc, ite_false, ite_true]
  · have : (String.ofList [c] > "\uFFFF") := by rw [h]; exact hc
    simp only [this, hc, ite_false, ite_true]

/-- `widthOf` counts each character's UTF-16 code units, as JavaScript's `length` counts a string. -/
theorem widthOf_eq (t : String) (n : Nat) (h : n ≤ t.length) :
    Pure.widthOf t n = ((t.toList.take n).map codeUnits).sum := by
  induction n with
  | zero => simp [Pure.widthOf]
  | succ n ih =>
    rw [Pure.widthOf]
    simp only [Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    have hlt : n < t.toList.length := by rw [String.length_toList]; omega
    rw [ih (by omega), slice_prev, List.getElem?_eq_getElem hlt]
    simp only [Option.toList_some, unitWidth_char]
    rw [List.take_add_one, List.getElem?_eq_getElem hlt, List.map_append, List.sum_append]
    simp

end UnitRules
