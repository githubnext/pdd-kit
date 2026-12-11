import «toolset-rules.types»

/-!
Lemmas for the proofs of `toolset-rules.ts`: one step of `Pure.headerAfter`, `Pure.sectionEnd` and `Pure.lastValue`,
which the three loops of `lookup` follow.
-/

namespace VerusToolsetRules

theorem headerAfter_zero (lines : Array String) (header : String) : Pure.headerAfter lines header 0 = 0 := by
  rw [Pure.headerAfter]; simp

theorem headerAfter_succ (lines : Array String) (header : String) (i : Nat) (hi : i < lines.size) :
    Pure.headerAfter lines header (i + 1) =
      if Pure.headerOf lines[i]! = header then i + 1 else Pure.headerAfter lines header i := by
  conv_lhs => rw [Pure.headerAfter]
  simp [show ¬ (i + 1 > lines.size) by omega]

theorem sectionEnd_step (lines : Array String) (i : Nat) (hi : i < lines.size) (h : Pure.headerOf lines[i]! = "") :
    Pure.sectionEnd lines i = Pure.sectionEnd lines (i + 1) := by
  conv_lhs => rw [Pure.sectionEnd]
  simp [show ¬ (i ≥ lines.size) by omega, h]

theorem sectionEnd_here (lines : Array String) (i : Nat) (hi : i < lines.size) (h : Pure.headerOf lines[i]! ≠ "") :
    Pure.sectionEnd lines i = i := by
  rw [Pure.sectionEnd]
  simp [show ¬ (i ≥ lines.size) by omega, h]

theorem sectionEnd_end (lines : Array String) : Pure.sectionEnd lines lines.size = lines.size := by
  rw [Pure.sectionEnd]; simp

theorem lastValue_empty (lines : Array String) (key : String) (lo : Nat) :
    Pure.lastValue lines key lo lo = { found := false, value := "" } := by
  rw [Pure.lastValue]; simp

theorem lastValue_succ (lines : Array String) (key : String) (lo m : Nat) (hlo : lo ≤ m) (hm : m < lines.size) :
    Pure.lastValue lines key lo (m + 1) =
      if Pure.keyOf lines[m]! = key then { found := true, value := Pure.valueOf lines[m]! } else Pure.lastValue lines key lo m := by
  conv_lhs => rw [Pure.lastValue]
  simp [show ¬ (m + 1 ≤ lo) by omega, show ¬ (m + 1 > lines.size) by omega]

theorem headerAfter_le (lines : Array String) (header : String) (k : Nat) : Pure.headerAfter lines header k ≤ lines.size := by
  induction k with
  | zero => rw [headerAfter_zero]; omega
  | succ n ih =>
    rw [Pure.headerAfter]
    split_ifs <;> simp_all

theorem sectionEnd_le (lines : Array String) (i : Nat) : Pure.sectionEnd lines i ≤ lines.size := by
  rw [Pure.sectionEnd]
  split_ifs with h1 h2
  · omega
  · omega
  · exact sectionEnd_le lines (i + 1)
termination_by lines.size - i
decreasing_by omega

theorem sectionEnd_ge (lines : Array String) (i : Nat) (hi : i ≤ lines.size) : i ≤ Pure.sectionEnd lines i := by
  rw [Pure.sectionEnd]
  split_ifs with h1 h2
  · omega
  · omega
  · have := sectionEnd_ge lines (i + 1) (by omega)
    omega
termination_by lines.size - i
decreasing_by omega

theorem push_get (a : Array String) (x : String) (j : Nat) :
    (a.push x)[j]! = if j < a.size then a[j]! else if j = a.size then x else "" := by
  by_cases h1 : j < a.size
  · simp [h1, Array.getElem_push, show j < a.size + 1 by omega]
  · by_cases h2 : j = a.size
    · subst h2; simp
    · simp [h1, h2, show ¬ j < a.size + 1 by omega]

theorem needName_four (lines : Array String) : Pure.needName lines 4 = Pure.renamedIn lines "rustfmt" := by
  simp [Pure.needName]

theorem needName_five (lines : Array String) : Pure.needName lines 5 = Pure.renamedIn lines "clippy" := by
  simp [Pure.needName]

end VerusToolsetRules
