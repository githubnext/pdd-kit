import «mount-rules.types»

/-!
Lemmas for the proofs of `mount-rules.ts`: `Pure.optionAt` as the clause its contract states.
-/

namespace MountRules

/-- `Pure.optionAt` is the clause its contract states. -/
theorem optionAt_iff (o i : String) (a : Nat) : Pure.optionAt o i a = true ↔ (a + i.length ≤ o.length ∧ JSString.slice o a (a + i.length) = i ∧ (a = 0 ∨ Pure.isOptionSeparator (JSString.slice o (a - 1) a) = true) ∧ (a + i.length = o.length ∨ Pure.isOptionSeparator (JSString.slice o (a + i.length) (a + i.length + 1)) = true)) := by
  simp [Pure.optionAt]

end MountRules
