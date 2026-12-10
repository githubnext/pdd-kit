import «drift-rules.def»

set_option velvet.semantics.termination "total"

namespace DriftRulesProof

theorem push_getElem!_lt {α : Type} [Inhabited α] (a : Array α) (x : α) {k : Nat} (h : k < a.size) :
    (a.push x)[k]! = a[k]! := by
  rw [getElem!_pos (a.push x) k (by simp; omega), getElem!_pos a k h, Array.getElem_push_lt]

theorem push_getElem!_size {α : Type} [Inhabited α] (a : Array α) (x : α) :
    (a.push x)[a.size]! = x := by
  rw [getElem!_pos (a.push x) a.size (by simp), Array.getElem_push_eq]

theorem keptFrom_skip {text : String} {n : Nat} (h : n < text.length)
    (ht : Pure.isTrimmed (JSString.slice text n (n + 1)) = true) : Pure.keptFrom text n = Pure.keptFrom text (n + 1) := by
  rw [Pure.keptFrom]
  simp [h, ht]

theorem keptFrom_stop {text : String} {n : Nat}
    (h : ¬(n < text.length ∧ Pure.isTrimmed (JSString.slice text n (n + 1)) = true)) : Pure.keptFrom text n = n := by
  rw [Pure.keptFrom]
  simp only [h, ite_false]

theorem keptTo_skip {text : String} {n : Nat} (h : n > 0)
    (ht : Pure.isTrimmed (JSString.slice text (n - 1) n) = true) : Pure.keptTo text n = Pure.keptTo text (n - 1) := by
  rw [Pure.keptTo]
  simp [h, ht]

theorem keptTo_stop {text : String} {n : Nat}
    (h : ¬(n > 0 ∧ Pure.isTrimmed (JSString.slice text (n - 1) n) = true)) : Pure.keptTo text n = n := by
  rw [Pure.keptTo]
  simp only [h, ite_false]

/-- Evaluates trim and the marker rule on concrete text: each step of `keptFrom` and `keptTo` is decided on the character it reads. -/
macro "trim_eval" : tactic => `(tactic| simp (config := { decide := true }) only [Pure.isMarked, Pure.markedText, Pure.beginsWith,
  Pure.trimmed, keptFrom_skip, keptFrom_stop, keptTo_skip, keptTo_stop])

end DriftRulesProof

open DriftRulesProof

prove_correct isTrimmed by
  velvet_vcgen [isTrimmed]

prove_correct keptFrom by
  velvet_vcgen [keptFrom]

prove_correct keptTo by
  velvet_vcgen [keptTo]

prove_correct trimmed by
  velvet_vcgen [trimmed]

prove_correct beginsWith by
  velvet_vcgen [beginsWith]

prove_correct isMarked by
  velvet_vcgen [isMarked]

prove_correct markedText by
  velvet_vcgen [markedText]

prove_correct markedTexts by
  velvet_vcgen [markedTexts, isMarked, markedText] with (expose_names; try finish)
  -- A line marked earlier keeps its text's index after the push, and the line just read has its text pushed last.
  intro j hj hm
  by_cases hji : j < i
  · obtain ⟨k, hk, hk'⟩ := invariant_2 j hji hm
    exact ⟨k, by simp; omega, by rw [push_getElem!_lt _ _ hk]; exact hk'⟩
  · have e : j = i := by omega
    subst e
    exact ⟨texts.size, by simp, by rw [push_getElem!_size]⟩

prove_correct reasonOf by
  velvet_vcgen [reasonOf] with (expose_names; try finish [Pure.reasonOf])

prove_correct driftedNames by
  velvet_vcgen [driftedNames] with (expose_names; try finish)
  -- A file found drifted earlier keeps its name's index after the push, and the file just read has its name pushed last.
  intro j hj hd
  by_cases hji : j < i
  · obtain ⟨k, hk, hk'⟩ := invariant_2 j hji hd
    exact ⟨k, by simp; omega, by rw [push_getElem!_lt _ _ hk]; exact hk'⟩
  · have e : j = i := by omega
    subst e
    exact ⟨names.size, by simp, by rw [push_getElem!_size]⟩


prove_correct spotTrimmedCharacters by
  velvet_vcgen [spotTrimmedCharacters]
  decide

prove_correct spotKeptCharacters by
  velvet_vcgen [spotKeptCharacters]
  decide

prove_correct spotTrimmedLine by
  velvet_vcgen [spotTrimmedLine]
  simp only [Pure.spotTrimmedLine]
  trim_eval

prove_correct spotTrimmedBlank by
  velvet_vcgen [spotTrimmedBlank]
  simp only [Pure.spotTrimmedBlank]
  trim_eval

prove_correct spotErrorsJoined by
  velvet_vcgen [spotErrorsJoined]
  decide

prove_correct spotReasonFallback by
  velvet_vcgen [spotReasonFallback]
  decide

abbrev warningLines : Array String := #["note: fine", "  WARNING:   === on objects  ", "\uFEFFWARNING:x"]

prove_correct spotWarningsReported by
  velvet_vcgen [spotWarningsReported] with (expose_names)
  all_goals (change ∀ i < warningLines.size, Pure.isMarked warningLines[i]! "WARNING:" = true → _ at ensures_1)
  all_goals (change ∀ k < a.size, ∃ i < warningLines.size, Pure.isMarked warningLines[i]! "WARNING:" = true ∧ _ at ensures_2)
  -- The indented line's text and the line after the byte order mark's text are both reported.
  · obtain ⟨k, hk, he⟩ := ensures_1 1 (by decide) (by show Pure.isMarked "  WARNING:   === on objects  " "WARNING:" = true; trim_eval)
    exact ⟨k, hk, he.trans (by show Pure.markedText "  WARNING:   === on objects  " "WARNING:" = "=== on objects"; trim_eval)⟩
  · obtain ⟨k, hk, he⟩ := ensures_1 2 (by decide) (by show Pure.isMarked "\uFEFFWARNING:x" "WARNING:" = true; trim_eval)
    exact ⟨k, hk, he.trans (by show Pure.markedText "\uFEFFWARNING:x" "WARNING:" = "x"; trim_eval)⟩
  -- Anything reported is one of those two texts: the first line isn't a warning.
  · intro k hk
    obtain ⟨i, hi, hm, he⟩ := ensures_2 k hk
    have hi3 : i < 3 := by simpa using hi
    obtain rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    · have : Pure.isMarked "note: fine" "WARNING:" = false := by trim_eval
      exact absurd hm (by rw [show warningLines[0]! = "note: fine" from rfl, this]; decide)
    · left
      rw [he]
      show Pure.markedText "  WARNING:   === on objects  " "WARNING:" = "=== on objects"
      trim_eval
    · right
      rw [he]
      show Pure.markedText "\uFEFFWARNING:x" "WARNING:" = "x"
      trim_eval

abbrev notWarningLines : Array String := #["warning: lower case", "a WARNING: later", "WARNING"]

prove_correct spotNotWarnings by
  velvet_vcgen [spotNotWarnings] with (expose_names)
  change a.size = 0 ↔ ∀ i < notWarningLines.size, ¬Pure.isMarked notWarningLines[i]! "WARNING:" = true at ensures_3
  -- None of the three lines begins with WARNING: once trimmed.
  refine ensures_3.mpr fun i hi => ?_
  have hi3 : i < 3 := by simpa using hi
  obtain rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  · show ¬Pure.isMarked "warning: lower case" "WARNING:" = true
    trim_eval
  · show ¬Pure.isMarked "a WARNING: later" "WARNING:" = true
    trim_eval
  · show ¬Pure.isMarked "WARNING" "WARNING:" = true
    trim_eval

prove_correct spotEmptyWarning by
  velvet_vcgen [spotEmptyWarning] with (expose_names)
  obtain ⟨k, hk, he⟩ := ensures_1 0 (by decide) (by show Pure.isMarked "WARNING:   " "WARNING:" = true; trim_eval)
  exact ⟨k, hk, he.trans (by show Pure.markedText "WARNING:   " "WARNING:" = ""; trim_eval)⟩

prove_correct spotDrifted by
  velvet_vcgen [spotDrifted] with (expose_names)
  -- The file the project lacks, and the file it holds with a space more.
  · exact ensures_1 0 (by decide) (Or.inl (by decide))
  · exact ensures_1 1 (by decide) (Or.inr (by decide))

prove_correct spotNotDrifted by
  velvet_vcgen [spotNotDrifted] with (expose_names)
  -- A name reported would be a file that drifted, and neither did.
  rcases Nat.eq_zero_or_pos a.size with h | h
  · exact h
  · exfalso
    obtain ⟨i, hi, hd, _⟩ := ensures_2 0 h
    have hi2 : i < 2 := by simpa using hi
    obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
    · revert hd; decide
    · revert hd; decide
