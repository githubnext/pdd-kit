import «shell-words.def»
import «shell-words.spec»

set_option velvet.semantics.termination "total"

open ShellWords

prove_correct readShFrom by
  velvet_vcgen [readShFrom] with finish

prove_correct readShWord by
  velvet_vcgen [readShWord] with finish

prove_correct readShPathLine by
  velvet_vcgen [readShPathLine] with finish

prove_correct isPowershellQuote by
  velvet_vcgen [isPowershellQuote] with finish

prove_correct readPowershellFrom by
  velvet_vcgen [readPowershellFrom] with finish

prove_correct readPowershellExpression by
  velvet_vcgen [readPowershellExpression] with finish

prove_correct readPowershellPathLine by
  velvet_vcgen [readPowershellPathLine] with finish

prove_correct shQuotedPrefix by
  velvet_vcgen [shQuotedPrefix] with finish

prove_correct powershellQuotedPrefix by
  velvet_vcgen [powershellQuotedPrefix] with finish

prove_correct shPathPrefix by
  velvet_vcgen [shPathPrefix] with finish

prove_correct powershellPathPrefix by
  velvet_vcgen [powershellPathPrefix] with finish

prove_correct shQuote by
  velvet_vcgen [shQuote] with (expose_names; try finish)
  · rw [shQuotedPrefix_zero, String.append_empty]
  · intro p
    have hi : i = text.length := by omega
    rw [invariant_2, hi, readShWord_quote]
    simp
  · rw [invariant_2, shQuotedPrefix_succ]; simp only [if_cond, ↓reduceIte, String.append_assoc]
  · rw [invariant_2, shQuotedPrefix_succ]; simp only [if_cond, ↓reduceIte, String.append_assoc]

prove_correct powershellQuote by
  velvet_vcgen [powershellQuote] with (expose_names; try finish)
  · rw [powershellQuotedPrefix_zero, String.append_empty]
  · intro s p
    have hi : i = text.length := by omega
    rw [invariant_2, hi, readPowershellExpression_quote]
    simp
  · rw [invariant_2, powershellQuotedPrefix_succ, ← ensures_1]
    simp only [if_cond, ↓reduceIte, String.append_assoc]
  · rw [invariant_2, powershellQuotedPrefix_succ, ← ensures_1]
    simp only [if_cond, Bool.false_eq_true, ↓reduceIte, String.append_assoc]

prove_correct shPathLine by
  velvet_vcgen [shPathLine] with (expose_names; try finish)
  · rw [shPathPrefix_zero]
  · intro p
    have hk : k = folders.size := by omega
    rw [invariant_2, hk, readShPathLine_line folders p require_1]
    simp
  · rw [invariant_2, ensures_2, shPathPrefix_succ]
    have : k + 1 > 1 := by omega
    simp only [this, ↓reduceIte, String.append_assoc]
  · rw [invariant_2, ensures_2, shPathPrefix_succ]
    have : ¬ (k + 1 > 1) := by omega
    simp only [this, ↓reduceIte, String.append_assoc, String.empty_append]

prove_correct powershellPathLine by
  velvet_vcgen [powershellPathLine] with (expose_names; try finish)
  · rw [powershellPathPrefix_zero]
  · intro s p
    have hk : k = folders.size := by omega
    rw [invariant_2, hk, readPowershellPathLine_line folders s p require_1]
    simp
  · rw [invariant_2, ensures_2, powershellPathPrefix_succ]
    have e : "'" ++ " + [IO.Path]::PathSeparator + " = "' + [IO.Path]::PathSeparator + " := by decide
    simp only [String.append_assoc, e]

prove_correct spotShQuoteApostrophe by
  velvet_vcgen [spotShQuoteApostrophe] with (expose_names; try finish)
  subst ensures_2
  apply String.ext
  simp only [String.toList_append, shQuotedPrefix_full]
  decide

prove_correct spotShQuoteEmpty by
  velvet_vcgen [spotShQuoteEmpty] with (expose_names; try finish)
  subst ensures_2
  apply String.ext
  simp only [String.toList_append, shQuotedPrefix_full]
  decide

prove_correct spotPowershellQuoteSmartQuote by
  velvet_vcgen [spotPowershellQuoteSmartQuote] with (expose_names; try finish)
  subst ensures_2
  apply String.ext
  simp only [String.toList_append, powershellQuotedPrefix_full]
  decide

prove_correct spotShPathLineOrder by
  velvet_vcgen [spotShPathLineOrder] with (expose_names; try finish)
  rw [ensures_1_1, (ensures_1 "/usr/bin").2]
  decide

prove_correct spotPowershellPathLineOrder by
  velvet_vcgen [spotPowershellPathLineOrder] with (expose_names; try finish)
  rw [ensures_1_1, (ensures_1 ";" "C:/Windows").2]
  decide

prove_correct spotShReaderRefusesSpace by
  velvet_vcgen [spotShReaderRefusesSpace] with (expose_names; try finish)
  rw [Pure.spotShReaderRefusesSpace, Pure.readShWord, readShFrom_eq]
  simp (config := { decide := true }) [shRun]

prove_correct spotShReaderPath by
  velvet_vcgen [spotShReaderPath] with (expose_names; try finish)
  rw [Pure.spotShReaderPath, Pure.readShWord, readShFrom_eq]
  simp (config := { decide := true }) [shRun]
