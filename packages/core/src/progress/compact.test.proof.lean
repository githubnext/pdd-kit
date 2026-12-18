import «compact.test.def»
import Mathlib.Tactic.IntervalCases

set_option velvet.semantics.termination "total"

/-! The compact line's proof tests, each from the contracts alone: compact.ts's drawing and label, and the contracts of
the rules they name. The lemmas below read those contracts at the values the tests use. -/

theorem p40 : pitchFor 40 = 4 := by have := pitchFor_spec 40; omega
theorem p24 : pitchFor 24 = 2 := by have := pitchFor_spec 24; omega
theorem p20 : pitchFor 20 = 2 := by have := pitchFor_spec 20; omega

theorem md (a : Bool) : lineMarkOf "done" a = (if a then "x" else "✓") := (lineMarkOf_spec "done" a).1 rfl
theorem mn (a : Bool) : lineMarkOf "now" a = (if a then "*" else "●") := (lineMarkOf_spec "now" a).2.1 rfl
theorem mtd (a : Bool) : lineMarkOf "to-do" a = (if a then "o" else "○") := (lineMarkOf_spec "to-do" a).2.2.1 rfl
theorem ms (a : Bool) : lineMarkOf "stopped" a = (if a then "!" else "✗") := (lineMarkOf_spec "stopped" a).2.2.2.1 rfl
theorem lg (r a : Bool) : lineGlyph r a = (if r then if a then "=" else "━" else if a then "-" else "┄") := (lineGlyph_spec r a).1
theorem hg (a : Bool) : hookGlyph a = (if a then "<-x" else "↩×") := (hookGlyph_spec a).1

theorem isNow : isRunAt "now" = true := (isRunAt_spec "now").mpr (Or.inl rfl)

set_option hygiene false in
macro "ix" h:ident : tactic => `(tactic| simp only [Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, mul_zero, mul_one, add_zero,
  zero_add, Int.reduceMul, Int.reduceAdd, Int.reduceSub] at $h:ident)

set_option hygiene false in
macro "lit" : tactic => `(tactic| simp only [statusAt_spec, countAt_spec, stringAt_spec, flagAt_spec, hookRowAt_spec,
  md, mn, mtd, ms, lg, hg, lineRun_spec, p40, p24, p20, List.size_toArray, List.length_cons, List.length_nil, Nat.cast_ofNat,
  Int.reduceToNat, Int.reduceLE, Int.reduceLT, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, Nat.reduceAdd,
  ge_iff_le, le_refl, true_and, and_true, and_self, ↓reduceIte, List.getElem!_toArray, List.getElem!_cons_zero, List.getElem!_cons_succ])


theorem t57 : tensOf 57 = 5 := by have := tensOf_spec 57 (by decide) (by decide); omega
theorem t42 : tensOf 42 = 4 := by have := tensOf_spec 42 (by decide) (by decide); omega
theorem t99 : tensOf 99 = 9 := by have := tensOf_spec 99 (by decide) (by decide); omega
theorem dig0 : digitsOf 0 = "0" := by rw [(digitsOf_spec 0).1 (by decide) (by decide), digitChar_spec]; decide
theorem dig1 : digitsOf 1 = "1" := by rw [(digitsOf_spec 1).1 (by decide) (by decide), digitChar_spec]; decide
theorem dig99 : digitsOf 99 = "99" := by rw [(digitsOf_spec 99).2 (by decide) (by decide), t99, digitChar_spec, digitChar_spec]; decide

set_option hygiene false in
macro "plain_ok" : tactic => `(tactic| (simp only [plainChar_spec]; decide))

set_option hygiene false in
macro "words_ok" : tactic => `(tactic| (simp only [plainChar_spec]; decide))

set_option hygiene false in
macro "counts_ok" : tactic => `(tactic| (refine ⟨?_, by decide⟩; intro k hk; interval_cases k <;>
  simp only [List.getElem!_toArray, List.getElem!_cons_zero, List.getElem!_cons_succ, dig0, dig1, dig99] <;> decide))

theorem join1 (a : String) : joinAll #[a] = a := by
  have := (joinAll_spec #[a]).2.1 rfl; simpa using this
theorem join2 (a b : String) : joinAll #[a, b] = a ++ ", " ++ b := by
  have h := (joinAll_spec #[a, b]).2.2 (by simp)
  have e : (#[a, b].extract 0 (#[a, b].size - 1)) = #[a] := by simp
  rw [h, e, join1]; simp
theorem words1 (a : String) : wordsIn #[a] = " (" ++ a ++ ")" := by rw [wordsIn_spec, join1]; simp
theorem words2 (a b : String) : wordsIn #[a, b] = " (" ++ (a ++ ", " ++ b) ++ ")" := by rw [wordsIn_spec, join2]; simp

theorem lab30 : (labelFor "reviewers" #["now", "try 2 of 5"] 30 false).tail = " (now, try 2 of 5)" := by
  have h := labelFor_spec "reviewers" #["now", "try 2 of 5"] 30 false (by decide) (by plain_ok) (by plain_ok)
  have l : ("reviewers" : String).length = 9 := by decide
  have l1 : (" (" ++ "now" ++ ")" : String).length = 6 := by decide
  have l2 : (" (" ++ ("now" ++ ", " ++ "try 2 of 5") ++ ")" : String).length = 18 := by decide
  obtain ⟨m, hm, ht, hor⟩ := h.2.2.2 (by rw [l]; decide)
  have hs : (#["now", "try 2 of 5"] : Array String).size = 2 := rfl
  rw [hs] at hm hor
  interval_cases m
  · rw [show (#["now", "try 2 of 5"] : Array String).extract 0 (0 + 1) = #["now"] from by decide, words1, l, l1] at hor; omega
  · rw [show (#["now", "try 2 of 5"] : Array String).extract 0 (1 + 1) = #["now", "try 2 of 5"] from by decide, words2, l, l2] at hor; omega
  · rw [ht, show (#["now", "try 2 of 5"] : Array String).extract 0 2 = #["now", "try 2 of 5"] from by decide, words2]; decide

theorem lab18 : (labelFor "reviewers" #["now", "try 2 of 5"] 18 false).tail = " (now)" := by
  have h := labelFor_spec "reviewers" #["now", "try 2 of 5"] 18 false (by decide) (by plain_ok) (by plain_ok)
  have l : ("reviewers" : String).length = 9 := by decide
  have l1 : (" (" ++ "now" ++ ")" : String).length = 6 := by decide
  have l2 : (" (" ++ ("now" ++ ", " ++ "try 2 of 5") ++ ")" : String).length = 18 := by decide
  have hh := h.2.1 (by rw [l]; decide)
  have hf := h.1
  obtain ⟨m, hm, ht, hor⟩ := h.2.2.2 (by rw [l]; decide)
  have hs : (#["now", "try 2 of 5"] : Array String).size = 2 := rfl
  rw [hs] at hm hor
  interval_cases m
  · rw [show (#["now", "try 2 of 5"] : Array String).extract 0 (0 + 1) = #["now"] from by decide, words1, l, l1] at hor; omega
  · rw [ht, show (#["now", "try 2 of 5"] : Array String).extract 0 1 = #["now"] from by decide, words1]; decide
  · rw [hh, ht, show (#["now", "try 2 of 5"] : Array String).extract 0 2 = #["now", "try 2 of 5"] from by decide, words2, l, l2] at hf; omega

theorem labIntent : (labelFor "intent" #["now"] 12 false).tail = " (now)" := by
  have h := labelFor_spec "intent" #["now"] 12 false (by decide) (by plain_ok) (by plain_ok)
  have l : ("intent" : String).length = 6 := by decide
  have l1 : (" (" ++ "now" ++ ")" : String).length = 6 := by decide
  obtain ⟨m, hm, ht, hor⟩ := h.2.2.2 (by rw [l]; decide)
  have hs : (#["now"] : Array String).size = 1 := rfl
  rw [hs] at hm hor
  interval_cases m
  · rw [show (#["now"] : Array String).extract 0 (0 + 1) = #["now"] from by decide, words1, l, l1] at hor; omega
  · rw [ht, show (#["now"] : Array String).extract 0 1 = #["now"] from by decide, words1]; decide

theorem labIntent38 : (labelFor "intent" #["now"] 38 false).tail = " (now)" := by
  have h := labelFor_spec "intent" #["now"] 38 false (by decide) (by plain_ok) (by plain_ok)
  have l : ("intent" : String).length = 6 := by decide
  have l1 : (" (" ++ "now" ++ ")" : String).length = 6 := by decide
  obtain ⟨m, hm, ht, hor⟩ := h.2.2.2 (by rw [l]; decide)
  have hs : (#["now"] : Array String).size = 1 := rfl
  rw [hs] at hm hor
  interval_cases m
  · rw [show (#["now"] : Array String).extract 0 (0 + 1) = #["now"] from by decide, words1, l, l1] at hor; omega
  · rw [ht, show (#["now"] : Array String).extract 0 1 = #["now"] from by decide, words1]; decide

theorem labCut : (labelFor "security" #["stopped"] 6 false).head = "secur…" := by
  have h := labelFor_spec "security" #["stopped"] 6 false (by decide) (by plain_ok) (by plain_ok)
  have l : ("security" : String).length = 8 := by decide
  rw [(h.2.2.1 (by rw [l]; decide)).2, (cutMark_spec false).1]; decide

theorem labShip : (labelFor "ship" #["done"] 10 false).head = "ship" := by
  have h := labelFor_spec "ship" #["done"] 10 false (by decide) (by plain_ok) (by plain_ok)
  exact h.2.1 (by decide)

theorem msn2 : milestoneShortName 2 = "reviewers" := by rw [milestoneShortName_spec]; decide
theorem msn6 : milestoneShortName 6 = "security" := by rw [milestoneShortName_spec]; decide
theorem msn7 : milestoneShortName 7 = "ship" := by rw [milestoneShortName_spec]; decide
theorem stage2 : stageOf 2 = 0 := by rw [stageOf_spec]; decide

theorem pickA2 : pickWords #[#["done"], #["done", "redone ×1"], #["now", "try 2 of 5"], #["to do"], #["to do"], #["to do"], #["to do"], #["to do"]] 2 = #["now", "try 2 of 5"] := by
  rw [pickWords_spec _ 2 (by decide) (by decide) (by decide)]; decide
theorem pickS6 : pickWords #[#["done"], #["done"], #["done"], #["done"], #["done"], #["done"], #["stopped"], #["to do"]] 6 = #["stopped"] := by
  rw [pickWords_spec _ 6 (by decide) (by decide) (by decide)]; decide
theorem pickD7 : pickWords #[#["done"], #["done"], #["done"], #["done"], #["done"], #["done"], #["done"], #["done"]] 7 = #["done"] := by
  rw [pickWords_spec _ 7 (by decide) (by decide) (by decide)]; decide

theorem ship20 : (stagesShown 2 20 0).ship = false := by
  have h := stagesShown_spec 2 20 0 (by decide) (by decide)
  have hp := (h.2.2.2.2.2.2.2.2.1 rfl).mpr (by decide)
  have hs := h.2.2.2.2.2.2.2.2.2.2 (by decide)
  cases e : (stagesShown 2 20 0).ship
  · rfl
  · rw [e] at hs; have := hs.mp rfl; simp [hp] at this
theorem ship40 : (stagesShown 4 40 0).ship = true := by
  have h := stagesShown_spec 4 40 0 (by decide) (by decide)
  exact (h.2.2.2.2.2.2.2.2.2.2 (by decide)).mpr ⟨by decide, Or.inr (by decide)⟩

theorem rI : runStation #["now", "to-do", "to-do", "to-do", "to-do", "to-do", "to-do", "to-do"] = 0 := by
  have h := runStation_spec #["now", "to-do", "to-do", "to-do", "to-do", "to-do", "to-do", "to-do"]
  obtain ⟨⟨h0, -⟩, h3, -, -⟩ := h
  obtain ⟨hlt, hnow, hbef⟩ := h3 ⟨0, by decide, by decide⟩
  have hle : runStation #["now", "to-do", "to-do", "to-do", "to-do", "to-do", "to-do", "to-do"] ≤ 0 := by
    by_contra hc; exact absurd (hbef 0 (by omega)) (by decide)
  omega
theorem msn0 : milestoneShortName 0 = "intent" := by rw [milestoneShortName_spec]; decide
theorem pickI0 : pickWords #[#["now"], #["to do"], #["to do"], #["to do"], #["to do"], #["to do"], #["to do"], #["to do"]] 0 = #["now"] := by
  rw [pickWords_spec _ 0 (by decide) (by decide) (by decide)]; decide

theorem rA : runStation #["done", "done", "now", "to-do", "to-do", "to-do", "to-do", "to-do"] = 2 := by
  have h := runStation_spec #["done", "done", "now", "to-do", "to-do", "to-do", "to-do", "to-do"]
  obtain ⟨⟨h0, -⟩, h3, -, -⟩ := h
  obtain ⟨hlt, hnow, hbef⟩ := h3 ⟨2, by decide, by decide⟩
  have hle : runStation #["done", "done", "now", "to-do", "to-do", "to-do", "to-do", "to-do"] ≤ 2 := by
    by_contra hc; exact absurd (hbef 2 (by omega)) (by decide)
  generalize hr : runStation #["done", "done", "now", "to-do", "to-do", "to-do", "to-do", "to-do"] = r at *
  interval_cases r <;> first | rfl | (revert hnow; decide)
theorem rS : runStation #["done", "done", "done", "done", "done", "done", "stopped", "to-do"] = 6 := by
  have h := runStation_spec #["done", "done", "done", "done", "done", "done", "stopped", "to-do"]
  obtain ⟨⟨h0, -⟩, h3, -, -⟩ := h
  obtain ⟨hlt, hnow, hbef⟩ := h3 ⟨6, by decide, by decide⟩
  have hle : runStation #["done", "done", "done", "done", "done", "done", "stopped", "to-do"] ≤ 6 := by
    by_contra hc; exact absurd (hbef 6 (by omega)) (by decide)
  generalize hr : runStation #["done", "done", "done", "done", "done", "done", "stopped", "to-do"] = r at *
  interval_cases r <;> first | rfl | (revert hnow; decide)
theorem rD : runStation #["done", "done", "done", "done", "done", "done", "done", "done"] = 7 := by
  have h := runStation_spec #["done", "done", "done", "done", "done", "done", "done", "done"]
  obtain ⟨⟨h0, -⟩, -, h4, -⟩ := h
  obtain ⟨hlt, hdone, haft⟩ := h4 (by decide) ⟨0, by decide, by decide⟩
  have hge : 7 ≤ runStation #["done", "done", "done", "done", "done", "done", "done", "done"] := by
    by_contra hc; exact absurd (haft 7 (by omega) (by decide)) (by decide)
  simp only [List.size_toArray, List.length_cons, List.length_nil] at hlt
  omega

theorem hA : hookRowCount (hookRows #[0, 1, 0, 0, 0, 0, 0, 0] #["0", "1", "0", "0", "0", "0", "0", "0"] 4 40) = 1 := by
  obtain ⟨hs, hge, hb, -, hlow⟩ := hookRows_spec #[0, 1, 0, 0, 0, 0, 0, 0] #["0", "1", "0", "0", "0", "0", "0", "0"] 4 40 rfl
  generalize hH : hookRows #[0, 1, 0, 0, 0, 0, 0, 0] #["0", "1", "0", "0", "0", "0", "0", "0"] 4 40 = H at *
  have neg : ∀ i < 8, i ≠ 1 → H[i]! < 0 := by
    intro i hi hne; by_contra hc
    have := (hge i (by simpa using hi)).mp (by omega)
    revert this; interval_cases i <;> first | (exact absurd rfl hne) | decide
  have h1 : H[1]! = 0 := by
    have g := (hge 1 (by decide)).mpr (by decide)
    have b := (hb 1 (by decide)).2
    by_contra hc
    obtain ⟨a, ha, e, -⟩ := hlow 1 0 (by decide) (by simp at b; omega)
    have : a = 0 := by omega
    subst this; have := neg 0 (by decide) (by decide); omega
  obtain ⟨c0, call, cex⟩ := hookRowCount_spec H
  have c1 := call 1 (by rw [hs]; decide)
  rcases cex with c | ⟨i, hi, e⟩
  · omega
  · rw [hs] at hi
    by_cases hi1 : i = 1
    · subst hi1; omega
    · have := neg i (by simpa using hi) hi1; omega

theorem hZ : hookRowCount (hookRows #[0, 0, 0, 0, 0, 0, 0, 0] #["0", "0", "0", "0", "0", "0", "0", "0"] 4 40) = 0 := by
  obtain ⟨hs, hge, hb, -, -⟩ := hookRows_spec #[0, 0, 0, 0, 0, 0, 0, 0] #["0", "0", "0", "0", "0", "0", "0", "0"] 4 40 rfl
  generalize hookRows #[0, 0, 0, 0, 0, 0, 0, 0] #["0", "0", "0", "0", "0", "0", "0", "0"] 4 40 = H at *
  have neg : ∀ i < 8, H[i]! < 0 := by
    intro i hi; by_contra hc
    have := (hge i (by simpa using hi)).mp (by omega)
    revert this; interval_cases i <;> decide
  obtain ⟨c0, -, cex⟩ := hookRowCount_spec H
  rcases cex with c | ⟨i, hi, e⟩
  · exact c
  · rw [hs] at hi; have := neg i (by simpa using hi); omega

theorem hT : (hookRows #[1, 1, 0, 0, 0, 0, 0, 0] #["1", "1", "0", "0", "0", "0", "0", "0"] 2 20)[1]! = 1 ∧ hookRowCount (hookRows #[1, 1, 0, 0, 0, 0, 0, 0] #["1", "1", "0", "0", "0", "0", "0", "0"] 2 20) = 2 := by
  obtain ⟨hs, hge, hb, hov, -⟩ := hookRows_spec #[1, 1, 0, 0, 0, 0, 0, 0] #["1", "1", "0", "0", "0", "0", "0", "0"] 2 20 rfl
  generalize hookRows #[1, 1, 0, 0, 0, 0, 0, 0] #["1", "1", "0", "0", "0", "0", "0", "0"] 2 20 = H at *
  have neg : ∀ i < 8, 2 ≤ i → H[i]! < 0 := by
    intro i hi h2; by_contra hc
    have := (hge i (by simpa using hi)).mp (by omega)
    revert this; interval_cases i <;> first | omega | decide
  have h0 : H[0]! = 0 := by
    have g := (hge 0 (by decide)).mpr (by decide); have b := (hb 0 (by decide)).2; simp at b; omega
  have h1 : H[1]! = 1 := by
    have g := (hge 1 (by decide)).mpr (by decide); have b := (hb 1 (by decide)).2
    by_contra hc
    have := hov 0 1 (by decide) (by decide) (by omega) (by simp at b; omega)
    revert this; decide
  refine ⟨h1, ?_⟩
  obtain ⟨c0, call, cex⟩ := hookRowCount_spec H
  have c1 := call 1 (by rw [hs]; decide)
  rcases cex with c | ⟨i, hi, e⟩
  · omega
  · rw [hs] at hi
    by_cases hi2 : 2 ≤ i
    · have := neg i (by simpa using hi) hi2; omega
    · interval_cases i <;> omega
theorem hTc : hookRowCount (hookRows #[1, 1, 0, 0, 0, 0, 0, 0] #["1", "1", "0", "0", "0", "0", "0", "0"] 2 20) = 2 := hT.2
theorem hTat : hookRowAt (hookRows #[1, 1, 0, 0, 0, 0, 0, 0] #["1", "1", "0", "0", "0", "0", "0", "0"] 2 20) 1 = 1 := by
  obtain ⟨hs, -⟩ := hookRows_spec #[1, 1, 0, 0, 0, 0, 0, 0] #["1", "1", "0", "0", "0", "0", "0", "0"] 2 20 rfl
  rw [hookRowAt_spec]; simp only [hs]; simpa using hT.1

prove_correct spotReadPastEnd by
  velvet_vcgen [spotReadPastEnd] with (expose_names; try finish)
  all_goals (
    simp only [Pure.spotReadPastEnd]
    simp only [decide_eq_true_eq]
    refine ⟨by rw [statusAt_spec]; decide, by rw [countAt_spec]; decide, by rw [stringAt_spec]; decide,
      by rw [flagAt_spec]; decide, by rw [hookRowAt_spec]; decide, (pieceAt_spec #[] 0).2 (by decide),
      by rw [pickWords_spec _ 2 (by decide) (by decide) (by decide)]; decide⟩)

prove_correct spotTens by
  velvet_vcgen [spotTens] with (expose_names; try finish)
  all_goals (
    simp only [Pure.spotTens]
    rw [t57, digitChar_spec]; decide)

prove_correct spotDigits by
  velvet_vcgen [spotDigits] with (expose_names; try finish)
  all_goals (
    simp only [Pure.spotDigits]
    rw [(digitsOf_spec 42).2 (by decide) (by decide), t42, digitChar_spec, digitChar_spec]; decide)

prove_correct spotPlainText by
  velvet_vcgen [spotPlainText] with (expose_names; try finish)
  all_goals (
    simp only [Pure.spotPlainText]
    simp only [decide_eq_true_eq, plainChar_spec]; decide)

prove_correct spotStatusWord by
  velvet_vcgen [spotStatusWord] with (expose_names; try finish)
  all_goals (
    simp only [Pure.spotStatusWord]
    rw [statusWord_spec]; decide)

prove_correct spotJoinWords by
  velvet_vcgen [spotJoinWords] with (expose_names; try finish)
  all_goals (
    simp only [Pure.spotJoinWords]
    rw [join2]; decide)

prove_correct spotWordsInParentheses by
  velvet_vcgen [spotWordsInParentheses] with (expose_names; try finish)
  all_goals (
    simp only [Pure.spotWordsInParentheses]
    rw [words1]; decide)

prove_correct spotCutMarkAscii by
  velvet_vcgen [spotCutMarkAscii] with (expose_names; try finish)
  all_goals (
    simp only [Pure.spotCutMarkAscii]
    rw [(cutMark_spec true).1]; decide)

prove_correct spotLabelKeepsWords by
  velvet_vcgen [spotLabelKeepsWords] with (expose_names; try finish)
  all_goals (
    simp only [Pure.spotLabelKeepsWords]
    exact lab30)

prove_correct spotLabelDropsWords by
  velvet_vcgen [spotLabelDropsWords] with (expose_names; try finish)
  all_goals (
    simp only [Pure.spotLabelDropsWords]
    exact lab18)

prove_correct spotLabelCut by
  velvet_vcgen [spotLabelCut] with (expose_names; try finish)
  all_goals (
    simp only [Pure.spotLabelCut]
    exact labCut)

prove_correct spotLabelExactFit by
  velvet_vcgen [spotLabelExactFit] with (expose_names; try finish)
  all_goals (
    simp only [Pure.spotLabelExactFit]
    exact labIntent)

prove_correct spotGlyphs by
  velvet_vcgen [spotGlyphs] with (expose_names; try finish)
  all_goals (
    simp only [Pure.spotGlyphs]
    rw [(lineMarkOf_spec "stopped" true).2.2.2.1 rfl, (lineGlyph_spec true false).1, (lineGlyph_spec false true).1, (hookGlyph_spec true).1, lineRun_spec]; decide)

prove_correct spotStateALayout by
  velvet_vcgen [spotStateALayout] with (expose_names; try finish)
  all_goals (
    simp only [Pure.spotStateALayout]
    simp only [decide_eq_true_eq]
    exact ⟨p40, rA, by rw [stageOf_spec]; decide, isNow, by rw [milestoneShortName_spec]; decide, hA, ship40⟩)

prove_correct spotDoneMark by
  velvet_vcgen [spotDoneMark] with (expose_names; try finish)
  all_goals (
    simp only [Pure.spotDoneMark]
    obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15, e16, e17, e18, e19, e20, e21, e22, e23, e24, e25, e26, e27, e28, e29, e30, e31, e32, e33, e34, e35, e36, e37, e38, e39, e40, e41, e42, e43, e44, e45, e46, e47, e48, e49, e50, e51, e52, e53, e54, e55, e56, e57⟩ := compactDrawing_spec #["done", "done", "now", "to-do", "to-do", "to-do", "to-do", "to-do"] #[0, 1, 0, 0, 0, 0, 0, 0] #["0", "1", "0", "0", "0", "0", "0", "0"] #[#["done"], #["done", "redone ×1"], #["now", "try 2 of 5"], #["to do"], #["to do"], #["to do"], #["to do"], #["to do"]] (-1) #[false, false, false, false, false, false, false, false] 40 false true (by decide) (by decide) (by decide) (by counts_ok) (by words_ok) (by simp only [statusWord_spec]; decide) (by decide)
    have c := (e3 0 (by decide)).2; ix c; rw [c]; lit; try decide)

prove_correct spotNowMarkAscii by
  velvet_vcgen [spotNowMarkAscii] with (expose_names; try finish)
  all_goals (
    simp only [Pure.spotNowMarkAscii]
    obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15, e16, e17, e18, e19, e20, e21, e22, e23, e24, e25, e26, e27, e28, e29, e30, e31, e32, e33, e34, e35, e36, e37, e38, e39, e40, e41, e42, e43, e44, e45, e46, e47, e48, e49, e50, e51, e52, e53, e54, e55, e56, e57⟩ := compactDrawing_spec #["done", "done", "now", "to-do", "to-do", "to-do", "to-do", "to-do"] #[0, 1, 0, 0, 0, 0, 0, 0] #["0", "1", "0", "0", "0", "0", "0", "0"] #[#["done"], #["done", "redone ×1"], #["now", "try 2 of 5"], #["to do"], #["to do"], #["to do"], #["to do"], #["to do"]] (-1) #[false, false, false, false, false, false, false, false] 40 true true (by decide) (by decide) (by decide) (by counts_ok) (by words_ok) (by simp only [statusWord_spec]; decide) (by decide)
    have c := (e3 2 (by decide)).2; ix c; rw [c]; lit; try decide)

prove_correct spotToDoMark by
  velvet_vcgen [spotToDoMark] with (expose_names; try finish)
  all_goals (
    simp only [Pure.spotToDoMark]
    obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15, e16, e17, e18, e19, e20, e21, e22, e23, e24, e25, e26, e27, e28, e29, e30, e31, e32, e33, e34, e35, e36, e37, e38, e39, e40, e41, e42, e43, e44, e45, e46, e47, e48, e49, e50, e51, e52, e53, e54, e55, e56, e57⟩ := compactDrawing_spec #["done", "done", "now", "to-do", "to-do", "to-do", "to-do", "to-do"] #[0, 1, 0, 0, 0, 0, 0, 0] #["0", "1", "0", "0", "0", "0", "0", "0"] #[#["done"], #["done", "redone ×1"], #["now", "try 2 of 5"], #["to do"], #["to do"], #["to do"], #["to do"], #["to do"]] (-1) #[false, false, false, false, false, false, false, false] 40 false true (by decide) (by decide) (by decide) (by counts_ok) (by words_ok) (by simp only [statusWord_spec]; decide) (by decide)
    have c := (e3 3 (by decide)).2; ix c; rw [c]; lit; try decide)

prove_correct spotStoppedMark by
  velvet_vcgen [spotStoppedMark] with (expose_names; try finish)
  all_goals (
    simp only [Pure.spotStoppedMark]
    obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15, e16, e17, e18, e19, e20, e21, e22, e23, e24, e25, e26, e27, e28, e29, e30, e31, e32, e33, e34, e35, e36, e37, e38, e39, e40, e41, e42, e43, e44, e45, e46, e47, e48, e49, e50, e51, e52, e53, e54, e55, e56, e57⟩ := compactDrawing_spec #["done", "done", "done", "done", "done", "done", "stopped", "to-do"] #[0, 0, 0, 0, 0, 0, 0, 0] #["0", "0", "0", "0", "0", "0", "0", "0"] #[#["done"], #["done"], #["done"], #["done"], #["done"], #["done"], #["stopped"], #["to do"]] (-1) #[false, false, false, false, false, false, false, false] 40 false true (by decide) (by decide) (by decide) (by counts_ok) (by words_ok) (by simp only [statusWord_spec]; decide) (by decide)
    have c := (e3 6 (by decide)).2; ix c; rw [c]; lit; try decide)

prove_correct spotSolidGap by
  velvet_vcgen [spotSolidGap] with (expose_names; try finish)
  all_goals (
    simp only [Pure.spotSolidGap]
    obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15, e16, e17, e18, e19, e20, e21, e22, e23, e24, e25, e26, e27, e28, e29, e30, e31, e32, e33, e34, e35, e36, e37, e38, e39, e40, e41, e42, e43, e44, e45, e46, e47, e48, e49, e50, e51, e52, e53, e54, e55, e56, e57⟩ := compactDrawing_spec #["done", "done", "now", "to-do", "to-do", "to-do", "to-do", "to-do"] #[0, 1, 0, 0, 0, 0, 0, 0] #["0", "1", "0", "0", "0", "0", "0", "0"] #[#["done"], #["done", "redone ×1"], #["now", "try 2 of 5"], #["to do"], #["to do"], #["to do"], #["to do"], #["to do"]] (-1) #[false, false, false, false, false, false, false, false] 40 false true (by decide) (by decide) (by decide) (by counts_ok) (by words_ok) (by simp only [statusWord_spec]; decide) (by decide)
    have c := e37 0 (by decide); ix c; rw [c]; lit; try decide)

prove_correct spotDottedGap by
  velvet_vcgen [spotDottedGap] with (expose_names; try finish)
  all_goals (
    simp only [Pure.spotDottedGap]
    obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15, e16, e17, e18, e19, e20, e21, e22, e23, e24, e25, e26, e27, e28, e29, e30, e31, e32, e33, e34, e35, e36, e37, e38, e39, e40, e41, e42, e43, e44, e45, e46, e47, e48, e49, e50, e51, e52, e53, e54, e55, e56, e57⟩ := compactDrawing_spec #["done", "done", "now", "to-do", "to-do", "to-do", "to-do", "to-do"] #[0, 1, 0, 0, 0, 0, 0, 0] #["0", "1", "0", "0", "0", "0", "0", "0"] #[#["done"], #["done", "redone ×1"], #["now", "try 2 of 5"], #["to do"], #["to do"], #["to do"], #["to do"], #["to do"]] (-1) #[false, false, false, false, false, false, false, false] 40 false true (by decide) (by decide) (by decide) (by counts_ok) (by words_ok) (by simp only [statusWord_spec]; decide) (by decide)
    have c := e37 2 (by decide); ix c; rw [c]; lit; try decide)

prove_correct spotGapMiddle by
  velvet_vcgen [spotGapMiddle] with (expose_names; try finish)
  all_goals (
    simp only [Pure.spotGapMiddle]
    obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15, e16, e17, e18, e19, e20, e21, e22, e23, e24, e25, e26, e27, e28, e29, e30, e31, e32, e33, e34, e35, e36, e37, e38, e39, e40, e41, e42, e43, e44, e45, e46, e47, e48, e49, e50, e51, e52, e53, e54, e55, e56, e57⟩ := compactDrawing_spec #["done", "done", "now", "to-do", "to-do", "to-do", "to-do", "to-do"] #[0, 1, 0, 0, 0, 0, 0, 0] #["0", "1", "0", "0", "0", "0", "0", "0"] #[#["done"], #["done", "redone ×1"], #["now", "try 2 of 5"], #["to do"], #["to do"], #["to do"], #["to do"], #["to do"]] (-1) #[false, false, false, false, false, false, false, false] 40 false true (by decide) (by decide) (by decide) (by counts_ok) (by words_ok) (by simp only [statusWord_spec]; decide) (by decide)
    have c := e38 0 (by decide); ix c; rw [c]; lit; try decide)

prove_correct spotSelectedBrackets by
  velvet_vcgen [spotSelectedBrackets] with (expose_names; try finish)
  all_goals (
    simp only [Pure.spotSelectedBrackets]
    obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15, e16, e17, e18, e19, e20, e21, e22, e23, e24, e25, e26, e27, e28, e29, e30, e31, e32, e33, e34, e35, e36, e37, e38, e39, e40, e41, e42, e43, e44, e45, e46, e47, e48, e49, e50, e51, e52, e53, e54, e55, e56, e57⟩ := compactDrawing_spec #["done", "done", "now", "to-do", "to-do", "to-do", "to-do", "to-do"] #[0, 1, 0, 0, 0, 0, 0, 0] #["0", "1", "0", "0", "0", "0", "0", "0"] #[#["done"], #["done", "redone ×1"], #["now", "try 2 of 5"], #["to do"], #["to do"], #["to do"], #["to do"], #["to do"]] 2 #[false, false, false, false, false, false, false, false] 40 false false (by decide) (by decide) (by decide) (by counts_ok) (by words_ok) (by simp only [statusWord_spec]; decide) (by decide)
    have c1 := e39 1 (by decide); have c2 := e37 2 (by decide); ix c1; ix c2; rw [c1, c2]; lit; try decide)

prove_correct spotHookText by
  velvet_vcgen [spotHookText] with (expose_names; try finish)
  all_goals (
    simp only [Pure.spotHookText]
    obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15, e16, e17, e18, e19, e20, e21, e22, e23, e24, e25, e26, e27, e28, e29, e30, e31, e32, e33, e34, e35, e36, e37, e38, e39, e40, e41, e42, e43, e44, e45, e46, e47, e48, e49, e50, e51, e52, e53, e54, e55, e56, e57⟩ := compactDrawing_spec #["done", "done", "now", "to-do", "to-do", "to-do", "to-do", "to-do"] #[0, 1, 0, 0, 0, 0, 0, 0] #["0", "1", "0", "0", "0", "0", "0", "0"] #[#["done"], #["done", "redone ×1"], #["now", "try 2 of 5"], #["to do"], #["to do"], #["to do"], #["to do"], #["to do"]] (-1) #[false, false, false, false, false, false, false, false] 40 false true (by decide) (by decide) (by decide) (by counts_ok) (by words_ok) (by simp only [statusWord_spec]; decide) (by decide)
    have hx := e17 1 (by decide); ix hx; have hne := hx.mpr (by lit; try decide)
    have c := e18 1 (by decide); ix c; rw [(c hne).1]; lit; try decide)

prove_correct spotHookColumn by
  velvet_vcgen [spotHookColumn] with (expose_names; try finish)
  all_goals (
    simp only [Pure.spotHookColumn]
    obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15, e16, e17, e18, e19, e20, e21, e22, e23, e24, e25, e26, e27, e28, e29, e30, e31, e32, e33, e34, e35, e36, e37, e38, e39, e40, e41, e42, e43, e44, e45, e46, e47, e48, e49, e50, e51, e52, e53, e54, e55, e56, e57⟩ := compactDrawing_spec #["done", "done", "now", "to-do", "to-do", "to-do", "to-do", "to-do"] #[0, 1, 0, 0, 0, 0, 0, 0] #["0", "1", "0", "0", "0", "0", "0", "0"] #[#["done"], #["done", "redone ×1"], #["now", "try 2 of 5"], #["to do"], #["to do"], #["to do"], #["to do"], #["to do"]] (-1) #[false, false, false, false, false, false, false, false] 40 false true (by decide) (by decide) (by decide) (by counts_ok) (by words_ok) (by simp only [statusWord_spec]; decide) (by decide)
    have c := (e23 1 (by decide)).2; ix c; rw [c, p40]; decide)

prove_correct spotNoHookIntent by
  velvet_vcgen [spotNoHookIntent] with (expose_names; try finish)
  all_goals (
    simp only [Pure.spotNoHookIntent]
    obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15, e16, e17, e18, e19, e20, e21, e22, e23, e24, e25, e26, e27, e28, e29, e30, e31, e32, e33, e34, e35, e36, e37, e38, e39, e40, e41, e42, e43, e44, e45, e46, e47, e48, e49, e50, e51, e52, e53, e54, e55, e56, e57⟩ := compactDrawing_spec #["done", "done", "now", "to-do", "to-do", "to-do", "to-do", "to-do"] #[0, 1, 0, 0, 0, 0, 0, 0] #["0", "1", "0", "0", "0", "0", "0", "0"] #[#["done"], #["done", "redone ×1"], #["now", "try 2 of 5"], #["to do"], #["to do"], #["to do"], #["to do"], #["to do"]] (-1) #[false, false, false, false, false, false, false, false] 40 false true (by decide) (by decide) (by decide) (by counts_ok) (by words_ok) (by simp only [statusWord_spec]; decide) (by decide)
    have hx := e17 0 (by decide); ix hx
    by_contra hne; have h := hx.mp hne; revert h; lit; try decide)

prove_correct spotHooksStack by
  velvet_vcgen [spotHooksStack] with (expose_names; try finish)
  all_goals (
    simp only [Pure.spotHooksStack]
    obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15, e16, e17, e18, e19, e20, e21, e22, e23, e24, e25, e26, e27, e28, e29, e30, e31, e32, e33, e34, e35, e36, e37, e38, e39, e40, e41, e42, e43, e44, e45, e46, e47, e48, e49, e50, e51, e52, e53, e54, e55, e56, e57⟩ := compactDrawing_spec #["done", "done", "now", "to-do", "to-do", "to-do", "to-do", "to-do"] #[1, 1, 0, 0, 0, 0, 0, 0] #["1", "1", "0", "0", "0", "0", "0", "0"] #[#["done"], #["done", "redone ×1"], #["now", "try 2 of 5"], #["to do"], #["to do"], #["to do"], #["to do"], #["to do"]] (-1) #[false, false, false, false, false, false, false, false] 20 false true (by decide) (by decide) (by decide) (by counts_ok) (by words_ok) (by simp only [statusWord_spec]; decide) (by decide)
    have hx := e17 1 (by decide); ix hx; have hne := hx.mpr (by lit; try decide)
    have c := e43 1 (by decide); ix c; rw [c hne, e33]; simp only [p20]; rw [hTc, hTat]; decide)

prove_correct spotChosenHookTone by
  velvet_vcgen [spotChosenHookTone] with (expose_names; try finish)
  all_goals (
    simp only [Pure.spotChosenHookTone]
    obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15, e16, e17, e18, e19, e20, e21, e22, e23, e24, e25, e26, e27, e28, e29, e30, e31, e32, e33, e34, e35, e36, e37, e38, e39, e40, e41, e42, e43, e44, e45, e46, e47, e48, e49, e50, e51, e52, e53, e54, e55, e56, e57⟩ := compactDrawing_spec #["done", "done", "now", "to-do", "to-do", "to-do", "to-do", "to-do"] #[0, 1, 0, 0, 0, 0, 0, 0] #["0", "1", "0", "0", "0", "0", "0", "0"] #[#["done"], #["done", "redone ×1"], #["now", "try 2 of 5"], #["to do"], #["to do"], #["to do"], #["to do"], #["to do"]] (-1) #[false, true, false, false, false, false, false, false] 40 false true (by decide) (by decide) (by decide) (by counts_ok) (by words_ok) (by simp only [statusWord_spec]; decide) (by decide)
    have c := (e46 1 (by decide)).2.2; ix c; rw [c]; lit; try decide)

prove_correct spotChosenHookBrackets by
  velvet_vcgen [spotChosenHookBrackets] with (expose_names; try finish)
  all_goals (
    simp only [Pure.spotChosenHookBrackets]
    obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15, e16, e17, e18, e19, e20, e21, e22, e23, e24, e25, e26, e27, e28, e29, e30, e31, e32, e33, e34, e35, e36, e37, e38, e39, e40, e41, e42, e43, e44, e45, e46, e47, e48, e49, e50, e51, e52, e53, e54, e55, e56, e57⟩ := compactDrawing_spec #["done", "done", "now", "to-do", "to-do", "to-do", "to-do", "to-do"] #[0, 1, 0, 0, 0, 0, 0, 0] #["0", "1", "0", "0", "0", "0", "0", "0"] #[#["done"], #["done", "redone ×1"], #["now", "try 2 of 5"], #["to do"], #["to do"], #["to do"], #["to do"], #["to do"]] (-1) #[false, true, false, false, false, false, false, false] 40 false false (by decide) (by decide) (by decide) (by counts_ok) (by words_ok) (by simp only [statusWord_spec]; decide) (by decide)
    have hx := e17 1 (by decide); ix hx; have hne := hx.mpr (by lit; try decide)
    have c := e45 1 (by decide); ix c
    rw [c.1, c.2, if_pos ⟨by decide, by rw [flagAt_spec]; decide, hne⟩, if_pos ⟨by decide, by rw [flagAt_spec]; decide, hne⟩]; decide)

prove_correct spotNoHooksNoRows by
  velvet_vcgen [spotNoHooksNoRows] with (expose_names; try finish)
  all_goals (
    simp only [Pure.spotNoHooksNoRows]
    obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15, e16, e17, e18, e19, e20, e21, e22, e23, e24, e25, e26, e27, e28, e29, e30, e31, e32, e33, e34, e35, e36, e37, e38, e39, e40, e41, e42, e43, e44, e45, e46, e47, e48, e49, e50, e51, e52, e53, e54, e55, e56, e57⟩ := compactDrawing_spec #["done", "done", "now", "to-do", "to-do", "to-do", "to-do", "to-do"] #[0, 0, 0, 0, 0, 0, 0, 0] #["0", "0", "0", "0", "0", "0", "0", "0"] #[#["done"], #["done", "redone ×1"], #["now", "try 2 of 5"], #["to do"], #["to do"], #["to do"], #["to do"], #["to do"]] (-1) #[false, false, false, false, false, false, false, false] 40 false true (by decide) (by decide) (by decide) (by counts_ok) (by words_ok) (by simp only [statusWord_spec]; decide) (by decide)
    rw [e1.2, e33, p40, hZ]; decide)

prove_correct spotLabelWords by
  velvet_vcgen [spotLabelWords] with (expose_names; try finish)
  all_goals (
    simp only [Pure.spotLabelWords]
    obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15, e16, e17, e18, e19, e20, e21, e22, e23, e24, e25, e26, e27, e28, e29, e30, e31, e32, e33, e34, e35, e36, e37, e38, e39, e40, e41, e42, e43, e44, e45, e46, e47, e48, e49, e50, e51, e52, e53, e54, e55, e56, e57⟩ := compactDrawing_spec #["done", "done", "now", "to-do", "to-do", "to-do", "to-do", "to-do"] #[0, 1, 0, 0, 0, 0, 0, 0] #["0", "1", "0", "0", "0", "0", "0", "0"] #[#["done"], #["done", "redone ×1"], #["now", "try 2 of 5"], #["to do"], #["to do"], #["to do"], #["to do"], #["to do"]] (-1) #[false, false, false, false, false, false, false, false] 40 false true (by decide) (by decide) (by decide) (by counts_ok) (by words_ok) (by simp only [statusWord_spec]; decide) (by decide)
    rw [e48, rA, p40]; simp only [Int.reduceMul, Int.reduceAdd, Int.reduceSub, msn2, pickA2]; exact lab30)

prove_correct spotLabelWordsDropped by
  velvet_vcgen [spotLabelWordsDropped] with (expose_names; try finish)
  all_goals (
    simp only [Pure.spotLabelWordsDropped]
    obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15, e16, e17, e18, e19, e20, e21, e22, e23, e24, e25, e26, e27, e28, e29, e30, e31, e32, e33, e34, e35, e36, e37, e38, e39, e40, e41, e42, e43, e44, e45, e46, e47, e48, e49, e50, e51, e52, e53, e54, e55, e56, e57⟩ := compactDrawing_spec #["done", "done", "now", "to-do", "to-do", "to-do", "to-do", "to-do"] #[0, 1, 0, 0, 0, 0, 0, 0] #["0", "1", "0", "0", "0", "0", "0", "0"] #[#["done"], #["done", "redone ×1"], #["now", "try 2 of 5"], #["to do"], #["to do"], #["to do"], #["to do"], #["to do"]] (-1) #[false, false, false, false, false, false, false, false] 24 false true (by decide) (by decide) (by decide) (by counts_ok) (by words_ok) (by simp only [statusWord_spec]; decide) (by decide)
    rw [e48, rA, p24]; simp only [Int.reduceMul, Int.reduceAdd, Int.reduceSub, msn2, pickA2]; exact lab18)

prove_correct spotLabelCutAtEdge by
  velvet_vcgen [spotLabelCutAtEdge] with (expose_names; try finish)
  all_goals (
    simp only [Pure.spotLabelCutAtEdge]
    obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15, e16, e17, e18, e19, e20, e21, e22, e23, e24, e25, e26, e27, e28, e29, e30, e31, e32, e33, e34, e35, e36, e37, e38, e39, e40, e41, e42, e43, e44, e45, e46, e47, e48, e49, e50, e51, e52, e53, e54, e55, e56, e57⟩ := compactDrawing_spec #["done", "done", "done", "done", "done", "done", "stopped", "to-do"] #[0, 0, 0, 0, 0, 0, 0, 0] #["0", "0", "0", "0", "0", "0", "0", "0"] #[#["done"], #["done"], #["done"], #["done"], #["done"], #["done"], #["stopped"], #["to do"]] (-1) #[false, false, false, false, false, false, false, false] 20 false true (by decide) (by decide) (by decide) (by counts_ok) (by words_ok) (by simp only [statusWord_spec]; decide) (by decide)
    rw [e47, rS, p20]; simp only [Int.reduceMul, Int.reduceAdd, Int.reduceSub, msn6, pickS6]; exact labCut)

prove_correct spotFinishedLabel by
  velvet_vcgen [spotFinishedLabel] with (expose_names; try finish)
  all_goals (
    simp only [Pure.spotFinishedLabel]
    obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15, e16, e17, e18, e19, e20, e21, e22, e23, e24, e25, e26, e27, e28, e29, e30, e31, e32, e33, e34, e35, e36, e37, e38, e39, e40, e41, e42, e43, e44, e45, e46, e47, e48, e49, e50, e51, e52, e53, e54, e55, e56, e57⟩ := compactDrawing_spec #["done", "done", "done", "done", "done", "done", "done", "done"] #[0, 0, 0, 0, 0, 0, 0, 0] #["0", "0", "0", "0", "0", "0", "0", "0"] #[#["done"], #["done"], #["done"], #["done"], #["done"], #["done"], #["done"], #["done"]] (-1) #[false, false, false, false, false, false, false, false] 40 false true (by decide) (by decide) (by decide) (by counts_ok) (by words_ok) (by simp only [statusWord_spec]; decide) (by decide)
    rw [e47, rD, p40]; simp only [Int.reduceMul, Int.reduceAdd, Int.reduceSub, msn7, pickD7]; exact labShip)

prove_correct spotShipLeftOut by
  velvet_vcgen [spotShipLeftOut] with (expose_names; try finish)
  all_goals (
    simp only [Pure.spotShipLeftOut]
    obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15, e16, e17, e18, e19, e20, e21, e22, e23, e24, e25, e26, e27, e28, e29, e30, e31, e32, e33, e34, e35, e36, e37, e38, e39, e40, e41, e42, e43, e44, e45, e46, e47, e48, e49, e50, e51, e52, e53, e54, e55, e56, e57⟩ := compactDrawing_spec #["done", "done", "now", "to-do", "to-do", "to-do", "to-do", "to-do"] #[0, 1, 0, 0, 0, 0, 0, 0] #["0", "1", "0", "0", "0", "0", "0", "0"] #[#["done"], #["done", "redone ×1"], #["now", "try 2 of 5"], #["to do"], #["to do"], #["to do"], #["to do"], #["to do"]] (-1) #[false, false, false, false, false, false, false, false] 20 false true (by decide) (by decide) (by decide) (by counts_ok) (by words_ok) (by simp only [statusWord_spec]; decide) (by decide)
    rw [e53.1, p20, rA, stage2, ship20]; decide)

prove_correct spotStrongStage by
  velvet_vcgen [spotStrongStage] with (expose_names; try finish)
  all_goals (
    simp only [Pure.spotStrongStage]
    obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15, e16, e17, e18, e19, e20, e21, e22, e23, e24, e25, e26, e27, e28, e29, e30, e31, e32, e33, e34, e35, e36, e37, e38, e39, e40, e41, e42, e43, e44, e45, e46, e47, e48, e49, e50, e51, e52, e53, e54, e55, e56, e57⟩ := compactDrawing_spec #["done", "done", "now", "to-do", "to-do", "to-do", "to-do", "to-do"] #[0, 1, 0, 0, 0, 0, 0, 0] #["0", "1", "0", "0", "0", "0", "0", "0"] #[#["done"], #["done", "redone ×1"], #["now", "try 2 of 5"], #["to do"], #["to do"], #["to do"], #["to do"], #["to do"]] (-1) #[false, false, false, false, false, false, false, false] 40 false true (by decide) (by decide) (by decide) (by counts_ok) (by words_ok) (by simp only [statusWord_spec]; decide) (by decide)
    have c := e54 0 (by decide); ix c; rw [c, rA, stage2]; decide)

prove_correct spotNothingSelected by
  velvet_vcgen [spotNothingSelected] with (expose_names; try finish)
  all_goals (
    simp only [Pure.spotNothingSelected]
    obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15, e16, e17, e18, e19, e20, e21, e22, e23, e24, e25, e26, e27, e28, e29, e30, e31, e32, e33, e34, e35, e36, e37, e38, e39, e40, e41, e42, e43, e44, e45, e46, e47, e48, e49, e50, e51, e52, e53, e54, e55, e56, e57⟩ := compactDrawing_spec #["done", "done", "now", "to-do", "to-do", "to-do", "to-do", "to-do"] #[0, 1, 0, 0, 0, 0, 0, 0] #["0", "1", "0", "0", "0", "0", "0", "0"] #[#["done"], #["done", "redone ×1"], #["now", "try 2 of 5"], #["to do"], #["to do"], #["to do"], #["to do"], #["to do"]] (-1) #[false, false, false, false, false, false, false, false] 40 false true (by decide) (by decide) (by decide) (by counts_ok) (by words_ok) (by simp only [statusWord_spec]; decide) (by decide)
    have c := e36 2 (by decide); ix c; rw [c]; lit; try decide)

prove_correct spotSelectedMarkTone by
  velvet_vcgen [spotSelectedMarkTone] with (expose_names; try finish)
  all_goals (
    simp only [Pure.spotSelectedMarkTone]
    obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15, e16, e17, e18, e19, e20, e21, e22, e23, e24, e25, e26, e27, e28, e29, e30, e31, e32, e33, e34, e35, e36, e37, e38, e39, e40, e41, e42, e43, e44, e45, e46, e47, e48, e49, e50, e51, e52, e53, e54, e55, e56, e57⟩ := compactDrawing_spec #["done", "done", "now", "to-do", "to-do", "to-do", "to-do", "to-do"] #[0, 1, 0, 0, 0, 0, 0, 0] #["0", "1", "0", "0", "0", "0", "0", "0"] #[#["done"], #["done", "redone ×1"], #["now", "try 2 of 5"], #["to do"], #["to do"], #["to do"], #["to do"], #["to do"]] 2 #[false, false, false, false, false, false, false, false] 40 false true (by decide) (by decide) (by decide) (by counts_ok) (by words_ok) (by simp only [statusWord_spec]; decide) (by decide)
    have c := e36 2 (by decide); ix c; rw [c]; lit; try decide)

prove_correct spotHook99 by
  velvet_vcgen [spotHook99] with (expose_names; try finish)
  all_goals (
    simp only [Pure.spotHook99]
    obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15, e16, e17, e18, e19, e20, e21, e22, e23, e24, e25, e26, e27, e28, e29, e30, e31, e32, e33, e34, e35, e36, e37, e38, e39, e40, e41, e42, e43, e44, e45, e46, e47, e48, e49, e50, e51, e52, e53, e54, e55, e56, e57⟩ := compactDrawing_spec #["done", "done", "now", "to-do", "to-do", "to-do", "to-do", "to-do"] #[0, 0, 0, 0, 0, 0, 99, 0] #["0", "0", "0", "0", "0", "0", "99", "0"] #[#["done"], #["done", "redone ×1"], #["now", "try 2 of 5"], #["to do"], #["to do"], #["to do"], #["to do"], #["to do"]] (-1) #[false, false, false, false, false, false, false, false] 20 false true (by decide) (by decide) (by decide) (by counts_ok) (by words_ok) (by simp only [statusWord_spec]; decide) (by decide)
    have hx := e55 6 (by decide); ix hx; have hne := hx.mpr (by rw [countAt_spec]; decide)
    have c := e18 6 (by decide); ix c; rw [(c hne).1, (hookGlyph_spec false).1, stringAt_spec]; decide)

prove_correct spotFinishedStage by
  velvet_vcgen [spotFinishedStage] with (expose_names; try finish)
  all_goals (
    simp only [Pure.spotFinishedStage]
    obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15, e16, e17, e18, e19, e20, e21, e22, e23, e24, e25, e26, e27, e28, e29, e30, e31, e32, e33, e34, e35, e36, e37, e38, e39, e40, e41, e42, e43, e44, e45, e46, e47, e48, e49, e50, e51, e52, e53, e54, e55, e56, e57⟩ := compactDrawing_spec #["done", "done", "done", "done", "done", "done", "done", "done"] #[0, 0, 0, 0, 0, 0, 0, 0] #["0", "0", "0", "0", "0", "0", "0", "0"] #[#["done"], #["done"], #["done"], #["done"], #["done"], #["done"], #["done"], #["done"]] (-1) #[false, false, false, false, false, false, false, false] 40 false true (by decide) (by decide) (by decide) (by counts_ok) (by words_ok) (by simp only [statusWord_spec]; decide) (by decide)
    have c := e54 2 (by decide); ix c; rw [c, rD, stageOf_spec]; decide)

prove_correct spotWholeNameAt22 by
  velvet_vcgen [spotWholeNameAt22] with (expose_names; try finish)
  all_goals (
    simp only [Pure.spotWholeNameAt22]
    obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15, e16, e17, e18, e19, e20, e21, e22, e23, e24, e25, e26, e27, e28, e29, e30, e31, e32, e33, e34, e35, e36, e37, e38, e39, e40, e41, e42, e43, e44, e45, e46, e47, e48, e49, e50, e51, e52, e53, e54, e55, e56, e57⟩ := compactDrawing_spec #["done", "done", "done", "done", "done", "done", "stopped", "to-do"] #[0, 0, 0, 0, 0, 0, 0, 0] #["0", "0", "0", "0", "0", "0", "0", "0"] #[#["done"], #["done"], #["done"], #["done"], #["done"], #["done"], #["stopped"], #["to do"]] (-1) #[false, false, false, false, false, false, false, false] 22 false true (by decide) (by decide) (by decide) (by counts_ok) (by words_ok) (by simp only [statusWord_spec]; decide) (by decide)
    rw [e57 (by decide), rS, msn6])

prove_correct spotStationSelectedNoHook by
  velvet_vcgen [spotStationSelectedNoHook] with (expose_names; try finish)
  all_goals (
    simp only [Pure.spotStationSelectedNoHook]
    obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15, e16, e17, e18, e19, e20, e21, e22, e23, e24, e25, e26, e27, e28, e29, e30, e31, e32, e33, e34, e35, e36, e37, e38, e39, e40, e41, e42, e43, e44, e45, e46, e47, e48, e49, e50, e51, e52, e53, e54, e55, e56, e57⟩ := compactDrawing_spec #["done", "done", "now", "to-do", "to-do", "to-do", "to-do", "to-do"] #[0, 1, 0, 0, 0, 0, 0, 0] #["0", "1", "0", "0", "0", "0", "0", "0"] #[#["done"], #["done", "redone ×1"], #["now", "try 2 of 5"], #["to do"], #["to do"], #["to do"], #["to do"], #["to do"]] 1 #[false, false, false, false, false, false, false, false] 40 false true (by decide) (by decide) (by decide) (by counts_ok) (by words_ok) (by simp only [statusWord_spec]; decide) (by decide)
    have c := (e46 1 (by decide)).2.2; ix c; rw [c]; lit; try decide)

prove_correct spotRunAtIntent by
  velvet_vcgen [spotRunAtIntent] with (expose_names; try finish)
  all_goals (
    simp only [Pure.spotRunAtIntent]
    obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15, e16, e17, e18, e19, e20, e21, e22, e23, e24, e25, e26, e27, e28, e29, e30, e31, e32, e33, e34, e35, e36, e37, e38, e39, e40, e41, e42, e43, e44, e45, e46, e47, e48, e49, e50, e51, e52, e53, e54, e55, e56, e57⟩ := compactDrawing_spec #["now", "to-do", "to-do", "to-do", "to-do", "to-do", "to-do", "to-do"] #[0, 0, 0, 0, 0, 0, 0, 0] #["0", "0", "0", "0", "0", "0", "0", "0"] #[#["now"], #["to do"], #["to do"], #["to do"], #["to do"], #["to do"], #["to do"], #["to do"]] (-1) #[false, false, false, false, false, false, false, false] 40 false true (by decide) (by decide) (by decide) (by counts_ok) (by words_ok) (by simp only [statusWord_spec]; decide) (by decide)
    rw [e48, rI, p40]; simp only [Int.reduceMul, Int.reduceAdd, Int.reduceSub, msn0, pickI0]; exact labIntent38)

prove_correct spotLabelTone by
  velvet_vcgen [spotLabelTone] with (expose_names; try finish)
  all_goals (
    simp only [Pure.spotLabelTone]
    obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15, e16, e17, e18, e19, e20, e21, e22, e23, e24, e25, e26, e27, e28, e29, e30, e31, e32, e33, e34, e35, e36, e37, e38, e39, e40, e41, e42, e43, e44, e45, e46, e47, e48, e49, e50, e51, e52, e53, e54, e55, e56, e57⟩ := compactDrawing_spec #["done", "done", "now", "to-do", "to-do", "to-do", "to-do", "to-do"] #[0, 1, 0, 0, 0, 0, 0, 0] #["0", "1", "0", "0", "0", "0", "0", "0"] #[#["done"], #["done", "redone ×1"], #["now", "try 2 of 5"], #["to do"], #["to do"], #["to do"], #["to do"], #["to do"]] (-1) #[false, false, false, false, false, false, false, false] 40 false true (by decide) (by decide) (by decide) (by counts_ok) (by words_ok) (by simp only [statusWord_spec]; decide) (by decide)
    rw [e49, rA]; lit; try decide)
