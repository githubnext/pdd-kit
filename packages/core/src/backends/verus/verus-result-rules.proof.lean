import «verus-result-rules.def»

set_option velvet.semantics.termination "total"

/-- A report's header line, which starts with "r", is never the line that says Verus printed no results, which starts with "V". -/
theorem header_line_ne_nothing (h : String) : ¬ ("result 1: " ++ h = "Verus printed no verification results: either it didn't run (cargo found the crate fresh), the package sets no `verify = true` under [package.metadata.verus], or the run failed before verifying. Read the output below.") := by
  intro e
  have := congrArg (fun s : String => s.toList.head?) e
  simp [String.toList_append] at this

prove_correct jsonObjectTexts by
  velvet_vcgen [jsonObjectTexts] with (expose_names; try finish)
  all_goals
    rw [← invariant_1]
    conv => rhs; unfold Pure.objectTextsFrom
    split_ifs at * <;> simp_all <;> (try omega) <;> (try (congr 1))
  all_goals
    split_ifs with h1 h2 h3 <;> first
      | rfl
      | (have := if_cond_1 h1.1; omega)
      | (have := if_cond_3 h2.1; omega)
      | (have := if_cond_3 h3.1; omega)

prove_correct objectTextsFrom by
  velvet_vcgen [objectTextsFrom] with finish

prove_correct allSucceeded by
  velvet_vcgen [allSucceeded] with (expose_names; try finish)

prove_correct functionNames by
  velvet_vcgen [functionNames] with (expose_names; try finish)

prove_correct functionResults by
  velvet_vcgen [functionResults] with (expose_names; try finish)
  case ensures_1 =>
    intro k hk
    have hc := invariant_4 k hk
    rw [Array.contains_iff_mem] at hc
    obtain ⟨m, hm, hmk⟩ := Array.mem_iff_getElem.mp hc
    refine ⟨m, by omega, ?_⟩
    rw [invariant_3 m (by omega)]
    simp [getElem!_pos, hm, hmk]

prove_correct numberText by
  velvet_vcgen [numberText] with finish

prove_correct functionLine by
  velvet_vcgen [functionLine] with (expose_names; try finish)
  all_goals simp [Pure.functionLine]

prove_correct functionLinesFrom by
  velvet_vcgen [functionLinesFrom] with finish

prove_correct reportLinesFrom by
  velvet_vcgen [reportLinesFrom] with finish

prove_correct describeReports by
  velvet_vcgen [describeReports] with (expose_names; try finish)
  case ensures_1 =>
    refine ⟨fun h => absurd h if_cond, fun ⟨_, h0⟩ => ?_⟩
    have ⟨_, hl⟩ := invariant_3 (by omega)
    exact absurd (hl ▸ h0) (header_line_ne_nothing _)
  case ensures_2 =>
    intro _
    rw [← invariant_4]
    unfold Pure.reportLinesFrom
    simp [show r ≥ reports.size by omega]
  case invariant_7 =>
    subst_vars
    by_cases hr : r = 0
    · subst hr
      have hl : lines = #[] := Array.eq_empty_of_size_eq_zero (invariant_2 rfl)
      subst hl
      simp [Pure.numberText]
      rfl
    · have ⟨hs, h0⟩ := invariant_3 (by omega)
      simp [getElem!_pos, hs, Array.getElem_push_lt]
      simpa [getElem!_pos, hs] using h0
  case invariant_8 =>
    subst_vars
    rw [← invariant_4]
    conv => rhs; unfold Pure.reportLinesFrom
    simp [show ¬ r ≥ reports.size by omega]
  case invariant_4 =>
    rw [← invariant_8]
    congr 1
    unfold Pure.functionLinesFrom
    simp [show k ≥ reports[r]!.functions.size by omega]
  all_goals
    subst_vars
    rw [← invariant_8]
    congr 1
    conv => rhs; unfold Pure.functionLinesFrom
    simp [show ¬ k ≥ reports[r]!.functions.size by omega, Pure.functionLine]

prove_correct jsonLinesFrom by
  velvet_vcgen [jsonLinesFrom] with finish

prove_correct jsonLines by
  velvet_vcgen [jsonLines] with (expose_names; try finish)
  all_goals
    rw [← invariant_1]
    conv => rhs; unfold Pure.jsonLinesFrom
    split_ifs at * <;> simp_all <;> (try omega)

prove_correct bracketsFrom by
  velvet_vcgen [bracketsFrom] with finish

prove_correct bracketDepth by
  velvet_vcgen [bracketDepth] with (expose_names; try finish)
  all_goals
    rw [← invariant_2]
    conv => rhs; unfold Pure.bracketsFrom
    split_ifs at * <;> simp_all <;> (try omega)

prove_correct movedLinesFrom by
  velvet_vcgen [movedLinesFrom] with finish

set_option maxHeartbeats 1000000 in
prove_correct innerAttributeLines by
  velvet_vcgen [innerAttributeLines] with (expose_names; try finish)
  all_goals
    rw [← invariant_1]
    conv => rhs; unfold Pure.movedLinesFrom
  all_goals
    try (have hlt : ¬ «at» ≥ lines.size := by omega
         simp only [hlt, ite_false])
  all_goals
    try rw [show ∀ (m d : Int) (mv : Array Bool), Pure.movedLinesFrom lines lines.size m d mv = mv from
      fun m d mv => by unfold Pure.movedLinesFrom; simp]
  all_goals
    simp_all
  all_goals
    try (split_ifs <;> first | rfl | omega)
  all_goals
    intro h1 h2
    exfalso
    tauto

prove_correct spotTwoObjects by
  velvet_vcgen [spotTwoObjects] with (expose_names; try finish)
  all_goals
    subst_vars
    decide +kernel

prove_correct spotBraceInString by
  velvet_vcgen [spotBraceInString] with (expose_names; try finish)
  all_goals
    subst_vars
    decide +kernel

prove_correct spotEscapedQuote by
  velvet_vcgen [spotEscapedQuote] with (expose_names; try finish)
  all_goals
    subst_vars
    decide +kernel

prove_correct spotUnclosed by
  velvet_vcgen [spotUnclosed] with (expose_names; try finish)
  all_goals
    subst_vars
    decide +kernel

prove_correct spotStrayClose by
  velvet_vcgen [spotStrayClose] with (expose_names; try finish)
  all_goals
    subst_vars
    decide +kernel

prove_correct spotNothingChecked by
  velvet_vcgen [spotNothingChecked] with (expose_names; try finish)

prove_correct spotReportLines by
  velvet_vcgen [spotReportLines] with (expose_names; try finish)
  rw [ensures_2 (by decide)]
  decide +kernel

prove_correct spotJsonLines by
  velvet_vcgen [spotJsonLines] with (expose_names; try finish)
  all_goals
    subst_vars
    decide +kernel

prove_correct spotNoJsonLines by
  velvet_vcgen [spotNoJsonLines] with (expose_names; try finish)
  all_goals
    subst_vars
    decide +kernel

prove_correct spotOpeningItems by
  velvet_vcgen [spotOpeningItems] with (expose_names; try finish)
  all_goals
    subst_vars
    decide +kernel

prove_correct spotBlockComment by
  velvet_vcgen [spotBlockComment] with (expose_names; try finish)
  all_goals
    subst_vars
    decide +kernel

prove_correct spotOuterDocStops by
  velvet_vcgen [spotOuterDocStops] with (expose_names; try finish)
  all_goals
    subst_vars
    decide +kernel

prove_correct spotUnclosedAttribute by
  velvet_vcgen [spotUnclosedAttribute] with (expose_names; try finish)
  all_goals
    subst_vars
    decide +kernel

prove_correct spotNoFunctions by
  velvet_vcgen [spotNoFunctions] with (expose_names; try finish)
  rcases Nat.eq_zero_or_pos a.size with h | h
  · exact h
  · obtain ⟨j, hj, _⟩ := ensures_2 0 h
    simp at hj

prove_correct spotFailedOnceFails by
  velvet_vcgen [spotFailedOnceFails] with (expose_names; try finish)
  all_goals
    have hs : a.size = 1 := by
      rcases Nat.lt_or_ge a.size 2 with h | h
      · obtain ⟨m, hm, _⟩ := ensures_1 0 (by decide)
        omega
      · have n0 := ensures_2 0 (by omega)
        have n1 := ensures_2 1 (by omega)
        obtain ⟨j0, hj0, e0⟩ := n0
        obtain ⟨j1, hj1, e1⟩ := n1
        simp at hj0 hj1
        exfalso
        apply ensures_3 0 1 (by omega) (by omega)
        rw [← e0, ← e1]
        rcases (by omega : j0 = 0 ∨ j0 = 1) with rfl | rfl <;> rcases (by omega : j1 = 0 ∨ j1 = 1) with rfl | rfl <;> rfl
    have hn : a[0]!.name = "f" := by
      obtain ⟨j, hj, e⟩ := ensures_2 0 (by omega)
      simp at hj
      rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl <;> simp at e <;> exact e.symm
  case ensures_1 => exact hs
  case ensures_2 => exact hn
  case ensures_3 =>
    rw [Bool.eq_false_iff]
    intro hv
    have := (ensures_4 0 (by omega)).mp hv 1 (by decide) (by simp [hn])
    simp at this

prove_correct spotAllSucceeded by
  velvet_vcgen [spotAllSucceeded] with (expose_names; try finish)
  all_goals
    have hs : a.size = 1 := by
      rcases Nat.lt_or_ge a.size 2 with h | h
      · obtain ⟨m, hm, _⟩ := ensures_1 0 (by decide)
        omega
      · have n0 := ensures_2 0 (by omega)
        have n1 := ensures_2 1 (by omega)
        obtain ⟨j0, hj0, e0⟩ := n0
        obtain ⟨j1, hj1, e1⟩ := n1
        simp at hj0 hj1
        exfalso
        apply ensures_3 0 1 (by omega) (by omega)
        rw [← e0, ← e1]
        rcases (by omega : j0 = 0 ∨ j0 = 1) with rfl | rfl <;> rcases (by omega : j1 = 0 ∨ j1 = 1) with rfl | rfl <;> rfl
    have hn : a[0]!.name = "g" := by
      obtain ⟨j, hj, e⟩ := ensures_2 0 (by omega)
      simp at hj
      rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl <;> simp at e <;> exact e.symm
  case ensures_1 => exact hs
  case ensures_2 => exact hn
  case ensures_3 =>
    apply (ensures_4 0 (by omega)).mpr
    intro j hj _
    simp at hj
    rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl <;> simp