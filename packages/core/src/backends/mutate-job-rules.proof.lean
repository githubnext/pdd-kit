import «mutate-job-rules.def»

set_option velvet.semantics.termination "total"

prove_correct checkOutcome by
  velvet_vcgen [checkOutcome] with (expose_names; try finish)
  all_goals (try unfold Pure.checkOutcome); all_goals (try grind)

prove_correct settledOutcome by
  velvet_vcgen [settledOutcome] with (expose_names; try finish)
  all_goals (try unfold Pure.settledOutcome); all_goals (try grind)

prove_correct rerunsAlone by
  velvet_vcgen [rerunsAlone] with (expose_names; try finish)
  all_goals (simp only [Pure.rerunsAlone, Pure.settledOutcome]; cases outcome <;> simp)

prove_correct workerCount by
  velvet_vcgen [workerCount] with (expose_names; try finish)
  all_goals (try unfold Pure.workerCount); all_goals (try grind)

prove_correct takesNext by
  velvet_vcgen [takesNext] with (expose_names; try finish)
  all_goals (try unfold Pure.takesNext); all_goals (try grind)

prove_correct reportedLength by
  velvet_vcgen [reportedLength] with (expose_names; try finish)
  · by_cases hs : stop = true
    · have h4 := invariant_4 hs
      have hk : 0 < k := h4.2.1
      right; right
      refine ⟨h4.1, by exact_mod_cast hk, ?_⟩
      have e : ((k : Int) - 1).toNat = k - 1 := by omega
      rw [e]; exact h4.2.2.1
    · by_cases hk : k < has.size
      · right; left
        simp only [Int.toNat_natCast]
        simpa [hs, hk] using h_done_with
      · left; exact_mod_cast (show k = has.size by omega)
  · intro hi j hj
    have hj' : j + 1 < k := by exact_mod_cast hj
    by_cases hs : stop = true
    · exact (invariant_4 hs).2.2.2 j hj'
    · exact invariant_3 hs hi j (by omega)

prove_correct stoppedReason by
  velvet_vcgen [stoppedReason] with (expose_names; try finish)
  all_goals (try unfold Pure.stoppedReason); all_goals (try grind)

prove_correct spotExitZeroSurvives by
  velvet_vcgen [spotExitZeroSurvives] with (expose_names; try finish)
  all_goals (simp (config := { decide := true }))

prove_correct spotExit125Unviable by
  velvet_vcgen [spotExit125Unviable] with (expose_names; try finish)
  all_goals (simp (config := { decide := true }))

prove_correct spotExitOneKills by
  velvet_vcgen [spotExitOneKills] with (expose_names; try finish)
  all_goals (simp (config := { decide := true }))

prove_correct spotSignalIsError by
  velvet_vcgen [spotSignalIsError] with (expose_names; try finish)
  all_goals (simp (config := { decide := true }))

prove_correct spotExit137IsError by
  velvet_vcgen [spotExit137IsError] with (expose_names; try finish)
  all_goals (simp (config := { decide := true }))

prove_correct spotTimeoutFirst by
  velvet_vcgen [spotTimeoutFirst] with (expose_names; try finish)
  all_goals (simp (config := { decide := true }))

prove_correct spotRerunTimeout by
  velvet_vcgen [spotRerunTimeout] with (expose_names; try finish)
  all_goals (simp (config := { decide := true }))

prove_correct spotNoRerunWhenAlone by
  velvet_vcgen [spotNoRerunWhenAlone] with (expose_names; try finish)
  all_goals (simp (config := { decide := true }))

prove_correct spotNoRerunKilled by
  velvet_vcgen [spotNoRerunKilled] with (expose_names; try finish)
  all_goals (simp (config := { decide := true }))

prove_correct spotWorkersLeft by
  velvet_vcgen [spotWorkersLeft] with (expose_names; try finish)
  all_goals (simp (config := { decide := true }))

prove_correct spotWorkersAtLeastOne by
  velvet_vcgen [spotWorkersAtLeastOne] with (expose_names; try finish)
  all_goals (simp (config := { decide := true }))

prove_correct spotWorkersJobs by
  velvet_vcgen [spotWorkersJobs] with (expose_names; try finish)
  all_goals (simp (config := { decide := true }))

prove_correct spotNoTakeAfterCancel by
  velvet_vcgen [spotNoTakeAfterCancel] with (expose_names; try finish)
  all_goals (simp (config := { decide := true }))

prove_correct spotNoTakePastSurvivor by
  velvet_vcgen [spotNoTakePastSurvivor] with (expose_names; try finish)
  all_goals (simp (config := { decide := true }))

prove_correct spotTakesBeforeSurvivor by
  velvet_vcgen [spotTakesBeforeSurvivor] with (expose_names; try finish)
  all_goals (simp (config := { decide := true }))

prove_correct spotNoTakeAfterBudget by
  velvet_vcgen [spotNoTakeAfterBudget] with (expose_names; try finish)
  all_goals (simp (config := { decide := true }))

prove_correct spotReportStopsAtGap by
  velvet_vcgen [spotReportStopsAtGap] with (expose_names; try finish)

prove_correct spotReportStopsAfterSurvivor by
  velvet_vcgen [spotReportStopsAfterSurvivor] with (expose_names; try finish)
  have : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 := by have b := ensures_1; have c := ensures_2; have hs : ({ toList := [true, true, true] } : Array Bool).size = 3 := rfl; simp only [hs, Nat.cast_ofNat] at c; omega
  rcases this with h | h | h | h <;> subst h <;> simp_all (config := { decide := true })
  all_goals exact absurd (by decide) (ensures_5 1 (by simp))

prove_correct spotReportFullRun by
  velvet_vcgen [spotReportFullRun] with (expose_names; try finish)
  have : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 := by have b := ensures_1; have c := ensures_2; have hs : ({ toList := [true, true, true] } : Array Bool).size = 3 := rfl; simp only [hs, Nat.cast_ofNat] at c; omega
  rcases this with h | h | h | h <;> subst h <;> simp_all (config := { decide := true })

prove_correct spotStopSurvivor by
  velvet_vcgen [spotStopSurvivor] with (expose_names; try finish)
  all_goals (simp (config := { decide := true }))

prove_correct spotStopBudget by
  velvet_vcgen [spotStopBudget] with (expose_names; try finish)
  all_goals (simp (config := { decide := true }))

prove_correct spotStopSample by
  velvet_vcgen [spotStopSample] with (expose_names; try finish)
  all_goals (simp (config := { decide := true }))

prove_correct spotNotStopped by
  velvet_vcgen [spotNotStopped] with (expose_names; try finish)
  all_goals (simp (config := { decide := true }))
