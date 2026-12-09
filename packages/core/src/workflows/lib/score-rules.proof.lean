import «score-rules.def»

set_option velvet.semantics.termination "total"

prove_correct stopReason by
  velvet_vcgen [stopReason] with finish [Pure.stopReason]

prove_correct tooManyTimeouts by
  velvet_vcgen [tooManyTimeouts] with finish [Pure.tooManyTimeouts]

prove_correct fullRunProblem by
  velvet_vcgen [fullRunProblem] with (expose_names; try finish [Pure.fullRunProblem, Pure.stopReason, Pure.tooManyTimeouts])
  all_goals
    intros
    cases stopped <;> simp only [Pure.fullRunProblem, Pure.stopReason, Pure.tooManyTimeouts] at * <;>
      split_ifs at * <;> simp_all [String.append_eq_empty_iff, String.append_assoc] <;> omega

prove_correct scoredMutants by
  velvet_vcgen [scoredMutants] with finish [Pure.scoredMutants]

prove_correct requiredRuns by
  velvet_vcgen [requiredRuns] with finish [Pure.requiredRuns]

prove_correct claimsTooMany by
  velvet_vcgen [claimsTooMany] with finish [Pure.claimsTooMany]

prove_correct mutantsWanted by
  velvet_vcgen [mutantsWanted] with finish [Pure.mutantsWanted]

prove_correct countProblem by
  velvet_vcgen [countProblem] with finish [Pure.countProblem]

prove_correct settledStatus by
  velvet_vcgen [settledStatus] with finish [Pure.settledStatus]

prove_correct standing by
  velvet_vcgen [standing] with (expose_names; try finish [Pure.standing])
  all_goals
    cases status <;> simp_all [Pure.standing]

prove_correct gateStatus by
  velvet_vcgen [gateStatus] with finish [Pure.gateStatus]
