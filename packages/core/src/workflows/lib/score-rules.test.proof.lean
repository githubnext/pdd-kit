import «score-rules.test.def»

set_option velvet.semantics.termination "total"

prove_correct spotTenthTimedOutIsFull by
  velvet_vcgen [spotTenthTimedOutIsFull] with finish [Pure.spotTenthTimedOutIsFull]

prove_correct spotTooManyTimeoutsRefused by
  velvet_vcgen [spotTooManyTimeoutsRefused] with (expose_names; try finish)
  all_goals
    have h := (fullRunProblem_spec false false Stop.sample 20 20 0 0 3 20 (by decide)).2.2.2.2.2.2.2.2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    simp_all [Pure.spotTooManyTimeoutsRefused, show Int.repr 3 = "3" from rfl, show Int.repr 20 = "20" from rfl]

prove_correct spotStoppedAtSurvivorIsPartial by
  velvet_vcgen [spotStoppedAtSurvivorIsPartial] with (expose_names; try finish)
  all_goals
    have h := (fullRunProblem_spec true true Stop.survivor 5 20 0 0 0 5 (by decide)).2.2.1 (by decide) rfl
    simp_all [Pure.spotStoppedAtSurvivorIsPartial, show Int.repr 5 = "5" from rfl, show Int.repr 20 = "20" from rfl]

prove_correct spotCachedRunRefused by
  velvet_vcgen [spotCachedRunRefused] with (expose_names; try finish)
  all_goals
    have h := (fullRunProblem_spec false false Stop.sample 20 20 4 0 0 20 (by decide)).2.2.2.2.2.2.1 (by decide) (by decide) (by decide) (by decide)
    simp_all [Pure.spotCachedRunRefused, show Int.repr 4 = "4" from rfl]

prove_correct spotAbnormalEndRefused by
  velvet_vcgen [spotAbnormalEndRefused] with (expose_names; try finish)
  all_goals
    have h := (fullRunProblem_spec false false Stop.sample 20 20 0 1 0 20 (by decide)).2.2.2.2.2.2.2.1 (by decide) (by decide) (by decide) (by decide) (by decide)
    simp_all [Pure.spotAbnormalEndRefused, show Int.repr 1 = "1" from rfl]

prove_correct spotPlanInPlaceNeedsSpecOnly by
  velvet_vcgen [spotPlanInPlaceNeedsSpecOnly] with finish [Pure.spotPlanInPlaceNeedsSpecOnly]

prove_correct spotPlanModelNeedsSpecModelAndDifferential by
  velvet_vcgen [spotPlanModelNeedsSpecModelAndDifferential] with finish [Pure.spotPlanModelNeedsSpecModelAndDifferential]

prove_correct spotProveExtractionNeedsCodeAndDifferential by
  velvet_vcgen [spotProveExtractionNeedsCodeAndDifferential] with finish [Pure.spotProveExtractionNeedsCodeAndDifferential]

prove_correct spotTrustedBoundaryNeedsNothing by
  velvet_vcgen [spotTrustedBoundaryNeedsNothing] with finish [Pure.spotTrustedBoundaryNeedsNothing]

prove_correct spotScoreCountsJudgedNonEquivalents by
  velvet_vcgen [spotScoreCountsJudgedNonEquivalents] with finish [Pure.spotScoreCountsJudgedNonEquivalents]

prove_correct spotFifthOfClaimsAllowed by
  velvet_vcgen [spotFifthOfClaimsAllowed] with (expose_names; try finish)
  all_goals
    have h1 := (claimsTooMany_spec 4 20).2 (by decide)
    have h2 := (claimsTooMany_spec 5 20).1 (by decide)
    simp_all [Pure.spotFifthOfClaimsAllowed]

prove_correct spotWantsEveryJudgeableSite by
  velvet_vcgen [spotWantsEveryJudgeableSite] with (expose_names; try finish)
  all_goals
    have h := (mutantsWanted_spec 20 12 2 (by decide)).2.1 (by decide) (by decide)
    simp_all [Pure.spotWantsEveryJudgeableSite]

prove_correct spotMostlyUnviableRefused by
  velvet_vcgen [spotMostlyUnviableRefused] with finish [Pure.spotMostlyUnviableRefused]

prove_correct spotOneShortIsTooFew by
  velvet_vcgen [spotOneShortIsTooFew] with finish [Pure.spotOneShortIsTooFew]

prove_correct spotUndecidedClaimPends by
  velvet_vcgen [spotUndecidedClaimPends] with finish [Pure.spotUndecidedClaimPends]

prove_correct spotRejectedClaimIsGap by
  velvet_vcgen [spotRejectedClaimIsGap] with finish [Pure.spotRejectedClaimIsGap]

prove_correct spotConfirmedClaimClears by
  velvet_vcgen [spotConfirmedClaimClears] with finish [Pure.spotConfirmedClaimClears]

prove_correct spotUnclaimedSurvivorIsGap by
  velvet_vcgen [spotUnclaimedSurvivorIsGap] with finish [Pure.spotUnclaimedSurvivorIsGap]

prove_correct spotGateStatuses by
  velvet_vcgen [spotGateStatuses] with finish [Pure.spotGateStatuses]
