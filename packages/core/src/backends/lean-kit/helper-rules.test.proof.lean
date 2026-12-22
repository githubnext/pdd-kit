import «helper-rules.test.def»

set_option velvet.semantics.termination "total"

prove_correct spotVerifiedBuild by
  velvet_vcgen [spotVerifiedBuild] with (expose_names; try finish)
  all_goals (simp only [Pure.spotVerifiedBuild] at *; grind [helperAttempts_spec])

prove_correct spotNoPin by
  velvet_vcgen [spotNoPin] with (expose_names; try finish)
  all_goals (simp only [Pure.spotNoPin] at *; grind [helperAttempts_spec])

prove_correct spotMissingBuild by
  velvet_vcgen [spotMissingBuild] with (expose_names; try finish)
  all_goals (simp only [Pure.spotMissingBuild] at *; grind [helperAttempts_spec])

prove_correct spotTamperedBuild by
  velvet_vcgen [spotTamperedBuild] with (expose_names; try finish)
  all_goals (simp only [Pure.spotTamperedBuild] at *; grind [helperAttempts_spec])

prove_correct spotOtherSource by
  velvet_vcgen [spotOtherSource] with (expose_names; try finish)
  all_goals (simp only [Pure.spotOtherSource] at *; grind [helperAttempts_spec])
