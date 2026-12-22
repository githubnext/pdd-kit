import «helper-rules.def»

set_option velvet.semantics.termination "total"

prove_correct helperAttempts by
  velvet_vcgen [helperAttempts] with (expose_names; try finish)
  all_goals (simp only [Pure.helperAttempts] at *; split <;> simp_all)
