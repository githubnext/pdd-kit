import «array-index-rules.test.def»

set_option velvet.semantics.termination "total"

prove_correct spotLibrary by
  velvet_vcgen [spotLibrary] with (try finish)
  all_goals unfold Pure.spotLibrary; rw [allowsArrayIndex_spec]; decide

prove_correct spotCompatibility by
  velvet_vcgen [spotCompatibility] with (try finish)
  all_goals unfold Pure.spotCompatibility; rw [allowsArrayIndex_spec]; decide

prove_correct spotForeign by
  velvet_vcgen [spotForeign] with (try finish)
  all_goals unfold Pure.spotForeign; rw [allowsArrayIndex_spec]; decide

prove_correct spotNoIndex by
  velvet_vcgen [spotNoIndex] with (try finish)
  all_goals unfold Pure.spotNoIndex; rw [allowsArrayIndex_spec]; decide

prove_correct spotNoLibrary by
  velvet_vcgen [spotNoLibrary] with (try finish)
  all_goals unfold Pure.spotNoLibrary; rw [allowsArrayIndex_spec]; decide

prove_correct spotNoAt by
  velvet_vcgen [spotNoAt] with (try finish)
  all_goals unfold Pure.spotNoAt; rw [allowsArrayIndex_spec]; decide

prove_correct spotOwnMember by
  velvet_vcgen [spotOwnMember] with (try finish)
  all_goals unfold Pure.spotOwnMember; rw [allowsArrayIndex_spec]; decide

prove_correct spotMergedBase by
  velvet_vcgen [spotMergedBase] with (try finish)
  all_goals unfold Pure.spotMergedBase; rw [allowsArrayIndex_spec]; decide

prove_correct spotEmpty by
  velvet_vcgen [spotEmpty] with (try finish)
  all_goals unfold Pure.spotEmpty; rw [allowsArrayIndex_spec]; decide
