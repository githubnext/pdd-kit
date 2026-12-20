import «evidence-rules.def»

set_option velvet.semantics.termination "total"

prove_correct gobraBodyEvidence by
  velvet_vcgen [gobraBodyEvidence] with finish [Pure.gobraBodyEvidence]
