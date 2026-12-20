import «evidence-rules.test.def»

set_option velvet.semantics.termination "total"

prove_correct spotLocalProof by
  velvet_vcgen [spotLocalProof] with finish [Pure.spotLocalProof]

prove_correct spotLocalRefutation by
  velvet_vcgen [spotLocalRefutation] with finish [Pure.spotLocalRefutation]

prove_correct spotTrustedBody by
  velvet_vcgen [spotTrustedBody] with finish [Pure.spotTrustedBody]

prove_correct spotAbstractBody by
  velvet_vcgen [spotAbstractBody] with finish [Pure.spotAbstractBody]

prove_correct spotImportedBody by
  velvet_vcgen [spotImportedBody] with finish [Pure.spotImportedBody]

prove_correct spotDifferentTask by
  velvet_vcgen [spotDifferentTask] with finish [Pure.spotDifferentTask]

prove_correct spotMissingBody by
  velvet_vcgen [spotMissingBody] with finish [Pure.spotMissingBody]

prove_correct spotUncheckedFailure by
  velvet_vcgen [spotUncheckedFailure] with finish [Pure.spotUncheckedFailure]

prove_correct spotFailedProof by
  velvet_vcgen [spotFailedProof] with finish [Pure.spotFailedProof]

prove_correct spotSuccessfulRefutation by
  velvet_vcgen [spotSuccessfulRefutation] with finish [Pure.spotSuccessfulRefutation]
