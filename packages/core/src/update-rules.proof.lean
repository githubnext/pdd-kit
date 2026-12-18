import «update-rules.def»

set_option velvet.semantics.termination "total"

prove_correct compareRelease by
  velvet_vcgen [compareRelease] with finish [Pure.compareRelease]

prove_correct isSourceCheckout by
  velvet_vcgen [isSourceCheckout] with finish [Pure.isSourceCheckout]

prove_correct updateAction by
  velvet_vcgen [updateAction] with finish [Pure.updateAction]

prove_correct noticeDecision by
  velvet_vcgen [noticeDecision] with finish [Pure.noticeDecision]
