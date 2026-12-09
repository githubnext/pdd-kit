import «ast-grep-paging.def»

set_option velvet.semantics.termination "total"

prove_correct validSkip by
  velvet_vcgen [validSkip] with finish [Pure.validSkip]

prove_correct nextPageSkip by
  velvet_vcgen [nextPageSkip] with finish [Pure.nextPageSkip]

prove_correct decimal by
  velvet_vcgen [decimal] with finish

prove_correct limitLine by
  velvet_vcgen [limitLine] with finish [Pure.limitLine, Pure.nextPageSkip, Pure.decimal, String.empty_append]
