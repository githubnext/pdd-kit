import «array-index-rules.def»

set_option velvet.semantics.termination "total"

prove_correct allowsArrayDeclaration by
  velvet_vcgen [allowsArrayDeclaration] with (expose_names; try finish [Pure.allowsArrayDeclaration])

prove_correct allowsArrayIndex by
  velvet_vcgen [allowsArrayIndex] with (expose_names; try finish)
