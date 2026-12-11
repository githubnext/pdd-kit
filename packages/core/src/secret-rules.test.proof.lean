import «secret-rules.test.def»

set_option velvet.semantics.termination "total"

prove_correct spotSentToOwnOrigin by
  velvet_vcgen [spotSentToOwnOrigin] with (expose_names)
  simp only [Pure.spotSentToOwnOrigin]
  exact (headerRefusal_spec true "https://api.github.com" true "https://api.github.com" "https:" false false false).1.mpr (by decide)

prove_correct spotNoOriginRefused by
  velvet_vcgen [spotNoOriginRefused] with (expose_names)
  simp only [Pure.spotNoOriginRefused]
  exact (headerRefusal_spec false "" true "https://api.github.com" "https:" false false false).2.1 (by decide)

prove_correct spotLookAlikeRefused by
  velvet_vcgen [spotLookAlikeRefused] with (expose_names)
  simp only [Pure.spotLookAlikeRefused]
  exact (headerRefusal_spec true "https://api.github.com" true "https://api.github.com.evil.example" "https:" false false false).2.2.2.1 (by decide) (by decide) (by decide)

prove_correct spotLoopbackProxyRefused by
  velvet_vcgen [spotLoopbackProxyRefused] with (expose_names)
  simp only [Pure.spotLoopbackProxyRefused]
  exact (headerRefusal_spec true "http://127.0.0.1:4100" true "http://127.0.0.1:4100" "http:" true true false).2.2.2.2.2.1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

prove_correct spotPlainHttpOffLoopbackRefused by
  velvet_vcgen [spotPlainHttpOffLoopbackRefused] with (expose_names)
  simp only [Pure.spotPlainHttpOffLoopbackRefused]
  exact (headerRefusal_spec true "http://planner.example" true "http://planner.example" "http:" false false false).2.2.2.2.1 (by decide) (by decide) (by decide) (by decide) (by decide)

prove_correct spotRebindRefused by
  velvet_vcgen [spotRebindRefused] with (expose_names)
  simp only [Pure.spotRebindRefused]
  exact (bindRefusal_spec true true true true "https:" false).2.1 (by decide)

prove_correct spotPlainHttpNotBound by
  velvet_vcgen [spotPlainHttpNotBound] with (expose_names)
  simp only [Pure.spotPlainHttpNotBound]
  exact (bindRefusal_spec false true true true "http:" false).2.2.2.2.2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
