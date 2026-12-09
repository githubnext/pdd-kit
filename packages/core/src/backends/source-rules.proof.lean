import «source-rules.def»

set_option velvet.semantics.termination "total"

prove_correct isLetterOrDigit by
  velvet_vcgen [isLetterOrDigit] with finish [Pure.isLetterOrDigit]

prove_correct isFolderChar by
  velvet_vcgen [isFolderChar] with finish [Pure.isFolderChar]

prove_correct allFolderChars by
  velvet_vcgen [allFolderChars] with finish [Pure.isFolderChar]

prove_correct isFolderName by
  velvet_vcgen [isFolderName] with (expose_names; try finish)
  simp only [not_lt] at if_cond
  rw [Bool.and_eq_true, Bool.and_eq_true, ensures_1, ensures_1_1, decide_eq_true_eq]
  simp only [Pure.isLetterOrDigit, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨ha, hd⟩, hn⟩
    exact ⟨if_cond, ha, hn, hd⟩
  · rintro ⟨_, ha, hn, hd⟩
    exact ⟨⟨ha, hd⟩, hn⟩

prove_correct isLowerHexDigit by
  velvet_vcgen [isLowerHexDigit] with finish [Pure.isLowerHexDigit]

prove_correct allLowerHexDigits by
  velvet_vcgen [allLowerHexDigits] with finish [Pure.isLowerHexDigit]

prove_correct isFullCommit by
  velvet_vcgen [isFullCommit] with (expose_names; try finish)

prove_correct isPinnedCheckout by
  velvet_vcgen [isPinnedCheckout] with (expose_names; try finish)

prove_correct isLinkEntry by
  velvet_vcgen [isLinkEntry] with finish [Pure.isLinkEntry]
