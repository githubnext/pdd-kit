import «byte-rules.test.def»

set_option velvet.semantics.termination "total"

prove_correct spotWindowInsideFile by
  velvet_vcgen [spotWindowInsideFile] with (expose_names; try finish)
  all_goals
    have h := byteWindow_spec 10 2 7 (by decide)
    simp only [Pure.spotWindowInsideFile]
    simp at h
    grind

prove_correct spotWindowStopsAtFileEnd by
  velvet_vcgen [spotWindowStopsAtFileEnd] with (expose_names; try finish)
  all_goals
    have h := byteWindow_spec 10 3 203 (by decide)
    simp only [Pure.spotWindowStopsAtFileEnd]
    simp at h
    grind

prove_correct spotReversedWindowIsEmpty by
  velvet_vcgen [spotReversedWindowIsEmpty] with (expose_names; try finish)
  all_goals
    have h := byteWindow_spec 10 7 3 (by decide)
    simp only [Pure.spotReversedWindowIsEmpty]
    simp at h
    grind

prove_correct spotWindowPastFileIsEmpty by
  velvet_vcgen [spotWindowPastFileIsEmpty] with (expose_names; try finish)
  all_goals
    have h := byteWindow_spec 10 12 20 (by decide)
    simp only [Pure.spotWindowPastFileIsEmpty]
    simp at h
    grind

prove_correct spotWholeFile by
  velvet_vcgen [spotWholeFile] with (expose_names; try finish)
  all_goals
    have h := byteWindow_spec 10 0 10 (by decide)
    simp only [Pure.spotWholeFile]
    simp at h
    grind

prove_correct spotEmptyWindowAtFileStart by
  velvet_vcgen [spotEmptyWindowAtFileStart] with (expose_names; try finish)
  all_goals
    have h := byteWindow_spec 10 0 0 (by decide)
    simp only [Pure.spotEmptyWindowAtFileStart]
    simp at h
    grind

prove_correct spotWindowStartingAtFileEnd by
  velvet_vcgen [spotWindowStartingAtFileEnd] with (expose_names; try finish)
  all_goals
    have h := byteWindow_spec 10 10 12 (by decide)
    simp only [Pure.spotWindowStartingAtFileEnd]
    simp at h
    grind

prove_correct spotWindowEndingWhereItStarts by
  velvet_vcgen [spotWindowEndingWhereItStarts] with (expose_names; try finish)
  all_goals
    have h := byteWindow_spec 10 4 4 (by decide)
    simp only [Pure.spotWindowEndingWhereItStarts]
    simp at h
    grind

prove_correct spotZeroEndBeforeStart by
  velvet_vcgen [spotZeroEndBeforeStart] with (expose_names; try finish)
  all_goals
    have h := byteWindow_spec 10 5 0 (by decide)
    simp only [Pure.spotZeroEndBeforeStart]
    simp at h
    grind

prove_correct spotNegativeStartCountsFromEnd by
  velvet_vcgen [spotNegativeStartCountsFromEnd] with (expose_names; try finish)
  all_goals
    have h := byteWindow_spec 10 (0 - 3) 10 (by decide)
    simp only [Pure.spotNegativeStartCountsFromEnd]
    simp at h
    grind

prove_correct spotStartOneFileBackIsFileStart by
  velvet_vcgen [spotStartOneFileBackIsFileStart] with (expose_names; try finish)
  all_goals
    have h := byteWindow_spec 10 (0 - 10) 5 (by decide)
    simp only [Pure.spotStartOneFileBackIsFileStart]
    simp at h
    grind

prove_correct spotStartBeforeFileIsFileStart by
  velvet_vcgen [spotStartBeforeFileIsFileStart] with (expose_names; try finish)
  all_goals
    have h := byteWindow_spec 10 (0 - 12) 5 (by decide)
    simp only [Pure.spotStartBeforeFileIsFileStart]
    simp at h
    grind

prove_correct spotNegativeEndCountsFromEnd by
  velvet_vcgen [spotNegativeEndCountsFromEnd] with (expose_names; try finish)
  all_goals
    have h := byteWindow_spec 10 2 (0 - 3) (by decide)
    simp only [Pure.spotNegativeEndCountsFromEnd]
    simp at h
    grind

prove_correct spotNegativeEndAtStartIsEmpty by
  velvet_vcgen [spotNegativeEndAtStartIsEmpty] with (expose_names; try finish)
  all_goals
    have h := byteWindow_spec 10 7 (0 - 3) (by decide)
    simp only [Pure.spotNegativeEndAtStartIsEmpty]
    simp at h
    grind

prove_correct spotNegativeEndBeforeStartIsEmpty by
  velvet_vcgen [spotNegativeEndBeforeStartIsEmpty] with (expose_names; try finish)
  all_goals
    have h := byteWindow_spec 10 8 (0 - 5) (by decide)
    simp only [Pure.spotNegativeEndBeforeStartIsEmpty]
    simp at h
    grind

prove_correct spotEmptyFile by
  velvet_vcgen [spotEmptyFile] with (expose_names; try finish)
  all_goals
    have h := byteWindow_spec 0 0 5 (by decide)
    simp only [Pure.spotEmptyFile]
    simp at h
    grind

prove_correct spotBlankingKeepsLineFeed by
  velvet_vcgen [spotBlankingKeepsLineFeed] with (expose_names; try finish)
  all_goals
    obtain ⟨hs, hb, hk⟩ := blankedBytes_spec #[97, 10, 98, 99] (#[{ start := 0, «end» := 3 }] : Array ByteRange)
    simp only [Pure.spotBlankingKeepsLineFeed]
  · simpa using hs
  · exact (hb _ (by decide) ⟨0, by decide, by decide, by decide⟩ (by decide) (by decide))
  · exact ((hk _ (by decide) (by decide)).trans (by decide))
  · exact (hb _ (by decide) ⟨0, by decide, by decide, by decide⟩ (by decide) (by decide))
  · exact ((hk _ (by decide) (by decide)).trans (by decide))

prove_correct spotBlankingKeepsCarriageReturn by
  velvet_vcgen [spotBlankingKeepsCarriageReturn] with (expose_names; try finish)
  all_goals
    obtain ⟨hs, hb, hk⟩ := blankedBytes_spec #[13, 10, 120] (#[{ start := 0, «end» := 3 }] : Array ByteRange)
    simp only [Pure.spotBlankingKeepsCarriageReturn]
  · simpa using hs
  · exact ((hk _ (by decide) (by decide)).trans (by decide))
  · exact ((hk _ (by decide) (by decide)).trans (by decide))
  · exact (hb _ (by decide) ⟨0, by decide, by decide, by decide⟩ (by decide) (by decide))

prove_correct spotBlankingStopsAtLastByte by
  velvet_vcgen [spotBlankingStopsAtLastByte] with (expose_names; try finish)
  all_goals
    obtain ⟨hs, hb, hk⟩ := blankedBytes_spec #[97, 98] (#[{ start := 1, «end» := 10 }] : Array ByteRange)
    simp only [Pure.spotBlankingStopsAtLastByte]
  · simpa using hs
  · exact ((hk _ (by decide) (by decide)).trans (by decide))
  · exact (hb _ (by decide) ⟨0, by decide, by decide, by decide⟩ (by decide) (by decide))

prove_correct spotNoRangesChangeNothing by
  velvet_vcgen [spotNoRangesChangeNothing] with (expose_names; try finish)
  all_goals
    obtain ⟨hs, hb, hk⟩ := blankedBytes_spec #[97, 98] (#[] : Array ByteRange)
    simp only [Pure.spotNoRangesChangeNothing]
  · simpa using hs
  · exact ((hk _ (by decide) (by decide)).trans (by decide))
  · exact ((hk _ (by decide) (by decide)).trans (by decide))

prove_correct spotEarlierOffsetFirst by
  velvet_vcgen [spotEarlierOffsetFirst] with (expose_names; try finish)
  all_goals
    simp only [Pure.spotEarlierOffsetFirst]
    exact (compareBytes_spec 4 9).1 (by decide)

prove_correct spotEqualOffsetsTie by
  velvet_vcgen [spotEqualOffsetsTie] with (expose_names; try finish)
  all_goals
    simp only [Pure.spotEqualOffsetsTie]
    exact (compareBytes_spec 9 9).2.1 (by decide)

prove_correct spotLaterOffsetLast by
  velvet_vcgen [spotLaterOffsetLast] with (expose_names; try finish)
  all_goals
    simp only [Pure.spotLaterOffsetLast]
    exact (compareBytes_spec 9 4).2.2 (by decide)
