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
