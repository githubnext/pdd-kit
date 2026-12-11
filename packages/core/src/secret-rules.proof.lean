import «secret-rules.def»
import «secret-rules.spec»

set_option velvet.semantics.termination "total"

open SecretRules

prove_correct occurrenceReach by
  velvet_vcgen [occurrenceReach] with (expose_names; try finish)

prove_correct coveredBy by
  velvet_vcgen [coveredBy] with (expose_names; try finish)

set_option maxHeartbeats 4000000 in
prove_correct maskedUnits by
  velvet_vcgen [maskedUnits] with (expose_names; try finish)
  all_goals (try simp only [natCastInt] at *)
  -- A unit that isn't covered: `units ++ #[text[i]]`, and `at` takes its size.
  · intro p hp
    rcases Nat.lt_or_ge p (i + 1) with hlt | hge
    · rw [push_getElem!_lt «at» _ p (by omega)]
      have := invariant_5 p (by omega)
      simp only [Array.size_append, List.size_toArray, List.length_cons, List.length_nil]
      constructor <;> (push_cast; omega)
    · rw [show p = «at».size by omega, push_getElem!_eq]
      simp only [Array.size_append, List.size_toArray, List.length_cons, List.length_nil]
      constructor <;> (push_cast; omega)
  · intro p hp hc
    rcases Nat.lt_or_ge p i with hlt | hge
    · rw [push_getElem!_lt «at» _ (p + 1) (by omega), push_getElem!_lt «at» _ p (by omega)]
      obtain ⟨h1, h2⟩ := invariant_8 p hlt hc
      have b1 := invariant_5 p (by omega)
      have b2 := invariant_5 (p + 1) (by omega)
      refine ⟨h1, ?_⟩
      rw [append_getElem!_lt units _ («at»[p]!).toNat (by omega)]
      exact h2
    · have hpi : p = i := by omega
      subst hpi
      rw [show p + 1 = «at».size by omega, push_getElem!_eq, push_getElem!_lt «at» _ p (by omega), invariant_4]
      simp only [Array.size_append, List.size_toArray, List.length_cons, List.length_nil]
      refine ⟨(by push_cast; omega), ?_⟩
      rw [show (↑units.size : Int).toNat = units.size + 0 by simp, append_getElem!_ge units _ (units.size + 0) (by omega) (by simp)]
      simp
  · intro _ h0
    rcases Nat.eq_zero_or_pos i with hi | hi
    · subst hi; simp_all
    · rw [push_getElem!_lt «at» _ 1 (by omega)]
      obtain ⟨h1, h2⟩ := invariant_9 hi h0
      have b1 := invariant_5 1 (by omega)
      refine ⟨h1, fun j hj => ?_⟩
      rw [append_getElem!_lt units _ j (by omega)]
      exact h2 j hj
  · intro p hp hc hc1
    rcases Nat.lt_or_ge (p + 1) i with hlt | hge
    · rw [push_getElem!_lt «at» _ (p + 2) (by omega), push_getElem!_lt «at» _ (p + 1) (by omega)]
      obtain ⟨h1, h2⟩ := invariant_10 p hlt hc hc1
      have b1 := invariant_5 (p + 1) (by omega)
      have b2 := invariant_5 (p + 2) (by omega)
      refine ⟨h1, fun j hj => ?_⟩
      rw [append_getElem!_lt units _ («at»[p + 1]! + ↑j).toNat (by omega)]
      exact h2 j hj
    · have : p + 1 = i := by omega
      subst this; simp_all
  -- The first unit of a covered run: `units ++ mask`.
  · intro p hp
    rcases Nat.lt_or_ge p (i + 1) with hlt | hge
    · rw [push_getElem!_lt «at» _ p (by omega)]
      have := invariant_5 p (by omega)
      simp only [Array.size_append]
      constructor <;> (push_cast; omega)
    · rw [show p = «at».size by omega, push_getElem!_eq]
      simp only [Array.size_append]
      constructor <;> (push_cast; omega)
  · intro p hp hc
    rcases Nat.lt_or_ge p i with hlt | hge
    · rw [push_getElem!_lt «at» _ (p + 1) (by omega), push_getElem!_lt «at» _ p (by omega)]
      obtain ⟨h1, h2⟩ := invariant_8 p hlt hc
      have b1 := invariant_5 p (by omega)
      have b2 := invariant_5 (p + 1) (by omega)
      refine ⟨h1, ?_⟩
      rw [append_getElem!_lt units _ («at»[p]!).toNat (by omega)]
      exact h2
    · have hpi : p = i := by omega
      subst hpi; simp_all
  · intro _ h0
    rcases Nat.eq_zero_or_pos i with hi | hi
    · subst hi
      have hu : units.size = 0 := by have h4 := invariant_4; have h3 := invariant_3; omega
      rw [show 1 = «at».size by omega, push_getElem!_eq]
      simp only [Array.size_append, hu]
      refine ⟨by simp, fun j hj => ?_⟩
      rw [show j = units.size + j by omega, append_getElem!_ge units _ (units.size + j) (by omega) (by omega)]
      simp [hu]
    · rw [push_getElem!_lt «at» _ 1 (by omega)]
      obtain ⟨h1, h2⟩ := invariant_9 hi h0
      have b1 := invariant_5 1 (by omega)
      refine ⟨h1, fun j hj => ?_⟩
      rw [append_getElem!_lt units _ j (by omega)]
      exact h2 j hj
  · intro p hp hc hc1
    rcases Nat.lt_or_ge (p + 1) i with hlt | hge
    · rw [push_getElem!_lt «at» _ (p + 2) (by omega), push_getElem!_lt «at» _ (p + 1) (by omega)]
      obtain ⟨h1, h2⟩ := invariant_10 p hlt hc hc1
      have b1 := invariant_5 (p + 1) (by omega)
      have b2 := invariant_5 (p + 2) (by omega)
      refine ⟨h1, fun j hj => ?_⟩
      rw [append_getElem!_lt units _ («at»[p + 1]! + ↑j).toNat (by omega)]
      exact h2 j hj
    · have hpi : p + 1 = i := by omega
      subst hpi
      rw [show p + 1 + 1 = «at».size by omega, push_getElem!_eq, push_getElem!_lt «at» _ (p + 1) (by omega), invariant_4]
      simp only [Array.size_append]
      refine ⟨(by push_cast; omega), fun j hj => ?_⟩
      rw [show ((↑units.size : Int) + ↑j).toNat = units.size + j by omega, append_getElem!_ge units _ (units.size + j) (by omega) (by omega)]
      simp
  -- A later unit of a covered run: nothing written.
  · intro p hp
    rcases Nat.lt_or_ge p (i + 1) with hlt | hge
    · rw [push_getElem!_lt «at» _ p (by omega)]
      exact invariant_5 p (by omega)
    · rw [show p = «at».size by omega, push_getElem!_eq]
      constructor <;> omega
  · intro p hp hc
    rcases Nat.lt_or_ge p i with hlt | hge
    · rw [push_getElem!_lt «at» _ (p + 1) (by omega), push_getElem!_lt «at» _ p (by omega)]
      exact invariant_8 p hlt hc
    · have hpi : p = i := by omega
      subst hpi; simp_all

prove_correct hasControlUnit by
  velvet_vcgen [hasControlUnit] with (expose_names; try finish)

prove_correct headerRefusal by
  velvet_vcgen [headerRefusal]
  all_goals (expose_names; unfold Pure.headerRefusal; cases hasOrigin <;> cases isUrl <;> cases loopback <;> cases proxied <;> cases control <;> by_cases h0 : origin = bound <;> by_cases h1 : protocol = "https:" <;> by_cases h2 : protocol = "http:" <;> simp_all)

prove_correct bindRefusal by
  velvet_vcgen [bindRefusal]
  all_goals (expose_names; unfold Pure.bindRefusal; cases hasOrigin <;> cases alone <;> cases isUrl <;> cases bare <;> cases loopback <;> by_cases h1 : protocol = "https:" <;> by_cases h2 : protocol = "http:" <;> simp_all)

prove_correct spotOverlappingFound by
  velvet_vcgen [spotOverlappingFound] with (expose_names; try finish)
  have hs : a.size = 3 := by simpa using ensures_1
  have h0 := ensures_2 0 (by decide) (by decide) (by decide)
  have h1 := ensures_2 1 (by decide) (by decide) (by decide)
  have h2 := ensures_3 2 (by decide) (by decide)
  simp only [hs, ite_true]
  simp at h0 h1
  rw [h0, h1, h2]; rfl

prove_correct spotPartialNotFound by
  velvet_vcgen [spotPartialNotFound] with (expose_names; try finish)

prove_correct spotCoveredReach by
  velvet_vcgen [spotCoveredReach] with (expose_names; try finish)
  · decide
  · simp at ensures_1; simp_all
  · have e0 := ensures_2 0 (by decide)
    have e1 := ensures_2 1 (by decide)
    have e2 := ensures_2 2 (by decide)
    have e3 := ensures_2 3 (by decide)
    have c0 : a[0]! = false := by
      cases h : a[0]!
      · rfl
      · exact absurd (e0.mp h) (by decide)
    have c1 : a[1]! = true := e1.mpr (Or.inr ⟨1, by decide, by decide⟩)
    have c2 : a[2]! = true := e2.mpr (Or.inr ⟨1, by decide, by decide⟩)
    have c3 : a[3]! = false := by
      cases h : a[3]!
      · rfl
      · exact absurd (e3.mp h) (by decide)
    simp [c0, c1, c2, c3]

prove_correct spotRunOneMask by
  velvet_vcgen [spotRunOneMask] with (expose_names; try finish)
  · decide
  · simp only [natCastInt] at *
    have h1 := (ensures_4 0 (by decide) (by decide)).1
    have h2 := (ensures_6 0 (by decide) (by decide) (by decide)).1
    have h3 := ensures_7 1 (by decide) (by decide) (by decide)
    have h4 := (ensures_4 3 (by decide) (by decide)).1
    have hm : (#[42] : Array Int).size = 1 := rfl
    simp only [hm, Nat.reduceAdd] at h1 h2 h3 h4
    have e3 : a.at[4]! = ↑a.units.size := by simpa using ensures_3
    have e2 := ensures_2
    try simp only [natCastInt] at e3 e2 h1 h2 h3 h4
    omega

prove_correct spotKeptAfterMask by
  velvet_vcgen [spotKeptAfterMask] with (expose_names; try finish)
  · decide
  · simp only [natCastInt] at *
    have h1 := (ensures_4 0 (by decide) (by decide)).1
    have h2 := (ensures_6 0 (by decide) (by decide) (by decide)).1
    have h3 := ensures_7 1 (by decide) (by decide) (by decide)
    have h4 := (ensures_4 3 (by decide) (by decide)).1
    have hm : (#[42] : Array Int).size = 1 := rfl
    simp only [hm, Nat.reduceAdd] at h1 h2 h3 h4
    have e3 : a.at[4]! = ↑a.units.size := by simpa using ensures_3
    have e2 := ensures_2
    try simp only [natCastInt] at e3 e2 h1 h2 h3 h4
    have hu : a.units.size = 3 := by omega
    have k3 := (ensures_4 3 (by decide) (by decide)).2
    have a3 : a.at[3]! = 2 := by omega
    rw [a3] at k3
    simp only [hu, ite_true]
    simpa using k3

prove_correct spotCarriageReturnControl by
  velvet_vcgen [spotCarriageReturnControl] with (expose_names; try finish)
  exact ensures_1.mpr ⟨1, by decide, Or.inl (by decide)⟩

prove_correct spotSentToOwnOrigin by
  velvet_vcgen [spotSentToOwnOrigin] with (expose_names; try finish)
  all_goals (simp only [Pure.spotSentToOwnOrigin, Pure.headerRefusal]; decide)

prove_correct spotNoOriginRefused by
  velvet_vcgen [spotNoOriginRefused] with (expose_names; try finish)
  all_goals (simp only [Pure.spotNoOriginRefused, Pure.headerRefusal]; decide)

prove_correct spotLookAlikeRefused by
  velvet_vcgen [spotLookAlikeRefused] with (expose_names; try finish)
  all_goals (simp only [Pure.spotLookAlikeRefused, Pure.headerRefusal]; decide)

prove_correct spotLoopbackProxyRefused by
  velvet_vcgen [spotLoopbackProxyRefused] with (expose_names; try finish)
  all_goals (simp only [Pure.spotLoopbackProxyRefused, Pure.headerRefusal]; decide)

prove_correct spotRebindRefused by
  velvet_vcgen [spotRebindRefused] with (expose_names; try finish)
  all_goals (simp only [Pure.spotRebindRefused, Pure.bindRefusal]; decide)

prove_correct spotPlainHttpNotBound by
  velvet_vcgen [spotPlainHttpNotBound] with (expose_names; try finish)
  all_goals (simp only [Pure.spotPlainHttpNotBound, Pure.bindRefusal]; decide)
