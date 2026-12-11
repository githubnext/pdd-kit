import «toolset-rules.def»
import «toolset-rules.spec»

set_option velvet.semantics.termination "total"

open VerusToolsetRules

prove_correct tripleOf by
  velvet_vcgen [tripleOf] with finish [Pure.tripleOf]

prove_correct bundleOf by
  velvet_vcgen [bundleOf] with finish [Pure.bundleOf]

prove_correct isLineSpace by
  velvet_vcgen [isLineSpace] with finish

prove_correct trimmedEnd by
  velvet_vcgen [trimmedEnd] with finish

prove_correct headerOf by
  velvet_vcgen [headerOf] with finish

prove_correct isKeyChar by
  velvet_vcgen [isKeyChar] with finish

prove_correct keyEnd by
  velvet_vcgen [keyEnd] with finish

prove_correct keyOf by
  velvet_vcgen [keyOf] with finish

prove_correct valueOf by
  velvet_vcgen [valueOf] with finish

prove_correct headerAfter by
  velvet_vcgen [headerAfter] with finish

prove_correct sectionEnd by
  velvet_vcgen [sectionEnd] with finish

prove_correct lastValue by
  velvet_vcgen [lastValue] with finish

prove_correct valueIn by
  velvet_vcgen [valueIn] with finish

prove_correct hexFrom by
  velvet_vcgen [hexFrom] with finish

prove_correct isSha256 by
  velvet_vcgen [isSha256] with finish

prove_correct sectionOf by
  velvet_vcgen [sectionOf] with finish

prove_correct availableIn by
  velvet_vcgen [availableIn] with finish

prove_correct urlIn by
  velvet_vcgen [urlIn] with finish

prove_correct hashIn by
  velvet_vcgen [hashIn] with finish

prove_correct listedIn by
  velvet_vcgen [listedIn] with finish

prove_correct renamedIn by
  velvet_vcgen [renamedIn] with finish

prove_correct needName by
  velvet_vcgen [needName] with finish

prove_correct needTarget by
  velvet_vcgen [needTarget] with finish

prove_correct lookup by
  velvet_vcgen [lookup] with expose_names
  all_goals (try simp only [Bool.and_eq_true, decide_eq_true_eq] at h_loop)
  all_goals (try simp only [Bool.and_eq_true, decide_eq_true_eq, not_and, not_lt] at h_done_with_2)
  all_goals (try simp only [ensures_1] at if_cond)
  all_goals (try simp only [ensures_1] at if_cond_1)
  all_goals first
    | omega
    | (intro hf; simp at hf; done)
    | (rw [headerAfter_zero])
    | (rw [lastValue_empty])
    | (rw [headerAfter_succ lines header i h_loop]; simp [if_cond]; done)
    | (rw [headerAfter_succ lines header i h_loop]; simp [if_cond]; exact invariant_2)
    | (have := headerAfter_le lines header i; omega)
    | (rw [lastValue_succ lines key lo m invariant_7 h_loop.2]; simp [if_cond_1, ensures_1_1])
    | (rw [lastValue_succ lines key lo m invariant_7 h_loop.2]; simp [if_cond_1]; first | exact invariant_10 | exact invariant_11)
    | (have hi' : i = lines.size := by omega
       subst hi'
       unfold Pure.valueIn
       simp [← invariant_2, if_cond]
       done)
    | (have hl := headerAfter_le lines header i
       by_cases ho : «open» = true
       · have := (invariant_5 ho).1
         omega
       · have h6 := invariant_6 ho
         have := sectionEnd_ge lines lo (by omega)
         have := sectionEnd_le lines lo
         omega)
    | (have hm : m = hi := by
         by_contra hne
         have := h_done_with_2 (by omega)
         omega
       have hj : j = lines.size := by omega
       have hhi : hi = Pure.sectionEnd lines lo := by
         by_cases ho : «open» = true
         · obtain ⟨h1, h2⟩ := invariant_5 ho
           rw [hj, sectionEnd_end] at h2
           omega
         · exact invariant_6 ho
       have hi' : i = lines.size := by omega
       subst hi'
       unfold Pure.valueIn
       simp [← invariant_2, if_cond, ← hhi, ← hm, invariant_10, invariant_11])
    | simpa using h_loop
    | (intro _
       have h := (invariant_5 if_cond_1).2
       rw [← h, sectionEnd_here lines j h_loop (by simpa [ensures_1] using if_cond_2)])
    | (intro ho
       obtain ⟨h1, h2⟩ := invariant_5 ho
       refine ⟨h1, ?_⟩
       rw [← sectionEnd_step lines j h_loop (by simpa [ensures_1] using if_cond_2)]
       exact h2)
    | (intro ho; exact absurd ho if_cond_1)

prove_correct renamed by
  velvet_vcgen [renamed] with expose_names
  all_goals (simp_all [Pure.renamedIn])

prove_correct archiveOf by
  velvet_vcgen [archiveOf] with expose_names
  all_goals (simp_all [Pure.listedIn, Pure.availableIn, Pure.urlIn, Pure.hashIn, Pure.sectionOf, decide_eq_false_iff_not] <;> grind)

prove_correct componentName by
  velvet_vcgen [componentName] with expose_names
  all_goals (subst_vars; simp_all [Pure.needName])

prove_correct toolchainArchives by
  velvet_vcgen [toolchainArchives] with expose_names
  all_goals (try simp only [Bool.and_eq_true, decide_eq_true_eq] at h_loop)
  all_goals (try simp only [Bool.and_eq_true, decide_eq_true_eq, not_and] at h_done_with)
  all_goals (try subst ensures_1)
  all_goals (try subst ensures_1_1)
  all_goals first
    | omega
    | (simp_all; done)
    -- the listed branch: the archive is pushed after the ones before it
    | (intro hs j hj
       obtain ⟨h5n, h5u, h5h⟩ := invariant_5 hs
       rw [push_get, push_get, push_get]
       by_cases hjk : j < k
       · simp only [h5n, h5u, h5h, hjk, ite_true]
         exact invariant_6 hs j hjk
       · have hjk' : j = k := by omega
         subst hjk'
         simp [h5n, h5u, h5h]
         exact ⟨(ensures_4 if_cond_1).1, (ensures_4 if_cond_1).2⟩)
    | (intro hs j hj
       by_cases hjk : j < k
       · exact invariant_7 hs j hjk
       · have hjk' : j = k := by omega
         subst hjk'
         exact ensures_3.mp if_cond_1)
    | (intro hs
       obtain ⟨ha, hb, hc⟩ := invariant_5 hs
       simp [ha, hb, hc]
       done)
    -- the other branch: the first component the manifest doesn't list
    | (intro hs
       by_contra hna
       have := ensures_2.mpr hna
       rw [this] at hs
       simp at hs)
    -- after the loop
    | (rcases invariant_2 with h | h | h <;> simp [h] <;> done)
    | exact invariant_3
    | simpa using h_loop
    | (have hfp : found = pinned := by simpa using if_cond
       constructor
       · intro h
         rcases invariant_2 with h' | h' | h' <;> simp [h'] at h
       · intro h
         exact absurd hfp h)
    | (intro hs
       have hk : k = 6 := by
         by_contra hne
         exact h_done_with (by omega) hs
       obtain ⟨ha, hb, hc⟩ := invariant_5 hs
       subst hk
       exact ⟨ha, hb, hc⟩)
    | (intro hs j hj
       have hk : k = 6 := by
         by_contra hne
         exact h_done_with (by omega) hs
       exact invariant_6 hs j (by omega))
    | (intro hs
       exact invariant_8 (by rcases hs with h | h <;> simp [h]))
    | (intro hs
       exact invariant_11 (by rcases hs with h | h <;> simp [h]))
    | (intro _
       constructor
       · intro hs j hj
         have hk : k = 6 := by
           by_contra hne
           exact h_done_with (by omega) hs
         exact invariant_7 hs j (by omega)
       · intro hall
         by_contra hs
         obtain ⟨hf6, hnl, _⟩ := invariant_8 hs
         have := hall failed.toNat (by omega)
         exact hnl (by simpa [Int.toNat_of_nonneg invariant_3] using this))

prove_correct spotTriples by
  velvet_vcgen [spotTriples] with expose_names
  all_goals (simp (config := { decide := true }) at * <;> simp_all)

prove_correct spotBundles by
  velvet_vcgen [spotBundles] with expose_names
  all_goals (simp (config := { decide := true }) at * <;> simp_all)

prove_correct spotLookups by
  velvet_vcgen [spotLookups] with expose_names
  all_goals (simp (config := { decide := true }) [Pure.valueIn, Pure.headerAfter, Pure.sectionEnd, Pure.lastValue, Pure.headerOf, Pure.keyOf, Pure.valueOf, Pure.trimmedEnd, Pure.keyEnd] at * <;> simp_all <;> decide)

set_option maxHeartbeats 4000000 in
prove_correct spotArchives by
  velvet_vcgen [spotArchives] with expose_names
  all_goals (simp (config := { decide := true }) [Pure.valueIn, Pure.headerAfter, Pure.sectionEnd, Pure.lastValue, Pure.headerOf, Pure.keyOf, Pure.valueOf, Pure.trimmedEnd, Pure.keyEnd, Pure.availableIn, Pure.urlIn, Pure.hashIn, Pure.listedIn, Pure.isSha256, Pure.hexFrom, Pure.sectionOf] at * <;> simp_all <;> decide)

prove_correct spotUnpinnedManifest by
  velvet_vcgen [spotUnpinnedManifest] with expose_names
  all_goals simp_all

prove_correct spotFirstMissing by
  velvet_vcgen [spotFirstMissing] with expose_names
  all_goals
    have hl : Pure.listedIn #["[pkg.cargo.target.t]", "available = true"] (Pure.sectionOf (Pure.needName #["[pkg.cargo.target.t]", "available = true"] 0) (Pure.needTarget "t" 0)) = false := by
      simp (config := { decide := true }) [Pure.valueIn, Pure.headerAfter, Pure.headerOf, Pure.trimmedEnd, Pure.availableIn, Pure.listedIn, Pure.sectionOf, Pure.needName, Pure.needTarget]
    have ha : Pure.availableIn #["[pkg.cargo.target.t]", "available = true"] (Pure.sectionOf (Pure.needName #["[pkg.cargo.target.t]", "available = true"] 0) (Pure.needTarget "t" 0)) = false := by
      simp (config := { decide := true }) [Pure.valueIn, Pure.headerAfter, Pure.headerOf, Pure.trimmedEnd, Pure.availableIn, Pure.sectionOf, Pure.needName, Pure.needTarget]
    have hnh : a.status ≠ "hash" := by
      intro h
      exact absurd rfl (ensures_3.mp h)
    have hnl : a.status ≠ "listed" := by
      intro h
      have := (ensures_5 rfl).mp h 0 (by omega)
      simp only [Nat.cast_zero] at this
      rw [hl] at this
      simp at this
    have hfail : a.status = "unavailable" ∨ a.status = "unlisted" := by
      rcases ensures_1 with h | h | h | h
      · exact absurd h hnh
      · exact absurd h hnl
      · exact Or.inl h
      · exact Or.inr h
    obtain ⟨h6, hnot, hbefore⟩ := ensures_8 hfail
    have hf0 : a.failed = 0 := by
      by_contra hne
      have := hbefore 0 (by simp only [Nat.cast_zero]; omega)
      simp only [Nat.cast_zero] at this
      rw [hl] at this
      simp at this
    have hnu : a.status ≠ "unlisted" := by
      intro h
      have := (ensures_10 h).2
      rw [hf0, ha] at this
      simp at this
    have hn := ensures_11 hfail
    rw [hf0] at hn
    first
      | (rcases hfail with h | h
         · exact h
         · exact absurd h hnu)
      | exact hf0
      | (rw [hn]; simp [Pure.needName])
