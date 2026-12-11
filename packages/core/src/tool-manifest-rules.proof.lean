import «tool-manifest-rules.def»

set_option velvet.semantics.termination "total"

prove_correct isToolsTag by
  velvet_vcgen [isToolsTag] with finish

prove_correct isCommit by
  velvet_vcgen [isCommit] with finish

prove_correct unlisted by
  velvet_vcgen [unlisted] with finish

prove_correct eachOnce by
  velvet_vcgen [eachOnce] with finish

prove_correct missingParts by
  velvet_vcgen [missingParts] with finish

prove_correct wrongSums by
  velvet_vcgen [wrongSums] with (expose_names; try finish)
  -- The place just found joins the list: it is k, past every place listed before it, and its file is held under another SHA-256.
  intro j hj
  rw [Array.size_push] at hj
  by_cases hjr : j < wrong.size
  · have hget : (wrong.push (k : Int))[j]! = wrong[j]! := by
      rw [getElem!_pos (wrong.push (k : Int)) j (by rw [Array.size_push]; omega), getElem!_pos wrong j hjr,
        Array.getElem_push_lt hjr]
    rw [hget]
    obtain ⟨h0, hlt, h, hh, hs, hf, hd⟩ := invariant_3 j hjr
    exact ⟨h0, lt_of_lt_of_le hlt (by exact_mod_cast Nat.le_succ k), h, hh, hs, hf, hd⟩
  · have hje : j = wrong.size := by omega
    subst hje
    have hget : (wrong.push (k : Int))[wrong.size]! = (k : Int) := by
      rw [getElem!_pos (wrong.push (k : Int)) wrong.size (by rw [Array.size_push]; omega), Array.getElem_push_eq]
    rw [hget]
    obtain ⟨h, hlt, hf, hd⟩ := invariant_11.mp if_cond
    refine ⟨by omega, by exact_mod_cast Nat.lt_succ_self k, h, by omega, by omega, ?_⟩
    simpa using And.intro hf hd
