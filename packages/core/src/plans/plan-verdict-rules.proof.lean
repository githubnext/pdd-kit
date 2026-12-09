import «plan-verdict-rules.def»

set_option velvet.semantics.termination "total"

namespace PlanVerdictRulesProof

theorem push_getElem!_lt {α : Type} [Inhabited α] (a : Array α) (x : α) {k : Nat} (h : k < a.size) :
    (a.push x)[k]! = a[k]! := by
  rw [getElem!_pos (a.push x) k (by simp; omega), getElem!_pos a k h, Array.getElem_push_lt]

theorem push_getElem!_size {α : Type} [Inhabited α] (a : Array α) (x : α) :
    (a.push x)[a.size]! = x := by
  rw [getElem!_pos (a.push x) a.size (by simp), Array.getElem_push_eq]

end PlanVerdictRulesProof

open PlanVerdictRulesProof

prove_correct planVerdict by
  velvet_vcgen [planVerdict] with finish [Pure.planVerdict]

prove_correct groupKindOf by
  velvet_vcgen [groupKindOf] with finish [Pure.groupKindOf]

prove_correct groupLabelOf by
  velvet_vcgen [groupLabelOf] with finish [Pure.groupLabelOf]

prove_correct sectionReferenceOf by
  velvet_vcgen [sectionReferenceOf] with finish [Pure.sectionReferenceOf]

prove_correct isRefutedTestName by
  velvet_vcgen [isRefutedTestName] with finish [Pure.isRefutedTestName]

prove_correct isTestNameText by
  velvet_vcgen [isTestNameText] with finish [Pure.isTestNameText]

prove_correct namesContracts by
  velvet_vcgen [namesContracts] with (try finish)

prove_correct mergeUnread by
  velvet_vcgen [mergeUnread] with (try finish)
  -- Each contract of second read so far is named: an earlier one keeps its place after the push, and the one just read is
  -- the entry pushed last.
  case invariant_4 =>
    intro i hi
    by_cases hij : i < j
    · obtain ⟨k, hk, he⟩ := invariant_4 i hij
      exact ⟨k, by simp; omega, by rw [push_getElem!_lt _ _ hk]; exact he⟩
    · have hij' : i = j := by omega
      subst hij'
      exact ⟨merged.size, by simp, by rw [push_getElem!_size]⟩
  -- The entry pushed names a contract no earlier entry names: neither first nor an earlier entry of second names it, and
  -- every entry merged holds is one of those.
  case invariant_6 =>
    rename_i f s b1 b2
    intro k hk1 hk2 m hm
    have hsz : (merged.push s[j]!).size = merged.size + 1 := by simp
    have nf : ∀ n < f.size, ¬ f[n]!.contracts = s[j]!.contracts := by
      intro n hn he
      have h1 := ensures_1.mpr ⟨n, by exact_mod_cast hn, he⟩
      simp [h1] at if_cond
    have ns : ∀ n < j, ¬ s[n]!.contracts = s[j]!.contracts := by
      intro n hn he
      have h1 := ensures_1_1.mpr ⟨n, by exact_mod_cast hn, he⟩
      simp [h1] at if_cond
    by_cases hkm : k < merged.size
    · rw [push_getElem!_lt _ _ (by omega : m < merged.size), push_getElem!_lt _ _ hkm]
      exact invariant_6 k hk1 hkm m hm
    · have hk : k = merged.size := by rw [hsz] at hk2; omega
      subst hk
      rw [push_getElem!_lt _ _ hm, push_getElem!_size]
      by_cases hmf : m < f.size
      · rw [invariant_3 m hmf]; exact nf m hmf
      · obtain ⟨i, hi, he, _⟩ := invariant_5 m (by omega) hm
        rw [he]; exact ns i hi

prove_correct boldLabelText by
  velvet_vcgen [boldLabelText] with finish [Pure.boldLabelText]

/-- Every label groupLabelOf writes, set in bold, reads back through the bold label rule and the group rule as its own kind. -/
theorem groupLabel_reads_back (kind : String) (count : Int) (h : kind = "tests" ∨ kind = "spec" ∨ kind = "model") :
    Pure.groupKindOf (Pure.boldLabelText ("**" ++ Pure.groupLabelOf kind count ++ "**")) = kind := by
  rcases h with rfl | rfl | rfl <;> by_cases hc : count > 1 <;>
    simp only [Pure.groupLabelOf, hc, ite_true, ite_false] <;> decide
