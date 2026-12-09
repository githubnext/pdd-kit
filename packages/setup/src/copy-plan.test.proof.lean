import «copy-plan.test.def»

set_option velvet.semantics.termination "total"

namespace CopyPlanTestProof

abbrev recordFound : Array Found :=
  #[{ name := "a.txt", kind := "file", digestOrTarget := "d1" }, { name := "l", kind := "link", digestOrTarget := "a.txt" },
    { name := ".git", kind := "git", digestOrTarget := "" }, { name := "p", kind := "other", digestOrTarget := "" },
    { name := "u", kind := "unread", digestOrTarget := "" }]

theorem recordFound_distinct :
    ∀ i j : Nat, i < recordFound.size → j < recordFound.size → recordFound[i]!.name = recordFound[j]!.name → i = j := by
  have key : ∀ i < 5, ∀ j < 5, recordFound[i]!.name = recordFound[j]!.name → i = j := by decide
  intro i j hi hj h
  exact key i hi j hj h

theorem spotRecord_eq : Pure.spotRecord = recordEntries recordFound := rfl

abbrev planRecorded : Std.HashMap String String :=
  (((((((∅ : Std.HashMap String String).insert "a.txt" "sha256:d1").insert "l" "link:a.txt").insert "b" "sha256:old").insert
    ".git" "git").insert "p" "other").insert "u" "file")

abbrev planFound : Array Found :=
  #[{ name := "a.txt", kind := "file", digestOrTarget := "d1" }, { name := "l", kind := "link", digestOrTarget := "a.txt" },
    { name := "b", kind := "file", digestOrTarget := "new" }, { name := "c", kind := "file", digestOrTarget := "d3" },
    { name := ".git", kind := "git", digestOrTarget := "" }, { name := "p", kind := "other", digestOrTarget := "" },
    { name := "u", kind := "unread", digestOrTarget := "" }]

theorem planFound_distinct :
    ∀ i j : Nat, i < planFound.size → j < planFound.size → planFound[i]!.name = planFound[j]!.name → i = j := by
  have key : ∀ i < 7, ∀ j < 7, planFound[i]!.name = planFound[j]!.name → i = j := by decide
  intro i j hi hj h
  exact key i hi j hj h

end CopyPlanTestProof

open CopyPlanTestProof

prove_correct spotRecord by
  velvet_vcgen [spotRecord] with (try finish)
  all_goals
    rw [spotRecord_eq]
    obtain ⟨hfile, hlink, hfrom, _, _⟩ := recordEntries_spec recordFound recordFound_distinct
  · exact hfile 0 (by decide) (by decide)
  · exact hlink 1 (by decide) (by decide)
  · intro k hk
    obtain ⟨i, hi, hn, hh⟩ := hfrom k hk
    rw [hn]
    have key : ∀ i < 5, ((recordFound[i]!.kind = "file" ∧ (recordEntries recordFound)[k]!.holds = "sha256:" ++ recordFound[i]!.digestOrTarget) ∨
        (recordFound[i]!.kind = "link" ∧ (recordEntries recordFound)[k]!.holds = "link:" ++ recordFound[i]!.digestOrTarget)) →
        recordFound[i]!.name = "a.txt" ∨ recordFound[i]!.name = "l" := by
      intro i hi
      match i, hi with
      | 0, _ => intro _; left; rfl
      | 1, _ => intro _; right; rfl
      | 2, _ => intro h; simp at h
      | 3, _ => intro h; simp at h
      | 4, _ => intro h; simp at h
    exact key i hi hh

prove_correct spotPlan by
  velvet_vcgen [spotPlan] with (try finish)
  all_goals
    obtain ⟨_, hone, hin, hout, _, _⟩ := planRemoval_spec planRecorded planFound planFound_distinct
  -- a.txt and l are listed with the SHA-256 and the target they have now: removed.
  · exact hin 0 (by decide) (by simp only [planFound, planRecorded, Std.HashMap.contains_insert]; simp)
      (by simp only [planFound, planRecorded, Std.HashMap.get!_insert]; simp)
  · exact hin 1 (by decide) (by simp only [planFound, planRecorded, Std.HashMap.contains_insert]; simp)
      (by simp only [planFound, planRecorded, Std.HashMap.get!_insert]; simp)
  -- b changed, c is unrecorded, and .git, p and u are no file read nor link: kept, and so not removed.
  · exact hout 2 (by decide) (by simp only [planFound, planRecorded, Std.HashMap.get!_insert, Std.HashMap.contains_insert]; simp)
  · exact hout 3 (by decide) (by simp only [planFound, planRecorded, Std.HashMap.get!_insert, Std.HashMap.contains_insert]; simp)
  · exact hout 4 (by decide) (by simp only [planFound, planRecorded, Std.HashMap.get!_insert, Std.HashMap.contains_insert]; simp)
  · exact hout 5 (by decide) (by simp only [planFound, planRecorded, Std.HashMap.get!_insert, Std.HashMap.contains_insert]; simp)
  · exact hout 6 (by decide) (by simp only [planFound, planRecorded, Std.HashMap.get!_insert, Std.HashMap.contains_insert]; simp)
  · exact fun h => (hone 2 (by decide)).mp h (hout 2 (by decide) (by simp only [planFound, planRecorded, Std.HashMap.get!_insert, Std.HashMap.contains_insert]; simp))
  · exact fun h => (hone 3 (by decide)).mp h (hout 3 (by decide) (by simp only [planFound, planRecorded, Std.HashMap.get!_insert, Std.HashMap.contains_insert]; simp))
  · exact fun h => (hone 4 (by decide)).mp h (hout 4 (by decide) (by simp only [planFound, planRecorded, Std.HashMap.get!_insert, Std.HashMap.contains_insert]; simp))
  · exact fun h => (hone 5 (by decide)).mp h (hout 5 (by decide) (by simp only [planFound, planRecorded, Std.HashMap.get!_insert, Std.HashMap.contains_insert]; simp))
  · exact fun h => (hone 6 (by decide)).mp h (hout 6 (by decide) (by simp only [planFound, planRecorded, Std.HashMap.get!_insert, Std.HashMap.contains_insert]; simp))
