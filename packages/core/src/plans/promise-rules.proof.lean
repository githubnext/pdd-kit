import «promise-rules.def»
import «promise-rules.spec»

open PromiseRules

set_option velvet.semantics.termination "total"
set_option maxHeartbeats 1000000

prove_correct firstStarts by
  velvet_vcgen [firstStarts] with (expose_names)
  all_goals (try simp only [natCast_eq_cast] at *)
  all_goals (try first | assumption | omega | (simp; done))
  case ensures_3 =>
    intro k hk hkn hne
    have hke : k < e := by omega
    exact invariant_5 k hk hke hne
  case ensures_4 =>
    intro k j hjk hkn hj hf
    have hke : k < e := by omega
    exact invariant_6 k j hjk hke hj hf
  case termination =>
    have h1 : (e : ℤ) ≤ n := h_loop
    have h2 : (fits.size : ℤ) = n := require_2
    have h3 : e < fits.size + 1 := by omega
    exact Nat.sub_lt_sub_left h3 (Nat.lt_succ_self e)
  case invariant_2 =>
    have h1 : (e : ℤ) ≤ n := h_loop
    have h3 : ((e + 1 : ℕ) : ℤ) ≤ n + 1 := by omega
    exact h3
  case invariant_3 => simp [invariant_3]
  case invariant_4 => rw [push_get_lt _ _ 0 (by omega)]; exact invariant_4
  case invariant_5 =>
    intro k hk hke hne
    have hs : s = e := by omega
    by_cases hk' : k < e
    · have hget : («from».push first)[k]! = «from»[k]! := push_get_lt _ _ k (by omega)
      rw [hget] at hne ⊢
      obtain ⟨h1, h2, h3, h4⟩ := invariant_5 k hk hk' hne
      have hidx : («from»[k]!).toNat < «from».size := by omega
      rw [push_get_lt _ _ _ hidx]
      exact ⟨h1, h2, h3, h4⟩
    · have hke' : k = «from».size := by omega
      rw [push_get_eq _ _ k hke'] at hne ⊢
      obtain ⟨h1, h2, h3, h4, _⟩ := invariant_9 hne
      have hidx : first.toNat < «from».size := by omega
      rw [push_get_lt _ _ _ hidx]
      have hk_e : k = e := by omega
      rw [hk_e]
      exact ⟨h1, by omega, h3, h4⟩
  case invariant_6 =>
    intro k j hjk hke hj hf
    have hs : s = e := by omega
    rw [push_get_lt _ _ j (by omega)] at hj
    by_cases hk' : k < e
    · rw [push_get_lt _ _ k (by omega)]
      exact invariant_6 k j hjk hk' hj hf
    · have hk_e : k = e := by omega
      rw [hk_e] at hf
      rw [push_get_eq _ _ k (by omega)]
      by_cases hf1 : first = -1
      · exact absurd ⟨hj, hf⟩ (invariant_8 hf1 j (by omega))
      · obtain ⟨_, _, _, _, h5⟩ := invariant_9 hf1
        refine ⟨hf1, ?_⟩
        by_contra hlt
        exact h5 j (by omega) ⟨hj, hf⟩
  case invariant_9 =>
    intro _
    simp only [Bool.and_eq_true, decide_eq_true_eq] at if_cond
    obtain ⟨⟨hf1, hs1⟩, hs2⟩ := if_cond
    refine ⟨by omega, by omega, by simpa using hs1, by simpa using hs2, ?_⟩
    intro j hj
    exact invariant_8 hf1 j (by omega)
  case invariant_8 =>
    intro hf1 j hj
    by_cases hjs : j < s
    · exact invariant_8 hf1 j hjs
    · have hj' : j = s := by omega
      rw [hj']
      intro ⟨h1, h2⟩
      exact if_cond (by simp [hf1, h1, h2])
  case invariant_9 =>
    intro hf1
    obtain ⟨h1, h2, h3, h4, h5⟩ := invariant_9 hf1
    exact ⟨h1, by omega, h3, h4, h5⟩

prove_correct cutsOf by
  velvet_vcgen [cutsOf] with (expose_names)
  all_goals (try simp only [natCast_eq_cast] at *)
  all_goals (try first | assumption | omega | (simp; done))
  case invariant_5 => simp; omega
  case termination =>
    have h1 : ((cuts.size : ℕ) : ℤ) + k ≤ n + 1 := invariant_5
    have h2 : ((«from».size : ℕ) : ℤ) = n + 1 := require_2
    have h3 : cuts.size < «from».size := by omega
    simp only [Array.size_push]
    omega
  case invariant_1 =>
    have hr := require_5 k.toNat (by omega) (by omega) invariant_3
    exact hr.1
  case invariant_2 =>
    have hr := require_5 k.toNat (by omega) (by omega) invariant_3
    have := hr.2.1
    omega
  case invariant_3 =>
    have hr := require_5 k.toNat (by omega) (by omega) invariant_3
    exact hr.2.2
  case invariant_5 =>
    have hr := require_5 k.toNat (by omega) (by omega) invariant_3
    have := hr.2.1
    have h1 : ((cuts.size : ℕ) : ℤ) + k ≤ n + 1 := invariant_5
    simp only [Array.size_push]
    push_cast
    omega
  case invariant_6 => rw [push_get_lt _ _ 0 (by omega)]; exact invariant_6
  case invariant_8 =>
    have hr := require_5 k.toNat (by omega) (by omega) invariant_3
    intro i hi
    simp only [Array.size_push] at hi
    by_cases hic : i + 1 < cuts.size
    · rw [push_get_lt _ _ (i + 1) hic, push_get_lt _ _ i (by omega)]
      exact invariant_8 i hic
    · have hi' : i + 1 = cuts.size := by omega
      rw [push_get_eq _ _ (i + 1) hi', push_get_lt _ _ i (by omega)]
      have hlast : cuts[i]! = k := by
        have hi2 : i = cuts.size - 1 := by omega
        rw [hi2]; exact invariant_7
      rw [hlast]
      have := hr.2.1
      exact ⟨rfl, by omega⟩

prove_correct anyRun by
  velvet_vcgen [anyRun] with (expose_names)
  all_goals (try simp only [natCast_eq_cast] at *)
  all_goals (try first | assumption | omega | (simp; done))
  case ensures_1 =>
    have h1 : (s : ℤ) ≤ n := invariant_1
    have h2 : ¬ (s : ℤ) < n := h_done_with
    rw [invariant_2]
    constructor
    · rintro ⟨j, k, _, hjk, hk, h⟩; exact ⟨j, k, hjk, hk, h⟩
    · rintro ⟨j, k, hjk, hk, h⟩
      have hk' : (k : ℤ) ≤ n := hk
      exact ⟨j, k, by omega, hjk, hk, h⟩
  case invariant_5 =>
    rw [invariant_2]
    constructor
    · intro h; exact Or.inl h
    · rintro (h | ⟨k, h1, h2, _⟩)
      · exact h
      · exfalso; omega
  case termination =>
    have h1 : (s : ℤ) < n := h_loop
    have h2 : (hits.size : ℤ) = n := require_2
    exact Nat.sub_lt_sub_left (by omega) (Nat.lt_succ_self s)
  case invariant_2 =>
    have h1 : (e : ℤ) ≤ n + 1 := invariant_4
    have h2 : ¬ (e : ℤ) ≤ n := h_done_with
    rw [invariant_5]
    constructor
    · rintro (⟨j, k, hj, hjk, hk, h⟩ | ⟨k, hsk, hke, h⟩)
      · exact ⟨j, k, by omega, hjk, hk, h⟩
      · exact ⟨s, k, by omega, hsk, by omega, h⟩
    · rintro ⟨j, k, hj, hjk, hk, h⟩
      have hk' : (k : ℤ) ≤ n := hk
      by_cases hjs : j < s
      · exact Or.inl ⟨j, k, hjs, hjk, hk, h⟩
      · have hjs' : j = s := by omega
        rw [hjs'] at hjk h
        exact Or.inr ⟨k, hjk, by omega, h⟩
  case termination =>
    have h1 : (e : ℤ) ≤ n := h_loop_1
    have h2 : (hits.size : ℤ) = n := require_2
    exact Nat.sub_lt_sub_left (by omega) (Nat.lt_succ_self e)
  case invariant_4 =>
    have h1 : (e : ℤ) ≤ n := h_loop_1
    have h3 : ((e + 1 : ℕ) : ℤ) ≤ n + 1 := by omega
    exact h3
  case invariant_5 =>
    simp only [true_iff]
    exact Or.inr ⟨e, by omega, Nat.lt_succ_self e, if_cond⟩
  case termination =>
    have h1 : (e : ℤ) ≤ n := h_loop_1
    have h2 : (hits.size : ℤ) = n := require_2
    exact Nat.sub_lt_sub_left (by omega) (Nat.lt_succ_self e)
  case invariant_4 =>
    have h1 : (e : ℤ) ≤ n := h_loop_1
    have h3 : ((e + 1 : ℕ) : ℤ) ≤ n + 1 := by omega
    exact h3
  case invariant_5 =>
    rw [invariant_5]
    constructor
    · rintro (h | ⟨k, h1, h2, h3⟩)
      · exact Or.inl h
      · exact Or.inr ⟨k, h1, by omega, h3⟩
    · rintro (h | ⟨k, h1, h2, h3⟩)
      · exact Or.inl h
      · by_cases hke : k < e
        · exact Or.inr ⟨k, h1, hke, h3⟩
        · have hke' : k = e := by omega
          rw [hke'] at h3
          exact absurd h3 if_cond

prove_correct bestIndex by
  velvet_vcgen [bestIndex] with (expose_names)
  all_goals (try simp only [natCast_eq_cast] at *)
  all_goals (try first | assumption | omega | (simp; done))
  case ensures_2 =>
    intro _
    refine ⟨invariant_3, by omega, ?_, invariant_6⟩
    intro j hj
    exact invariant_5 j (by omega)
  case invariant_5 =>
    intro j hj
    simp only [Int.toNat_natCast]
    by_cases hji : j < i
    · have hP := (require_2 j (by omega)).1
      have hQ := (require_2 best.toNat (by omega)).1
      have hR := (require_2 i (by omega)).1
      exact Int.le_of_lt (share_step _ _ _ _ _ _ hP hQ hR (invariant_5 j hji) if_cond_1)
    · have hj' : j = i := by omega
      rw [hj']
  case invariant_6 =>
    intro j hj
    simp only [Int.toNat_natCast]
    have hji : j < i := by omega
    have hP := (require_2 j (by omega)).1
    have hQ := (require_2 best.toNat (by omega)).1
    have hR := (require_2 i (by omega)).1
    exact share_step _ _ _ _ _ _ hP hQ hR (invariant_5 j hji) if_cond_1
  case invariant_5 =>
    intro j hj
    by_cases hji : j < i
    · exact invariant_5 j hji
    · have hj' : j = i := by omega
      rw [hj']
      exact Int.not_lt.mp if_cond_1

prove_correct isSpaceIn by
  velvet_vcgen [isSpaceIn] with (expose_names)
  unfold Pure.isSpaceIn
  simp

prove_correct isWordChar by
  velvet_vcgen [isWordChar] with (expose_names)
  unfold Pure.isWordChar
  simp

prove_correct runEnd by
  velvet_vcgen [runEnd] with (expose_names)
  all_goals (try simp only [natCast_eq_cast] at *)
  all_goals (try first | assumption | omega | (simp; done))
  case ensures_3 => intro k hk hki; exact invariant_3 k hk (by omega)
  case ensures_4 =>
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h_done_with
    by_cases hl : i < text.length
    · exact Or.inr (fun h => h_done_with ⟨hl, h⟩)
    · left; omega
  case termination =>
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h_loop
    omega
  case invariant_2 =>
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h_loop
    omega
  case invariant_3 =>
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h_loop
    intro k hk hki
    by_cases hlt : k < i
    · exact invariant_3 k hk hlt
    · have hki' : k = i := by omega
      subst hki'
      exact h_loop.2

prove_correct spaceEnd by
  velvet_vcgen [spaceEnd] with (expose_names)
  all_goals (try simp only [natCast_eq_cast] at *)
  all_goals (try first | assumption | omega | (simp; done))
  all_goals first
    | (intro k hk hki; exact invariant_3 k hk (by omega))
    | (rcases invariant_5 h_done_with with h | h
       · left; omega
       · right; exact h)
    | (have := invariant_4 h_loop; rw [h_loop]; split <;> simp <;> omega)
    | (have := invariant_4 h_loop; omega)
    | (intro k hk hki
       by_cases hlt : k < i
       · exact invariant_3 k hk hlt
       · have hki' : k = i := by omega
         subst hki'
         exact (isSpaceIn_iff _ _).mpr (ensures_1.mp if_cond))
    | (intro h; left; have := invariant_4 h_loop; simp at h; omega)
    | (intro h; left; simp at h; omega)
    | (simp [h_loop]; done)
    | (intro _; right; intro h; exact if_cond (ensures_1.mpr ((isSpaceIn_iff _ _).mp h)))
    | (have := invariant_4 h_loop; split <;> omega)

prove_correct blockCut by
  velvet_vcgen [blockCut] with (expose_names)
  all_goals (try simp only [natCast_eq_cast] at *)
  all_goals (try first | assumption | omega | (simp; done))
  all_goals
    rcases ensures_4 with h | h
    · omega
    · by_contra hlt
      have h1 : a = 1 := by omega
      rw [h1] at h
      exact h require_2

prove_correct contractEnd by
  velvet_vcgen [contractEnd] with (expose_names)
  all_goals (try simp only [natCast_eq_cast] at *)
  all_goals (try first | assumption | omega | (simp; done))
  all_goals
    have hw : a_1 = Pure.isWordChar (JSString.slice trimmed (a + 8) (a + 9)) := by
      rw [Bool.eq_iff_iff, ensures_1_1, isWordChar_iff]
    have ha : ((a.toNat : Nat) : Int) = a := by omega
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at if_cond
    refine ⟨a.toNat, by omega, by omega, ?_, ?_, ?_, ?_⟩
    · intro k hk hks; exact ensures_3 k hk (by omega)
    · rcases ensures_4 with h | h
      · left; omega
      · right; rw [ha]; exact h
  · intro _ _; rw [ha]
  · intro hn
    exfalso
    apply hn
    rw [ha]
    refine ⟨if_cond.1, ?_⟩
    rcases if_cond.2 with h | h
    · left; omega
    · right; rw [← hw, h]; simp
  · intro h1 h2
    exfalso
    apply if_cond
    rw [ha] at h1 h2
    refine ⟨h1, ?_⟩
    rcases h2 with h | h
    · left; omega
    · right; rw [hw]; simpa using h
  · intro _; trivial

prove_correct commentCut by
  velvet_vcgen [commentCut] with (expose_names)
  all_goals (try simp only [natCast_eq_cast] at *)
  all_goals (try simp only [Bool.and_eq_true, decide_eq_true_eq, not_and, not_not] at *)
  all_goals (try first | assumption | omega | (simp; done))
  all_goals (try (intro h; exact absurd h if_cond))
  all_goals (try (intro h; exact absurd if_cond h))
  -- A line that opens with `//@`.
  case require_1 => exact (prefix3 _ if_cond_1.2).1
  case require_2 => exact if_cond_1.2
  all_goals first
    -- the branches' own prefixes and styles rule the other clauses out
    | (intro _ hs h3; exact absurd h3 (if_cond_1 hs))
    | (intro _ hs h2; exact absurd h2 (if_cond_2 hs))
    | (intro _ hs h; exact absurd h (if_cond_3 hs))
    | (intro _ hs h; exact absurd h (if_cond_4 hs))
    | (intro _ hs h; exact absurd h (if_cond_5 hs))
    | (intro _ _ _ h; exact absurd if_cond_1.2 h)
    | (intro _ hs; have := if_cond_1.1; omega)
    | (intro _ hs; have := if_cond_2.1; omega)
    | (intro _ hs; have := if_cond_3.1; omega)
    | (intro _ hs; have := if_cond_4.1; omega)
    | (intro _ hs; have := if_cond_5.1; omega)
    | (intro _ _ h; have h2 := (prefix3 _ if_cond_1.2).2; rw [h2] at h; exact absurd h (by decide))
    | (intro _ _ h; rw [if_cond_2.2] at h; exact absurd h (by decide))
    | (intro _ _ h; rw [if_cond_3.2] at h; exact absurd h (by decide))
    | (intro _ _ h; rw [if_cond_4.2] at h; exact absurd h (by decide))
    | (intro _ _ h; rw [if_cond_5.2] at h; exact absurd h (by decide))
    | (intro _ h; exact absurd (Or.inl (prefix3 _ if_cond_1.2).2) (h if_cond_1.1))
    | (intro _ h; exact absurd (Or.inl if_cond_2.2) (h if_cond_2.1))
    | (intro _ h; exact absurd (Or.inr if_cond_3.2) (h if_cond_3.1))
    | (intro _ _ h; exact absurd (Or.inl if_cond_4.2) (h if_cond_4.1))
    | (intro _ _ h; exact absurd (Or.inr if_cond_5.2) (h if_cond_5.1))
    | (intro _ _ _; exact ⟨ensures_1, ensures_2, ensures_3, ensures_4, ensures_5, ensures_6, ensures_7⟩)
    | skip
  -- A `//@` line: the annotation's own reading, through `contractEnd`'s contract.
  case ensures_2 =>
    intro _ _ _
    obtain ⟨s, h1, h2, h3, h4, h5, h6⟩ := ensures_1
    have hc : JSString.slice trimmed (↑s) (↑s + 8) = "contract" ∧
        (s + 8 = trimmed.length ∨ ¬Pure.isWordChar (JSString.slice trimmed (↑s + 8) (↑s + 9)) = true) := by
      by_contra hc
      have := h6 (fun hs ho => hc ⟨hs, ho⟩)
      omega
    exact ⟨trivial, s, h1, h2, h3, h4, by simp only [true_iff]; exact hc, fun _ => ⟨h5 hc.1 hc.2, trivial⟩⟩
  case ensures_2 =>
    intro _ _ _
    obtain ⟨s, h1, h2, h3, h4, h5, h6⟩ := ensures_1
    refine ⟨trivial, s, h1, h2, h3, h4, ⟨fun h => absurd h (by decide), fun hc => ?_⟩, fun h => absurd h (by decide)⟩
    have := h5 hc.1 hc.2
    omega
  -- A `/*` line, a `\*` line and a `(*` line open with their two marks.
  case require_1 =>
    obtain ⟨h1, _, _⟩ := prefix2 trimmed '/' '*' (if_cond_3.2.trans (by decide))
    omega
  case require_2 =>
    obtain ⟨_, _, h3⟩ := prefix2 trimmed '/' '*' (if_cond_3.2.trans (by decide))
    exact h3.trans (by decide)
  case require_1 =>
    obtain ⟨h1, _, _⟩ := prefix2 trimmed '\\' '*' (if_cond_4.2.trans (by decide))
    omega
  case require_1 =>
    obtain ⟨h1, _, _⟩ := prefix2 trimmed '(' '*' (if_cond_5.2.trans (by decide))
    omega
  case require_2 =>
    obtain ⟨_, _, h3⟩ := prefix2 trimmed '(' '*' (if_cond_5.2.trans (by decide))
    exact h3.trans (by decide)
  -- A `//` line: the slashes `runEnd` reads, and one `!` after them.
  case ensures_3 =>
    intro _ _ _ _
    obtain ⟨hl, h01, h12⟩ := prefix2 trimmed '/' '/' (if_cond_2.2.trans (by decide))
    have ha2 : 2 ≤ a := by
      rcases ensures_4 with h | h
      · omega
      · by_contra hlt
        rcases (show a = 0 ∨ a = 1 by omega) with e | e
        · exact h (by rw [e]; exact h01.trans (by decide))
        · exact h (by rw [e]; exact h12.trans (by decide))
    have e : ((a.toNat : ℕ) : ℤ) = a := by omega
    refine ⟨trivial, trivial, trivial, a.toNat, by omega, by omega, fun k hk => ensures_3 k (by omega) (by omega), ?_, ?_⟩
    · rcases ensures_4 with h | h
      · left; omega
      · right; rw [e]; exact h
    · by_cases hc : JSString.slice trimmed a (a + 1) = "!" <;> simp [hc, e]
  -- A `\*` line: the stars `runEnd` reads after the backslash.
  case ensures_6 =>
    intro _ _ _
    obtain ⟨hl, _, h12⟩ := prefix2 trimmed '\\' '*' (if_cond_4.2.trans (by decide))
    refine ⟨trivial, trivial, trivial, ?_, ensures_2, ensures_3, ensures_4⟩
    rcases ensures_4 with h | h
    · omega
    · by_contra hlt
      have e : a = 1 := by omega
      exact h (by rw [e]; exact h12.trans (by decide))
