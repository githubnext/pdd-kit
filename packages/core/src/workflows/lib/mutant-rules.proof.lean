import «mutant-rules.def»

set_option velvet.semantics.termination "total"

namespace MutantRulesProof

theorem toList_slice (s : String) (a b : Int) :
    (JSString.slice s a b).toList = (s.toList.drop a.toNat).take (b.toNat - a.toNat) := by
  simp [JSString.slice]

/-- The text `applied` builds, as characters: the text before the span, the replacement, the text after it. -/
theorem applied_toList (text r : String) (S E : Nat) :
    (Pure.applied text S E r).toList = text.toList.take S ++ r.toList ++ text.toList.drop E := by
  simp only [Pure.applied, String.toList_append, toList_slice, Int.toNat_natCast, Int.toNat_zero, List.drop_zero,
    Nat.sub_zero, ← String.length_toList]
  congr 1
  apply List.take_of_length_le
  simp [List.length_drop]

theorem push_getElem!_lt {α : Type} [Inhabited α] (a : Array α) (x : α) {k : Nat} (h : k < a.size) :
    (a.push x)[k]! = a[k]! := by
  rw [getElem!_pos (a.push x) k (by simp; omega), getElem!_pos a k h, Array.getElem_push_lt]

theorem push_getElem!_size {α : Type} [Inhabited α] (a : Array α) (x : α) :
    (a.push x)[a.size]! = x := by
  rw [getElem!_pos (a.push x) a.size (by simp), Array.getElem_push_eq]

theorem extract_contains_iff {α : Type} [Inhabited α] [BEq α] [LawfulBEq α] (a : Array α) (i : Nat) (x : α) :
    (a.extract 0 i).contains x = true ↔ ∃ p < i, p < a.size ∧ a[p]! = x := by
  rw [Array.contains_iff_mem, Array.mem_iff_getElem]
  constructor
  · rintro ⟨p, hp, hx⟩
    simp only [Array.size_extract] at hp
    refine ⟨p, by omega, by omega, ?_⟩
    rw [Array.getElem_extract] at hx
    rw [getElem!_pos a p (by omega)]
    simpa using hx
  · rintro ⟨p, hp, hpa, hx⟩
    refine ⟨p, by simp [Array.size_extract]; omega, ?_⟩
    rw [Array.getElem_extract]
    rw [getElem!_pos a p hpa] at hx
    simpa using hx

theorem not_in_prefix {ops : Array String} {i : Nat} (h : (!(ops.extract 0 i).contains ops[i]!) = true)
    {p : Nat} (hp : p < i) (hi : i < ops.size) : ops[p]! ≠ ops[i]! := by
  intro heq
  have : (ops.extract 0 i).contains ops[i]! = true := (extract_contains_iff ops i _).mpr ⟨p, hp, by omega, heq⟩
  rw [this] at h
  simp at h

theorem in_prefix {ops : Array String} {i : Nat} (h : ¬(!(ops.extract 0 i).contains ops[i]!) = true) :
    ∃ p < i, ops[p]! = ops[i]! := by
  have hc : (ops.extract 0 i).contains ops[i]! = true := by simpa using h
  obtain ⟨p, hp, _, hx⟩ := (extract_contains_iff ops i _).mp hc
  exact ⟨p, hp, hx⟩

/-! `rest` with `x` inserted at position `pos`, as restByKey builds it. -/

theorem inserted_size (rest : Array Int) (pos : Nat) (x : Int) (h : pos ≤ rest.size) :
    ((rest.extract 0 pos).push x ++ rest.extract pos rest.size).size = rest.size + 1 := by
  simp [Array.size_extract]; omega

theorem inserted_lt (rest : Array Int) (pos : Nat) (x : Int) (h : pos ≤ rest.size) {k : Nat} (hk : k < pos) :
    ((rest.extract 0 pos).push x ++ rest.extract pos rest.size)[k]! = rest[k]! := by
  have hs := inserted_size rest pos x h
  rw [getElem!_pos ((rest.extract 0 pos).push x ++ rest.extract pos rest.size) k (by omega), getElem!_pos rest k (by omega)]
  rw [Array.getElem_append_left (by simp [Array.size_extract]; omega)]
  rw [Array.getElem_push_lt (by simp [Array.size_extract]; omega)]
  simp [Array.getElem_extract]

theorem inserted_at (rest : Array Int) (pos : Nat) (x : Int) (h : pos ≤ rest.size) :
    ((rest.extract 0 pos).push x ++ rest.extract pos rest.size)[pos]! = x := by
  have hs := inserted_size rest pos x h
  rw [getElem!_pos ((rest.extract 0 pos).push x ++ rest.extract pos rest.size) pos (by omega)]
  rw [Array.getElem_append_left (by simp [Array.size_extract]; omega)]
  have : (rest.extract 0 pos).size = pos := by simp [Array.size_extract]; omega
  rw [Array.getElem_push]
  simp [this]

theorem inserted_gt (rest : Array Int) (pos : Nat) (x : Int) (h : pos ≤ rest.size) {k : Nat} (hk1 : pos < k)
    (hk2 : k ≤ rest.size) : ((rest.extract 0 pos).push x ++ rest.extract pos rest.size)[k]! = rest[k - 1]! := by
  have hs := inserted_size rest pos x h
  rw [getElem!_pos ((rest.extract 0 pos).push x ++ rest.extract pos rest.size) k (by omega), getElem!_pos rest (k - 1) (by omega)]
  rw [Array.getElem_append_right (by simp [Array.size_extract]; omega)]
  simp only [Array.getElem_extract, Array.size_push, Array.size_extract]
  congr 1
  omega

theorem mem_of_mem_extract' {a : Array Int} {s e : Nat} {y : Int} (hy : y ∈ a.extract s e) : y ∈ a := by
  obtain ⟨k, hk, rfl⟩ := Array.mem_iff_getElem.mp hy
  simp only [Array.getElem_extract]
  exact Array.getElem_mem _

theorem inserted_mem (rest : Array Int) (pos : Nat) (x y : Int) (h : pos ≤ rest.size) :
    y ∈ (rest.extract 0 pos).push x ++ rest.extract pos rest.size ↔ y ∈ rest ∨ y = x := by
  simp only [Array.mem_append, Array.mem_push]
  constructor
  · rintro ((hy | hy) | hy)
    · exact Or.inl (mem_of_mem_extract' hy)
    · exact Or.inr hy
    · exact Or.inl (mem_of_mem_extract' hy)
  · rintro (hy | hy)
    · obtain ⟨k, hk, rfl⟩ := Array.mem_iff_getElem.mp hy
      by_cases hka : k < pos
      · left; left; exact Array.mem_iff_getElem.mpr ⟨k, by simp [Array.size_extract]; omega, by simp [Array.getElem_extract]⟩
      · right; exact Array.mem_iff_getElem.mpr ⟨k - pos, by simp [Array.size_extract]; omega, by simp [Array.getElem_extract]; congr 1; omega⟩
    · left; right; exact hy

theorem ins_eq (rest : Array Int) (pos : Nat) (x : Int) :
    rest.extract 0 pos ++ { toList := [x] } ++ rest.extract pos rest.size =
      (rest.extract 0 pos).push x ++ rest.extract pos rest.size := by
  rw [Array.push_eq_append]

theorem contains_iff_getElem! (a : Array Int) (y : Int) : a.contains y = true ↔ ∃ k < a.size, a[k]! = y := by
  rw [Array.contains_iff_mem, Array.mem_iff_getElem]
  constructor
  · rintro ⟨k, hk, rfl⟩; exact ⟨k, hk, getElem!_pos a k hk⟩
  · rintro ⟨k, hk, rfl⟩; exact ⟨k, hk, (getElem!_pos a k hk).symm⟩

theorem push_contains_iff (a : Array Int) (x y : Int) : (a.push x).contains y = true ↔ a.contains y = true ∨ y = x := by
  rw [Array.contains_iff_mem, Array.contains_iff_mem, Array.mem_push]

theorem append_getElem!_left {α : Type} [Inhabited α] (a b : Array α) {k : Nat} (h : k < a.size) :
    (a ++ b)[k]! = a[k]! := by
  rw [getElem!_pos (a ++ b) k (by simp; omega), getElem!_pos a k h, Array.getElem_append_left h]

theorem append_getElem!_right {α : Type} [Inhabited α] (a b : Array α) {k : Nat} (h1 : a.size ≤ k)
    (h2 : k < a.size + b.size) : (a ++ b)[k]! = b[k - a.size]! := by
  rw [getElem!_pos (a ++ b) k (by simp; omega), getElem!_pos b (k - a.size) (by omega), Array.getElem_append_right h1]

/-- The head sampledIndices builds lists exactly the order's entries before position max. -/
theorem head_contains_iff (order head : Array Int) (max : Int) (j : Nat) (h1 : j ≤ order.size)
    (h2 : j = 0 ∨ (j : Int) ≤ max) (h3 : head.size = j) (h4 : ∀ k < j, head[k]! = order[k]!)
    (hd : ¬ (j < order.size ∧ (j : Int) + 1 ≤ max)) (x : Int) :
    head.contains x = true ↔ ∃ k < order.size, (k : Int) < max ∧ order[k]! = x := by
  rw [contains_iff_getElem!]
  constructor
  · rintro ⟨k, hk, he⟩
    refine ⟨k, by omega, ?_, by rw [← h4 k (by omega)]; exact he⟩
    rcases h2 with h | h
    · omega
    · omega
  · rintro ⟨k, hk, hkm, he⟩
    have hkj : k < j := by
      by_cases hj : j < order.size
      · have : ¬ ((j : Int) + 1 ≤ max) := fun h => hd ⟨hj, h⟩
        omega
      · omega
    exact ⟨k, by omega, by rw [h4 k hkj]; exact he⟩

end MutantRulesProof

open MutantRulesProof

prove_correct applied by
  velvet_vcgen [applied] with (expose_names; try finish [Pure.applied])
  all_goals
    obtain ⟨S, rfl⟩ := Int.eq_ofNat_of_zero_le require_1
    obtain ⟨E, rfl⟩ := Int.eq_ofNat_of_zero_le (le_trans require_1 require_2)
    have hSE : S ≤ E := by exact_mod_cast require_2
    have hEL : E ≤ text.toList.length := by rw [String.length_toList]; exact_mod_cast require_3
    have hA := applied_toList text replacement S E
    have hR : replacement.toList.length = replacement.length := String.length_toList
    have hT : text.toList.length = text.length := String.length_toList
    have hs : (text.toList.take S).length = S := by simp [List.length_take]; omega
    have hlen : (Pure.applied text S E replacement).length = S + replacement.length + (text.length - E) := by
      rw [← String.length_toList, hA]
      simp only [List.length_append, List.length_take, List.length_drop, hR, hT]
      omega
  · change (((Pure.applied text S E replacement).length : Nat) : Int) = ((text.length : Nat) : Int) - ((E : Int) - (S : Int)) + ((replacement.length : Nat) : Int)
    rw [hlen]
    omega
  · apply String.toList_inj.mp
    rw [toList_slice, toList_slice, hA]
    simp only [Int.toNat_natCast, Int.toNat_zero, List.drop_zero, Nat.sub_zero]
    rw [List.append_assoc, List.take_append_of_le_length (by omega)]
    simp
  · apply String.toList_inj.mp
    rw [toList_slice, hA, show ((S : Int) + (replacement.length : Int)).toNat = S + replacement.length by omega]
    simp only [Int.toNat_natCast]
    rw [List.append_assoc, List.drop_append_of_le_length (by omega), List.drop_of_length_le (by omega)]
    simp [← hR]
  · apply String.toList_inj.mp
    rw [toList_slice, toList_slice, hA, hlen, show ((S : Int) + (replacement.length : Int)).toNat = S + replacement.length by omega]
    simp only [Int.toNat_natCast]
    have h1 : S + replacement.length + (text.length - E) - (S + replacement.length) = text.length - E := by omega
    rw [h1, List.drop_left' (by simp [List.length_append, hs, hR])]

prove_correct operatorFirsts by
  velvet_vcgen [operatorFirsts] with expose_names
  all_goals try (first | assumption | omega | (simp; done))
  -- Every operator has its entry: the loop has read every index.
  · intro p hp
    exact invariant_4 p (by omega)
  -- The inner loop starts with the operator's first index as its best.
  · intro q hq1 hq2 _
    obtain rfl : q = i := by omega
    right
    exact ⟨rfl, le_refl _⟩
  -- Pushing the operator's best keeps every entry an index.
  · intro k hk
    simp only [Array.size_push] at hk
    by_cases hks : k < firsts.size
    · rw [push_getElem!_lt _ _ hks]
      exact invariant_2 k hks
    · obtain rfl : k = firsts.size := by omega
      rw [push_getElem!_size]
      exact ⟨by exact_mod_cast Nat.zero_le best, by exact_mod_cast (by omega : best < operators.size)⟩
  -- Each entry's operator has appeared by now: the new one is index i's.
  · intro k hk
    simp only [Array.size_push] at hk
    by_cases hks : k < firsts.size
    · rw [push_getElem!_lt _ _ hks]
      obtain ⟨p, hp, he⟩ := invariant_3 k hks
      exact ⟨p, by omega, he⟩
    · obtain rfl : k = firsts.size := by omega
      rw [push_getElem!_size, Int.toNat_natCast]
      exact ⟨i, by omega, invariant_12.symm⟩
  -- Every operator read so far has an entry: index i's is the new one.
  · intro p hp
    by_cases hpi : p < i
    · obtain ⟨k, hk, he⟩ := invariant_4 p hpi
      exact ⟨k, by simp; omega, by rw [push_getElem!_lt _ _ hk]; exact he⟩
    · obtain rfl : p = i := by omega
      exact ⟨firsts.size, by simp, by rw [push_getElem!_size, Int.toNat_natCast]; exact invariant_12⟩
  -- No two entries share an operator: index i's operator first appears at i, after every earlier entry's.
  · intro k m hk hm he
    simp only [Array.size_push] at hk hm
    have hold : ∀ k' < firsts.size, operators[(firsts[k']!).toNat]! ≠ operators[i]! := by
      intro k' hk' heq
      obtain ⟨p, hp, hpe⟩ := invariant_3 k' hk'
      exact not_in_prefix if_cond hp h_loop (hpe.trans heq)
    by_cases hks : k < firsts.size <;> by_cases hms : m < firsts.size
    · rw [push_getElem!_lt _ _ hks, push_getElem!_lt _ _ hms] at he
      exact invariant_5 k m hks hms he
    · obtain rfl : m = firsts.size := by omega
      rw [push_getElem!_lt _ _ hks, push_getElem!_size, Int.toNat_natCast, invariant_12] at he
      exact absurd he (hold k hks)
    · obtain rfl : k = firsts.size := by omega
      rw [push_getElem!_lt _ _ hms, push_getElem!_size, Int.toNat_natCast, invariant_12] at he
      exact absurd he.symm (hold m hms)
    · omega
  -- Each entry has its operator's smallest key, the earliest index among equal keys.
  · intro k q hk hq he
    simp only [Array.size_push] at hk
    by_cases hks : k < firsts.size
    · rw [push_getElem!_lt _ _ hks] at he ⊢
      exact invariant_6 k q hks hq he
    · obtain rfl : k = firsts.size := by omega
      rw [push_getElem!_size, Int.toNat_natCast] at he ⊢
      rw [invariant_12] at he
      by_cases hqi : q < i
      · exact absurd he (not_in_prefix if_cond hqi h_loop)
      · rcases invariant_13 q (by omega) (by omega) he with h | ⟨h1, h2⟩
        · left; exact h
        · right; exact ⟨h1, by exact_mod_cast h2⟩
  -- Entries come in the order their operators first appear.
  · intro k m hkm hm
    simp only [Array.size_push] at hm
    by_cases hms : m < firsts.size
    · rw [push_getElem!_lt _ _ (by omega : k < firsts.size), push_getElem!_lt _ _ hms]
      exact invariant_7 k m hkm hms
    · obtain rfl : m = firsts.size := by omega
      rw [push_getElem!_lt _ _ hkm, push_getElem!_size, Int.toNat_natCast, invariant_12]
      obtain ⟨p, hp, hpe⟩ := invariant_3 k hkm
      exact ⟨p, by omega, hpe, fun j hj heq => not_in_prefix if_cond (by omega) h_loop heq⟩
  -- A smaller key of the same operator becomes the best.
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at if_cond_1
    exact if_cond_1.1
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at if_cond_1
    obtain ⟨_, hlt⟩ := if_cond_1
    intro q hq1 hq2 he
    by_cases hqj : q < j
    · rcases invariant_13 q hq1 hqj he with h | ⟨h1, _⟩
      · left; omega
      · left; omega
    · obtain rfl : q = j := by omega
      right
      exact ⟨rfl, le_refl _⟩
  -- Any other index of the operator keeps the best as it was.
  · intro q hq1 hq2 he
    by_cases hqj : q < j
    · exact invariant_13 q hq1 hqj he
    · obtain rfl : q = j := by omega
      have hnot : ¬ (keys[q]! < keys[best]!) := by
        intro hlt
        apply if_cond_1
        simp [he, hlt]
      rcases lt_or_eq_of_le (not_lt.mp hnot) with h | h
      · left; exact h
      · right; exact ⟨h, by omega⟩
  -- An index whose operator appeared earlier adds no entry.
  · intro k hk
    obtain ⟨p, hp, he⟩ := invariant_3 k hk
    exact ⟨p, by omega, he⟩
  · intro p hp
    by_cases hpi : p < i
    · exact invariant_4 p hpi
    · obtain rfl : p = i := by omega
      obtain ⟨p', hp', he'⟩ := in_prefix if_cond
      obtain ⟨k, hk, hke⟩ := invariant_4 p' hp'
      exact ⟨k, hk, hke.trans he'⟩

prove_correct restByKey by
  velvet_vcgen [restByKey] with expose_names
  all_goals try (first | assumption | omega | (simp; done))
  -- At the end every index below keys.length has been read.
  · intro k hk
    obtain ⟨h0, h1, h2⟩ := invariant_4 k hk
    have hi : i = keys.size := by omega
    rw [hi] at h1
    exact ⟨h0, h1, h2⟩
  · intro p hp hn
    exact invariant_5 p (by omega) hn
  -- index counts with i.
  · rw [invariant_2]
    push_cast
    rfl
  -- Inserting index i adds one entry for one index read.
  · dsimp only
    rw [ins_eq, inserted_size _ _ _ invariant_7]
    omega
  -- Inserting index i keeps every entry an index read so far that firsts doesn't hold.
  · dsimp only
    subst invariant_2
    rw [ins_eq]
    have hat := invariant_7
    rw [inserted_size _ _ _ hat]
    intro k hk
    by_cases hk1 : k < «at»
    · rw [inserted_lt _ _ _ hat hk1]
      obtain ⟨a, b, c⟩ := invariant_4 k (by omega)
      exact ⟨a, lt_trans b (by exact_mod_cast Nat.lt_succ_self i), c⟩
    · by_cases hk2 : k = «at»
      · subst hk2
        rw [inserted_at _ _ _ hat]
        exact ⟨by exact_mod_cast Nat.zero_le i, by exact_mod_cast Nat.lt_succ_self i, by simpa using if_cond⟩
      · rw [inserted_gt _ _ _ hat (by omega) (by omega)]
        obtain ⟨a, b, c⟩ := invariant_4 (k - 1) (by omega)
        exact ⟨a, lt_trans b (by exact_mod_cast Nat.lt_succ_self i), c⟩
  -- Every index read so far that firsts doesn't hold is in the rest: index i is the one inserted.
  · dsimp only
    subst invariant_2
    rw [ins_eq]
    intro p hp hn
    rw [Array.contains_iff_mem, inserted_mem _ _ _ _ invariant_7]
    by_cases hpi : p < i
    · left
      exact Array.contains_iff_mem.mp (invariant_5 p hpi hn)
    · right
      obtain rfl : p = i := by omega
      rfl
  -- Index i goes after every entry whose key is no larger and before every entry whose key is larger.
  · dsimp only
    subst invariant_2
    rw [ins_eq]
    have hat := invariant_7
    have hexit : «at» < rest.size → keys[i]! < keys[(rest[«at»]!).toNat]! := by
      intro h
      by_contra hc
      apply h_done_with
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨h, not_lt.mp hc⟩
    have hge : ∀ q, «at» ≤ q → q < rest.size → keys[i]! < keys[(rest[q]!).toNat]! := by
      intro q hq1 hq2
      rcases Nat.eq_or_lt_of_le hq1 with h | h
      · subst h
        exact hexit hq2
      · rcases invariant_6 «at» q h hq2 with h' | ⟨h', _⟩
        · exact lt_trans (hexit (by omega)) h'
        · rw [← h']
          exact hexit (by omega)
    rw [inserted_size _ _ _ hat]
    intro a b hab hb
    by_cases ha : a < «at» <;> by_cases hb' : b < «at»
    · rw [inserted_lt _ _ _ hat ha, inserted_lt _ _ _ hat hb']
      exact invariant_6 a b hab (by omega)
    · by_cases hbe : b = «at»
      · subst hbe
        rw [inserted_lt _ _ _ hat ha, inserted_at _ _ _ hat, Int.toNat_natCast]
        have h1 := invariant_8 a ha
        have h2 := (invariant_4 a (by omega)).2.1
        rcases lt_or_eq_of_le h1 with h | h
        · left; exact h
        · right; exact ⟨h, h2⟩
      · rw [inserted_lt _ _ _ hat ha, inserted_gt _ _ _ hat (by omega) (by omega)]
        exact invariant_6 a (b - 1) (by omega) (by omega)
    · omega
    · by_cases hae : a = «at»
      · subst hae
        rw [inserted_at _ _ _ hat, inserted_gt _ _ _ hat (by omega) (by omega), Int.toNat_natCast]
        left
        exact hge (b - 1) (by omega) (by omega)
      · rw [inserted_gt _ _ _ hat (by omega) (by omega), inserted_gt _ _ _ hat (by omega) (by omega)]
        exact invariant_6 (a - 1) (b - 1) (by omega) (by omega)
  -- The search for i's place moves past entries whose key is no larger.
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at h_loop_1
    omega
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at h_loop_1
    omega
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at h_loop_1
    intro p hp
    by_cases hpa : p < «at»
    · exact invariant_8 p hpa
    · obtain rfl : p = «at» := by omega
      exact h_loop_1.2
  · rw [invariant_2]
    push_cast
    rfl
  -- An index firsts holds is left out.
  · intro k hk
    obtain ⟨a, b, c⟩ := invariant_4 k hk
    exact ⟨a, lt_trans b (by exact_mod_cast Nat.lt_succ_self i), c⟩
  · intro p hp hn
    by_cases hpi : p < i
    · exact invariant_5 p hpi hn
    · obtain rfl : p = i := by omega
      exact absurd (by simpa using if_cond) hn

prove_correct keyOrder by
  velvet_vcgen [keyOrder] with expose_names
  all_goals try (first | assumption | omega | (simp; done))
  -- Every entry is an index: the firsts' are, and the rest's are below keys.length, which is operators.length.
  · intro k hk
    simp only [Array.size_append] at hk
    by_cases hka : k < a.size
    · rw [append_getElem!_left _ _ hka]
      exact ensures_1 k hka
    · rw [append_getElem!_right _ _ (by omega) (by omega)]
      obtain ⟨h0, h1, _⟩ := ensures_1_1 (k - a.size) (by omega)
      exact ⟨h0, by rw [require_1]; exact h1⟩
  -- Every index is listed: among the firsts, or else in the rest.
  · intro i hi
    rw [Array.contains_iff_mem, Array.mem_append, ← Array.contains_iff_mem, ← Array.contains_iff_mem]
    by_cases hf : a.contains (i : Int) = true
    · exact Or.inl hf
    · exact Or.inr (ensures_2_1 i (by omega) hf)
  -- No index is listed twice: the firsts have different operators, the rest leaves the firsts out, and the rest is
  -- strictly ordered.
  · intro x y hxy hy heq
    simp only [Array.size_append] at hy
    by_cases hya : y < a.size
    · rw [append_getElem!_left _ _ (by omega : x < a.size), append_getElem!_left _ _ hya] at heq
      have := ensures_3 x y (by omega) hya (by rw [heq])
      omega
    · rw [append_getElem!_right a a_1 (k := y) (by omega) (by omega)] at heq
      by_cases hxa : x < a.size
      · rw [append_getElem!_left _ _ hxa] at heq
        have hin : a.contains a_1[y - a.size]! = true := (contains_iff_getElem! a _).mpr ⟨x, hxa, heq⟩
        exact (ensures_1_1 (y - a.size) (by omega)).2.2 hin
      · rw [append_getElem!_right a a_1 (k := x) (by omega) (by omega)] at heq
        rcases ensures_3_1 (x - a.size) (y - a.size) (by omega) (by omega) with h | ⟨_, h⟩
        · rw [heq] at h
          exact lt_irrefl _ h
        · rw [heq] at h
          exact lt_irrefl _ h
  -- An operator's second entry comes after the firsts, which hold every operator.
  · intro x y hxy hy heq i hi
    simp only [Array.size_append] at hy
    by_cases hya : y < a.size
    · rw [append_getElem!_left _ _ (by omega : x < a.size), append_getElem!_left _ _ hya] at heq
      have := ensures_3 x y (by omega) hya heq
      omega
    · obtain ⟨k, hk, he⟩ := ensures_2 i hi
      exact ⟨k, by omega, by rw [append_getElem!_left _ _ hk]; exact he⟩

prove_correct sampledIndices by
  velvet_vcgen [sampledIndices] with expose_names
  all_goals try (first | assumption | omega | (simp; done))
  -- At the end every index below order.length has been read.
  · obtain rfl : i = order.size := by omega
    exact invariant_6
  · intro hc p hp
    exact invariant_8 hc p (by omega)
  · obtain rfl : i = order.size := by omega
    exact invariant_10
  -- Picking index i keeps the picks increasing indices read so far.
  · intro k hk
    simp only [Array.size_push] at hk
    by_cases hks : k < picked.size
    · rw [push_getElem!_lt _ _ hks]
      obtain ⟨h0, h1⟩ := invariant_6 k hks
      exact ⟨h0, lt_trans h1 (by exact_mod_cast Nat.lt_succ_self i)⟩
    · obtain rfl : k = picked.size := by omega
      rw [push_getElem!_size]
      exact ⟨by exact_mod_cast Nat.zero_le i, by exact_mod_cast Nat.lt_succ_self i⟩
  · intro a b hab hb
    simp only [Array.size_push] at hb
    by_cases hbs : b < picked.size
    · rw [push_getElem!_lt _ _ (by omega : a < picked.size), push_getElem!_lt _ _ hbs]
      exact invariant_7 a b hab hbs
    · obtain rfl : b = picked.size := by omega
      rw [push_getElem!_lt _ _ hab, push_getElem!_size]
      exact (invariant_6 a hab).2
  · intro hc p hp
    rw [push_contains_iff]
    by_cases hpi : p < i
    · exact Or.inl (invariant_8 hc p hpi)
    · right
      obtain rfl : p = i := by omega
      rfl
  -- With more mutants than max, index i is picked only when the head, the order's first max, lists it.
  · intro hc k hk
    simp only [Array.size_push] at hk
    by_cases hks : k < picked.size
    · rw [push_getElem!_lt _ _ hks]
      exact invariant_9 hc k hks
    · obtain rfl : k = picked.size := by omega
      rw [push_getElem!_size]
      have hin : head.contains (i : Int) = true := by
        have hnot : ¬ ((order.size : Int) ≤ max) := not_le.mpr hc
        simpa [hnot] using if_cond
      have hd : ¬ (j < order.size ∧ (j : Int) + 1 ≤ max) := by simpa using h_done_with
      exact (head_contains_iff order head max j invariant_1 invariant_2 invariant_3 invariant_4 hd _).mp hin
  · intro hc j' hj hjm h0 hlt
    rw [push_contains_iff]
    by_cases hji : order[j']! < (i : Int)
    · exact Or.inl (invariant_10 hc j' hj hjm h0 hji)
    · right
      have h1 : order[j']! < (i : Int) + 1 := by exact_mod_cast hlt
      change _ = ((i : Nat) : Int)
      omega
  -- An index left out is one the head doesn't list.
  · intro k hk
    obtain ⟨h0, h1⟩ := invariant_6 k hk
    exact ⟨h0, lt_trans h1 (by exact_mod_cast Nat.lt_succ_self i)⟩
  · intro hc
    have : decide ((order.size : Int) ≤ max) = true := by simpa using hc
    rw [this] at if_cond
    simp at if_cond
  · intro hc j' hj hjm h0 hlt
    by_cases hji : order[j']! < (i : Int)
    · exact invariant_10 hc j' hj hjm h0 hji
    · have h1 : order[j']! < (i : Int) + 1 := by exact_mod_cast hlt
      have hd : ¬ (j < order.size ∧ (j : Int) + 1 ≤ max) := by simpa using h_done_with
      have hin : head.contains (i : Int) = true :=
        (head_contains_iff order head max j invariant_1 invariant_2 invariant_3 invariant_4 hd _).mpr
          ⟨j', hj, hjm, by omega⟩
      rw [hin] at if_cond
      simp at if_cond
  -- The head takes the order's entries one by one while j + 1 <= max.
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at h_loop
    omega
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at h_loop
    omega
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at h_loop
    right
    push_cast
    exact h_loop.2
  · simp [invariant_3]
  · intro k hk
    by_cases hkj : k < j
    · rw [push_getElem!_lt _ _ (by omega : k < head.size)]
      exact invariant_4 k hkj
    · obtain rfl : k = j := by omega
      rw [← invariant_3, push_getElem!_size]
