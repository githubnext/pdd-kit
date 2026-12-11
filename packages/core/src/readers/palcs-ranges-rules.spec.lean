import «palcs-ranges-rules.types»

/-!
Lemmas for the proofs of `palcs-ranges-rules.ts`: `readBefore` over the first `i + 1` entries takes one step from the
first `i`, never counts more entries than it looks at, and never falls as it looks at more; so a read entry's record slot
and an unread entry's index slot sit below what the loop has pushed so far, and an array a push grew keeps its elements
and adds the new one at its end.
-/

namespace PalcsRangesRules

theorem readBefore_zero (entries : Array RangeEntry) : Pure.readBefore entries 0 = 0 := by
  rw [Pure.readBefore]; simp

theorem readBefore_succ (entries : Array RangeEntry) (i : Nat) (h : i < entries.size) :
    Pure.readBefore entries (i + 1) = Pure.readBefore entries i + (if Pure.entryRead entries[i]! then 1 else 0) := by
  rw [Pure.readBefore]
  have h1 : ¬ (i + 1 < 1 ∨ i + 1 > entries.size) := by omega
  simp only [h1, ↓reduceIte, Nat.add_sub_cancel]

theorem readBefore_succ_le (entries : Array RangeEntry) (i : Nat) (h : i < entries.size) :
    Pure.readBefore entries (i + 1) ≤ Pure.readBefore entries i + 1 := by
  rw [readBefore_succ entries i h]; split <;> omega

theorem readBefore_le (entries : Array RangeEntry) (n : Nat) (h : n ≤ entries.size) : Pure.readBefore entries n ≤ n := by
  induction n with
  | zero => simp [readBefore_zero]
  | succ m ih =>
    have := ih (by omega)
    have := readBefore_succ_le entries m (by omega)
    omega

theorem readBefore_mono (entries : Array RangeEntry) (k i : Nat) (hk : k ≤ i) (hi : i ≤ entries.size) :
    Pure.readBefore entries k ≤ Pure.readBefore entries i := by
  induction i with
  | zero =>
    have : k = 0 := by omega
    subst this; exact Nat.le_refl _
  | succ m ih =>
    by_cases hkm : k = m + 1
    · subst hkm; exact Nat.le_refl _
    · have h1 := ih (by omega) (by omega)
      rw [readBefore_succ entries m (by omega)]
      split <;> omega

/-- From `n` entries to `m`, the count of read ones grows by at most `m - n`. -/
theorem readBefore_grows_at_most (entries : Array RangeEntry) (n m : Nat) (hn : n ≤ m) (hm : m ≤ entries.size) :
    Pure.readBefore entries m ≤ Pure.readBefore entries n + (m - n) := by
  induction m with
  | zero =>
    have : n = 0 := by omega
    subst this; simp
  | succ j ih =>
    by_cases hnj : n = j + 1
    · subst hnj; simp
    · have h1 := ih (by omega) (by omega)
      have h2 := readBefore_succ_le entries j (by omega)
      omega

/-- A read entry before `i` has its record slot below the count of read entries before `i`. -/
theorem read_slot_lt (entries : Array RangeEntry) (k i : Nat) (hk : k < i) (hi : i ≤ entries.size)
    (hr : Pure.entryRead entries[k]! = true) : Pure.readBefore entries k < Pure.readBefore entries i := by
  have h1 := readBefore_succ entries k (by omega)
  have h2 := readBefore_mono entries (k + 1) i (by omega) hi
  simp only [hr, ↓reduceIte] at h1
  omega

/-- An unread entry before `i` has its index slot below the count of unread entries before `i`. -/
theorem unread_slot_lt (entries : Array RangeEntry) (k i : Nat) (hk : k < i) (hi : i ≤ entries.size)
    (hr : Pure.entryRead entries[k]! = false) : k - Pure.readBefore entries k < i - Pure.readBefore entries i := by
  have h1 := readBefore_succ entries k (by omega)
  have h2 := readBefore_grows_at_most entries (k + 1) i (by omega) hi
  have h3 := readBefore_le entries k (by omega)
  simp only [hr, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at h1
  omega

theorem push_get_lt {α : Type} [Inhabited α] (a : Array α) (x : α) (k : Nat) (h : k < a.size) :
    (a.push x)[k]! = a[k]! := by
  rw [getElem!_pos (a.push x) k (by simp; omega), getElem!_pos a k h, Array.getElem_push_lt]

theorem push_get_of_eq {α : Type} [Inhabited α] (a : Array α) (x : α) (k : Nat) (h : k = a.size) :
    (a.push x)[k]! = x := by
  subst h
  rw [getElem!_pos (a.push x) a.size (by simp), Array.getElem_push_eq]

end PalcsRangesRules
