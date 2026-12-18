import «metro-map.types»

/-! Lemmas for metro-map.proof.lean: reading an array that grew by a push, and how long a string's slice from 0 is. -/

namespace MetroMap

/-- lsc writes a length compared with an integer as `NatCast.natCast`, which omega reads as a name of its own: this
rewrites it as the cast omega reads. -/
theorem natCast_def (m : Nat) : (@NatCast.natCast Int instNatCastInt m) = ((m : Nat) : Int) := rfl

/-- An element below the end of an array something was pushed onto is the element it held before. -/
theorem push_get_lt {α : Type} [Inhabited α] {xs : Array α} {x : α} {i : Nat} (h : i < xs.size) :
    (xs.push x)[i]! = xs[i]! := by
  have h' : i < (xs.push x).size := by simp; omega
  rw [getElem!_pos (xs.push x) i h', getElem!_pos xs i h, Array.getElem_push_lt h]

/-- The element at the old end of an array something was pushed onto is that thing. -/
theorem push_get_at {α : Type} [Inhabited α] {xs : Array α} {x : α} {i : Nat} (h : i = xs.size) :
    (xs.push x)[i]! = x := by
  subst h
  have h' : xs.size < (xs.push x).size := by simp
  rw [getElem!_pos (xs.push x) xs.size h', Array.getElem_push_eq]

/-- An element of the first part of two arrays put together is that part's element. -/
theorem append_get_lt {α : Type} [Inhabited α] {xs ys : Array α} {i : Nat} (h : i < xs.size) :
    (xs ++ ys)[i]! = xs[i]! := by
  have h' : i < (xs ++ ys).size := by simp; omega
  rw [getElem!_pos (xs ++ ys) i h', getElem!_pos xs i h, Array.getElem_append_left h]

/-- An element of the second part of two arrays put together is that part's element, counted from its start. -/
theorem append_get_ge {α : Type} [Inhabited α] {xs ys : Array α} {i : Nat} (h1 : xs.size ≤ i) (h2 : i < xs.size + ys.size) :
    (xs ++ ys)[i]! = ys[i - xs.size]! := by
  have h' : i < (xs ++ ys).size := by simp; omega
  have h'' : i - xs.size < ys.size := by omega
  rw [getElem!_pos (xs ++ ys) i h', getElem!_pos ys (i - xs.size) h'', Array.getElem_append_right h1]

/-- A string's slice from 0 to `n` is at most `n` characters long. -/
theorem slice_zero_length (s : String) (n : Int) (h : 0 ≤ n) : (JSString.slice s 0 n).length ≤ n.toNat := by
  unfold JSString.slice
  simp only [show ¬ ((0 : Int) < 0) by omega, show ¬ (n < 0) by omega, ↓reduceIte]
  rw [String.length_ofList, List.length_take, List.length_drop, String.length_toList]
  omega

/-- A line cut by a slice from 0 to a bound is no longer than the bound, and every line before it still is. -/
theorem push_slice_bound (xs : Array String) (s : String) (n w : Int) (h0 : 0 ≤ n) (hn : n ≤ w)
    (hall : ∀ m < xs.size, (xs[m]!.length : Int) ≤ w) :
    ∀ m < (xs.push (JSString.slice s 0 n)).size, ((xs.push (JSString.slice s 0 n))[m]!.length : Int) ≤ w := by
  intro m hm
  by_cases h : m < xs.size
  · rw [push_get_lt h]; exact hall m h
  · have hm' : m = xs.size := by simp at hm; omega
    rw [push_get_at hm']
    have := slice_zero_length s n h0
    omega

/-- How many columns metro-rules.ts's shownWidth shows of a natural length: at least 0 and at most the width, or 0. -/
theorem shown_bound (natural width : Int) (h0 : 0 ≤ natural) :
    0 ≤ shownWidth natural width ∧ shownWidth natural width ≤ (if 0 < width then width else 0) := by
  have hs := shownWidth_spec natural width
  obtain ⟨h1, h2⟩ := hs
  by_cases hw : natural ≤ width
  · have := h1 hw; split_ifs <;> omega
  · have := h2 (by omega); split_ifs at this ⊢ <;> omega

/-! The snake: placeSnake's inner loop pushes station `start + slot` as slot `slot` of row `row`. -/

theorem snake_first (rows slots : Array Int) (start row : Int) (slot : Nat)
    (h0 : 0 ≤ start) (h13 : (rows.size : Int) = start + slot) (h14 : (slots.size : Int) = start + slot)
    (h17 : start = 0 → row = 0)
    (h19 : 0 < start ∨ 0 < slot → 0 < rows.size ∧ 0 < slots.size ∧ rows[0]! = 0 ∧ slots[0]! = 0) :
    0 < start ∨ 0 < slot + 1 → 0 < (rows.push row).size ∧ 0 < (slots.push (slot : Int)).size ∧
      (rows.push row)[0]! = 0 ∧ (slots.push (slot : Int))[0]! = 0 := by
  intro _
  refine ⟨by simp, by simp, ?_⟩
  by_cases h : 0 < rows.size
  · have hs : 0 < slots.size := by omega
    rw [push_get_lt h, push_get_lt hs]
    exact (h19 (by omega)).2.2
  · have hr : 0 = rows.size := by omega
    have hs : 0 = slots.size := by omega
    rw [push_get_at hr, push_get_at hs]
    constructor
    · exact h17 (by omega)
    · omega

theorem snake_last (rows slots : Array Int) (start row : Int) (slot : Nat)
    (h13 : (rows.size : Int) = start + slot) (h14 : (slots.size : Int) = start + slot) :
    0 < slot + 1 → 0 < (rows.push row).size ∧ 0 < (slots.push (slot : Int)).size ∧
      (rows.push row)[(rows.push row).size - 1]! = row ∧
      (slots.push (slot : Int))[(slots.push (slot : Int)).size - 1]! = ((slot + 1 : Nat) : Int) - 1 := by
  intro _
  refine ⟨by simp, by simp, ?_⟩
  have hr : (rows.push row).size - 1 = rows.size := by simp
  have hs : (slots.push (slot : Int)).size - 1 = slots.size := by simp
  rw [hr, hs, push_get_at rfl, push_get_at rfl]
  push_cast; omega

theorem snake_before (rows : Array Int) (start row : Int) (slot : Nat)
    (h13 : (rows.size : Int) = start + slot) (h21 : 0 < start → rows[(start - 1).toNat]! = row - 1) :
    0 < start → (rows.push row)[(start - 1).toNat]! = row - 1 := by
  intro h
  have hl : (start - 1).toNat < rows.size := by omega
  rw [push_get_lt hl]
  exact h21 h

theorem snake_steps (rows slots : Array Int) (start row : Int) (slot : Nat)
    (h13 : (rows.size : Int) = start + slot) (h14 : (slots.size : Int) = start + slot)
    (h20 : 0 < slot → 0 < rows.size ∧ 0 < slots.size ∧ rows[rows.size - 1]! = row ∧ slots[slots.size - 1]! = (slot : Int) - 1)
    (h21 : 0 < start → rows[(start - 1).toNat]! = row - 1)
    (h22 : ∀ i : Nat, i + 1 < rows.size → i + 1 < slots.size →
      rows[i + 1]! = rows[i]! ∧ slots[i + 1]! = slots[i]! + 1 ∨ rows[i + 1]! = rows[i]! + 1 ∧ slots[i + 1]! = 0) :
    ∀ i : Nat, i + 1 < (rows.push row).size → i + 1 < (slots.push (slot : Int)).size →
      (rows.push row)[i + 1]! = (rows.push row)[i]! ∧ (slots.push (slot : Int))[i + 1]! = (slots.push (slot : Int))[i]! + 1 ∨
        (rows.push row)[i + 1]! = (rows.push row)[i]! + 1 ∧ (slots.push (slot : Int))[i + 1]! = 0 := by
  intro i hi _
  simp only [Array.size_push] at hi
  have hi' : i < rows.size := by omega
  have hsi : i < slots.size := by omega
  rw [push_get_lt hi', push_get_lt hsi]
  by_cases h : i + 1 < rows.size
  · have hs : i + 1 < slots.size := by omega
    rw [push_get_lt h, push_get_lt hs]
    exact h22 i h hs
  · have hr : i + 1 = rows.size := by omega
    have hs : i + 1 = slots.size := by omega
    rw [push_get_at hr, push_get_at hs]
    by_cases hz : 0 < slot
    · obtain ⟨_, _, h1, h2⟩ := h20 hz
      have e1 : rows.size - 1 = i := by omega
      have e2 : slots.size - 1 = i := by omega
      rw [e1] at h1
      rw [e2] at h2
      left; constructor <;> omega
    · have : (start - 1).toNat = i := by omega
      have h1 := h21 (by omega)
      rw [this] at h1
      right; constructor <;> omega

theorem snake_slots (slots : Array Int) (start perRow size : Int) (slot : Nat)
    (h14 : (slots.size : Int) = start + slot) (hlt : (slot : Int) < size) (hsize : size ≤ perRow)
    (h23 : ∀ i < slots.size, 0 ≤ slots[i]! ∧ slots[i]! < perRow) :
    ∀ i < (slots.push (slot : Int)).size, 0 ≤ (slots.push (slot : Int))[i]! ∧ (slots.push (slot : Int))[i]! < perRow := by
  intro i hi
  simp only [Array.size_push] at hi
  by_cases h : i < slots.size
  · rw [push_get_lt h]; exact h23 i h
  · rw [push_get_at (by omega : i = slots.size)]; omega

theorem snake_rows (rows : Array Int) (row : Int) (h16 : 0 ≤ row) (h24 : ∀ i < rows.size, 0 ≤ rows[i]!) :
    ∀ i < (rows.push row).size, 0 ≤ (rows.push row)[i]! := by
  intro i hi
  simp only [Array.size_push] at hi
  by_cases h : i < rows.size
  · rw [push_get_lt h]; exact h24 i h
  · rw [push_get_at (by omega : i = rows.size)]; exact h16

theorem snake_full (rows slots : Array Int) (start row perRow count : Int) (slot : Nat)
    (h15 : (rows.size : Int) = start + slot) (h16 : (slots.size : Int) = start + slot) (h17 : start < count)
    (h22 : 0 < slot → 0 < rows.size ∧ 0 < slots.size ∧ rows[rows.size - 1]! = row ∧ slots[slots.size - 1]! = (slot : Int) - 1)
    (h23 : 0 < start → rows[(start - 1).toNat]! = row - 1)
    (h27 : 0 < start → start < count → slots[(start - 1).toNat]! = perRow - 1)
    (h28 : ∀ i : Nat, i + 1 < rows.size → i + 1 < slots.size → rows[i + 1]! = rows[i]! + 1 → slots[i]! = perRow - 1) :
    ∀ i : Nat, i + 1 < (rows.push row).size → i + 1 < (slots.push (slot : Int)).size →
      (rows.push row)[i + 1]! = (rows.push row)[i]! + 1 → (slots.push (slot : Int))[i]! = perRow - 1 := by
  intro i hi _ hr
  simp only [Array.size_push] at hi
  have hi' : i < rows.size := by omega
  have hsi : i < slots.size := by omega
  rw [push_get_lt hi'] at hr
  rw [push_get_lt hsi]
  by_cases h : i + 1 < rows.size
  · have hs : i + 1 < slots.size := by omega
    rw [push_get_lt h] at hr
    exact h28 i h hs hr
  · have he : i + 1 = rows.size := by omega
    rw [push_get_at he] at hr
    by_cases hz : 0 < slot
    · obtain ⟨_, _, h1, _⟩ := h22 hz
      have e1 : rows.size - 1 = i := by omega
      rw [e1] at h1
      omega
    · have : (start - 1).toNat = i := by omega
      exact this ▸ h27 (by omega) h17

theorem snake_keep (slots : Array Int) (x : Int) (start perRow count : Int)
    (hs : start ≤ slots.size)
    (h27 : 0 < start → start < count → slots[(start - 1).toNat]! = perRow - 1) :
    0 < start → start < count → (slots.push x)[(start - 1).toNat]! = perRow - 1 := by
  intro h hc
  have hl : (start - 1).toNat < slots.size := by omega
  rw [push_get_lt hl]
  exact h27 h hc

theorem full_keep (rows slots : Array Int) (r s perRow : Int)
    (h : ∀ i : Nat, i + 1 < rows.size → i + 1 < slots.size → rows[i + 1]! = rows[i]! + 1 → slots[i]! = perRow - 1) :
    ∀ i : Nat, i + 1 < rows.size → i + 1 < slots.size → rows[i + 1]! = rows[i]! + 1 → slots[i]! = perRow - 1 := h

/-- A text written `n` times, for a count `n` that is a natural number: the proof tests read it this way. -/
theorem repeated_nat (t : String) (n : Nat) : Pure.repeated t n = String.join (List.replicate n t) := by
  induction n with
  | zero => rw [Pure.repeated]; simp
  | succ n ih =>
    rw [Pure.repeated, if_neg (by omega), show ((n + 1 : Nat) : Int) - 1 = (n : Int) by omega, ih]
    simp [List.replicate_succ]

/-! The lookups: a loop's step, read against the recursive definition it is proven equal to. -/

theorem numberFrom_end (xs : Array Int) (i : Int) (k : Nat) (fb : Int) (h : xs.size ≤ k) :
    Pure.numberFrom xs i k fb = fb := by
  rw [Pure.numberFrom]; simp [show k ≥ xs.size from h]

theorem numberFrom_hit (xs : Array Int) (i : Int) (k : Nat) (fb : Int) (h : k < xs.size) (hk : (k : Int) = i) :
    Pure.numberFrom xs i k fb = xs[k]! := by
  rw [Pure.numberFrom]; simp [show ¬ k ≥ xs.size by omega, hk]

theorem numberFrom_miss (xs : Array Int) (i : Int) (k : Nat) (fb : Int) (h : k < xs.size) (hk : ¬ (k : Int) = i) :
    Pure.numberFrom xs i k fb = Pure.numberFrom xs i (k + 1) fb := by
  rw [Pure.numberFrom]; simp [show ¬ k ≥ xs.size by omega, hk]

theorem textFrom_end (xs : Array String) (i : Int) (k : Nat) (h : xs.size ≤ k) :
    Pure.textFrom xs i k = "" := by
  rw [Pure.textFrom]; simp [show k ≥ xs.size from h]

theorem textFrom_hit (xs : Array String) (i : Int) (k : Nat) (h : k < xs.size) (hk : (k : Int) = i) :
    Pure.textFrom xs i k = xs[k]! := by
  rw [Pure.textFrom]; simp [show ¬ k ≥ xs.size by omega, hk]

theorem textFrom_miss (xs : Array String) (i : Int) (k : Nat) (h : k < xs.size) (hk : ¬ (k : Int) = i) :
    Pure.textFrom xs i k = Pure.textFrom xs i (k + 1) := by
  rw [Pure.textFrom]; simp [show ¬ k ≥ xs.size by omega, hk]

theorem flagFrom_end (xs : Array Bool) (i : Int) (k : Nat) (h : xs.size ≤ k) :
    Pure.flagFrom xs i k = false := by
  rw [Pure.flagFrom]; simp [show k ≥ xs.size from h]

theorem flagFrom_hit (xs : Array Bool) (i : Int) (k : Nat) (h : k < xs.size) (hk : (k : Int) = i) :
    Pure.flagFrom xs i k = xs[k]! := by
  rw [Pure.flagFrom]; simp [show ¬ k ≥ xs.size by omega, hk]

theorem flagFrom_miss (xs : Array Bool) (i : Int) (k : Nat) (h : k < xs.size) (hk : ¬ (k : Int) = i) :
    Pure.flagFrom xs i k = Pure.flagFrom xs i (k + 1) := by
  rw [Pure.flagFrom]; simp [show ¬ k ≥ xs.size by omega, hk]

/-! repeated: a text written no times is empty, and writing it once more adds it at the end. -/

theorem repeated_none (t : String) (n : Int) (h : n ≤ 0) : Pure.repeated t n = "" := by
  rw [Pure.repeated]; simp [h]

theorem repeated_succ (t : String) (m : Nat) : Pure.repeated t ((m : Int) + 1) = t ++ Pure.repeated t m := by
  rw [Pure.repeated, if_neg (by omega), show (m : Int) + 1 - 1 = m by omega]

theorem repeated_snoc (t : String) : ∀ m : Nat, Pure.repeated t ((m : Int) + 1) = Pure.repeated t m ++ t
  | 0 => by
    rw [repeated_succ, repeated_none t ((0 : Nat) : Int) (by omega)]
    simp
  | m + 1 => by
    have ih := repeated_snoc t m
    rw [repeated_succ t m] at ih
    have e : ((m + 1 : Nat) : Int) = (m : Int) + 1 := by push_cast; rfl
    rw [repeated_succ t (m + 1), e, repeated_succ t m, String.append_assoc, ← ih]

/-! A mark and a tone read from their contracts: every status, the four named and any other, has its one value. -/

theorem mark_eq (status : String) (ascii : Bool) (a : String)
    (h1 : status = "done" → a = if ascii = true then "x" else "✓")
    (h2 : status = "now" → a = if ascii = true then "*" else "●")
    (h3 : status = "to-do" → a = if ascii = true then "o" else "○")
    (h5 : ¬status = "done" → ¬status = "now" → ¬status = "to-do" → a = if ascii = true then "!" else "✗") :
    a = Pure.stationMark status ascii := by
  unfold Pure.stationMark
  by_cases d : status = "done"
  · rw [if_pos d]; exact h1 d
  by_cases n : status = "now"
  · rw [if_neg d, if_pos n]; exact h2 n
  by_cases t : status = "to-do"
  · rw [if_neg d, if_neg n, if_pos t]; exact h3 t
  rw [if_neg d, if_neg n, if_neg t]; exact h5 d n t

theorem tone_eq (status : String) (a : String)
    (h1 : status = "done" → a = "d") (h2 : status = "now" → a = "n") (h3 : status = "to-do" → a = "t")
    (h5 : ¬status = "done" → ¬status = "now" → ¬status = "to-do" → a = "s") :
    a = Pure.statusTone status := by
  unfold Pure.statusTone
  by_cases d : status = "done"
  · rw [if_pos d]; exact h1 d
  by_cases n : status = "now"
  · rw [if_neg d, if_pos n]; exact h2 n
  by_cases t : status = "to-do"
  · rw [if_neg d, if_neg n, if_pos t]; exact h3 t
  rw [if_neg d, if_neg n, if_neg t]; exact h5 d n t

/-! The stage tags' searches: a step of tagFrom and of nextTagFrom. -/

theorem tagFrom_end (tags : Array MapTag) (first next : Int) (t : Nat) (h : tags.size ≤ t) :
    Pure.tagFrom tags first next t = false := by
  rw [Pure.tagFrom]; simp [show t ≥ tags.size from h]

theorem tagFrom_hit (tags : Array MapTag) (first next : Int) (t : Nat) (h : t < tags.size)
    (hc : first ≤ tags[t]!.station ∧ tags[t]!.station < next) : Pure.tagFrom tags first next t = true := by
  rw [Pure.tagFrom]; simp [show ¬ t ≥ tags.size by omega, hc]

theorem tagFrom_miss (tags : Array MapTag) (first next : Int) (t : Nat) (h : t < tags.size)
    (hc : ¬(first ≤ tags[t]!.station ∧ tags[t]!.station < next)) :
    Pure.tagFrom tags first next t = Pure.tagFrom tags first next (t + 1) := by
  rw [Pure.tagFrom, if_neg (by omega), if_neg (by simpa using hc)]

theorem nextTagFrom_end (tags : Array MapTag) (rows xs : Array Int) (row x : Int) (u : Nat) (best : Int)
    (h : tags.size ≤ u) : Pure.nextTagFrom tags rows xs row x u best = best := by
  rw [Pure.nextTagFrom]; simp [show u ≥ tags.size from h]

theorem nextTagFrom_step (tags : Array MapTag) (rows xs : Array Int) (row x : Int) (u : Nat) (best : Int)
    (h : u < tags.size) : Pure.nextTagFrom tags rows xs row x u best =
      Pure.nextTagFrom tags rows xs row x (u + 1)
        (if Pure.numberAt rows tags[u]!.station otherStation = row ∧ Pure.numberAt xs tags[u]!.station 0 > x
         then Pure.smaller best (Pure.numberAt xs tags[u]!.station 0) else best) := by
  rw [Pure.nextTagFrom, if_neg (by omega)]
  split_ifs <;> rfl

/-! A text cut to its room, read from cutKeep's contract. -/

theorem cut_eq (text : String) (room : Int) (ascii : Bool) :
    ((text.length : Int) ≤ room → Pure.cut text room ascii = text) ∧
    ((text.length : Int) > room → room ≥ 1 →
      Pure.cut text room ascii = JSString.slice text 0 (if room > 1 then room - 1 else 0) ++ Pure.glyph "ellipsis" ascii) ∧
    ((text.length : Int) > room → room < 1 → Pure.cut text room ascii = "") := by
  have hk := cutKeep_spec (text.length : Int) room
  refine ⟨fun h => ?_, fun h h1 => ?_, fun h h1 => ?_⟩
  · unfold Pure.cut; dsimp only; simp [hk.1 h]
  · unfold Pure.cut
    dsimp only
    rw [hk.2 h]
    split_ifs with e1 e2 <;> first | omega | rfl | (have h0 : text.length = 0 := (by omega); simp [String.length_eq_zero_iff.mp h0])
  · unfold Pure.cut
    dsimp only
    rw [hk.2 h]
    split_ifs with e1 e2 <;> first | omega | rfl | (have h0 : text.length = 0 := (by omega); simp [String.length_eq_zero_iff.mp h0])

/-! The first element of an array built by pushes. -/

theorem push_get_zero {α : Type} [Inhabited α] (xs : Array α) (x : α) (h : 0 < xs.size) :
    (xs.push x)[0]! = xs[0]! := push_get_lt h

theorem empty_push_zero {α : Type} [Inhabited α] (x : α) : ((#[] : Array α).push x)[0]! = x :=
  push_get_at (by simp)

theorem push_get_first {α : Type} [Inhabited α] (xs : Array α) (x : α) :
    (xs.push x)[0]! = if xs.size = 0 then x else xs[0]! := by
  split_ifs with h
  · exact push_get_at (by omega)
  · exact push_get_lt (by omega)

/-! The lookups read by position: element `i` when it is there, else the fallback. -/

theorem numberFrom_eq (xs : Array Int) (i : Int) (fb : Int) :
    ∀ (n k : Nat), xs.size - k = n →
      Pure.numberFrom xs i k fb = if (k : Int) ≤ i ∧ i < xs.size then xs[i.toNat]! else fb := by
  intro n
  induction n with
  | zero =>
    intro k hk
    rw [numberFrom_end _ _ _ _ (by omega)]
    rw [if_neg (by omega)]
  | succ n ih =>
    intro k hk
    by_cases hki : (k : Int) = i
    · rw [numberFrom_hit _ _ _ _ (by omega) hki, if_pos (by omega)]
      congr 1; omega
    · rw [numberFrom_miss _ _ _ _ (by omega) hki, ih (k + 1) (by omega)]
      by_cases hc : (k : Int) ≤ i ∧ i < xs.size
      · rw [if_pos (by omega), if_pos hc]
      · rw [if_neg (by omega), if_neg hc]

theorem numberAt_eq (xs : Array Int) (i : Int) (fb : Int) :
    Pure.numberAt xs i fb = if 0 ≤ i ∧ i < xs.size then xs[i.toNat]! else fb := by
  unfold Pure.numberAt
  rw [numberFrom_eq xs i fb _ 0 rfl]
  simp

theorem textFrom_eq (xs : Array String) (i : Int) :
    ∀ (n k : Nat), xs.size - k = n →
      Pure.textFrom xs i k = if (k : Int) ≤ i ∧ i < xs.size then xs[i.toNat]! else "" := by
  intro n
  induction n with
  | zero =>
    intro k hk
    rw [textFrom_end _ _ _ (by omega)]
    rw [if_neg (by omega)]
  | succ n ih =>
    intro k hk
    by_cases hki : (k : Int) = i
    · rw [textFrom_hit _ _ _ (by omega) hki, if_pos (by omega)]
      congr 1; omega
    · rw [textFrom_miss _ _ _ (by omega) hki, ih (k + 1) (by omega)]
      by_cases hc : (k : Int) ≤ i ∧ i < xs.size
      · rw [if_pos (by omega), if_pos hc]
      · rw [if_neg (by omega), if_neg hc]

theorem textAt_eq (xs : Array String) (i : Int) :
    Pure.textAt xs i = if 0 ≤ i ∧ i < xs.size then xs[i.toNat]! else "" := by
  unfold Pure.textAt
  rw [textFrom_eq xs i _ 0 rfl]
  simp

theorem flagFrom_eq (xs : Array Bool) (i : Int) :
    ∀ (n k : Nat), xs.size - k = n →
      Pure.flagFrom xs i k = if (k : Int) ≤ i ∧ i < xs.size then xs[i.toNat]! else false := by
  intro n
  induction n with
  | zero =>
    intro k hk
    rw [flagFrom_end _ _ _ (by omega)]
    rw [if_neg (by omega)]
  | succ n ih =>
    intro k hk
    by_cases hki : (k : Int) = i
    · rw [flagFrom_hit _ _ _ (by omega) hki, if_pos (by omega)]
      congr 1; omega
    · rw [flagFrom_miss _ _ _ (by omega) hki, ih (k + 1) (by omega)]
      by_cases hc : (k : Int) ≤ i ∧ i < xs.size
      · rw [if_pos (by omega), if_pos hc]
      · rw [if_neg (by omega), if_neg hc]

theorem flagAt_eq (xs : Array Bool) (i : Int) :
    Pure.flagAt xs i = if 0 ≤ i ∧ i < xs.size then xs[i.toNat]! else false := by
  unfold Pure.flagAt
  rw [flagFrom_eq xs i _ 0 rfl]
  simp

/-! One character of a text, read by slice. -/

theorem slice_one (s : String) (i : Nat) (h : i < s.length) :
    JSString.slice s i (i + 1) = String.singleton (s.toList[i]'(by rw [String.length_toList]; exact h)) := by
  have hl : i < s.toList.length := by rw [String.length_toList]; exact h
  unfold JSString.slice
  have h1 : ((if (i : Int) < 0 then max 0 ((s.length : Int) + i) else min (s.length : Int) i).toNat) = i := by
    have : ¬ ((i : Int) < 0) := by omega
    simp only [this, ↓reduceIte]; omega
  have h2 : ((if (i : Int) + 1 < 0 then max 0 ((s.length : Int) + (i + 1)) else min (s.length : Int) (i + 1)).toNat) = i + 1 := by
    have : ¬ ((i : Int) + 1 < 0) := by omega
    simp only [this, ↓reduceIte]; omega
  simp only [h1, h2, Nat.add_sub_cancel_left, List.drop_eq_getElem_cons hl, List.take_succ_cons, List.take_zero]
  apply String.toList_injective
  simp [String.toList_singleton]

/-! The grid's rows and the commands read by position. -/

theorem rowFrom_eq (xs : Array (Array String)) (i : Int) :
    ∀ (n k : Nat), xs.size - k = n →
      Pure.rowFrom xs i k = if (k : Int) ≤ i ∧ i < xs.size then xs[i.toNat]! else #[] := by
  intro n
  induction n with
  | zero => intro k hk; rw [Pure.rowFrom, if_pos (by omega), if_neg (by omega)]
  | succ n ih =>
    intro k hk
    rw [Pure.rowFrom, if_neg (by omega)]
    by_cases hki : (k : Int) = i
    · rw [if_pos hki, if_pos (by omega)]; congr 1; omega
    · rw [if_neg hki, ih (k + 1) (by omega)]
      by_cases hc : (k : Int) ≤ i ∧ i < xs.size
      · rw [if_pos (by omega), if_pos hc]
      · rw [if_neg (by omega), if_neg hc]

theorem ownersFrom_eq (xs : Array (Array Int)) (i : Int) :
    ∀ (n k : Nat), xs.size - k = n →
      Pure.ownersFrom xs i k = if (k : Int) ≤ i ∧ i < xs.size then xs[i.toNat]! else #[] := by
  intro n
  induction n with
  | zero => intro k hk; rw [Pure.ownersFrom, if_pos (by omega), if_neg (by omega)]
  | succ n ih =>
    intro k hk
    rw [Pure.ownersFrom, if_neg (by omega)]
    by_cases hki : (k : Int) = i
    · rw [if_pos hki, if_pos (by omega)]; congr 1; omega
    · rw [if_neg hki, ih (k + 1) (by omega)]
      by_cases hc : (k : Int) ≤ i ∧ i < xs.size
      · rw [if_pos (by omega), if_pos hc]
      · rw [if_neg (by omega), if_neg hc]

theorem commandFrom_eq (xs : Array MapCommand) (i : Int) :
    ∀ (n k : Nat), xs.size - k = n →
      Pure.commandFrom xs i k = if (k : Int) ≤ i ∧ i < xs.size then xs[i.toNat]! else { kind := "start", x := 0, y := 0, text := "", tones := "", «to» := 0, track := false, selected := false } := by
  intro n
  induction n with
  | zero => intro k hk; rw [Pure.commandFrom, if_pos (by omega), if_neg (by omega)]
  | succ n ih =>
    intro k hk
    rw [Pure.commandFrom, if_neg (by omega)]
    by_cases hki : (k : Int) = i
    · rw [if_pos hki, if_pos (by omega)]; congr 1; omega
    · rw [if_neg hki, ih (k + 1) (by omega)]
      by_cases hc : (k : Int) ≤ i ∧ i < xs.size
      · rw [if_pos (by omega), if_pos hc]
      · rw [if_neg (by omega), if_neg hc]

theorem rowAt_eq (g : Array (Array String)) (y : Int) :
    Pure.rowAt g y = if 0 ≤ y ∧ y < g.size then g[y.toNat]! else #[] := by
  unfold Pure.rowAt; rw [rowFrom_eq g y _ 0 rfl]; simp

theorem ownersAt_eq (g : Array (Array Int)) (y : Int) :
    Pure.ownersAt g y = if 0 ≤ y ∧ y < g.size then g[y.toNat]! else #[] := by
  unfold Pure.ownersAt; rw [ownersFrom_eq g y _ 0 rfl]; simp

theorem commandAt_eq (cs : Array MapCommand) (c : Int) :
    Pure.commandAt cs c = if 0 ≤ c ∧ c < cs.size then cs[c.toNat]! else
      { kind := "start", x := 0, y := 0, text := "", tones := "", «to» := 0, track := false, selected := false } := by
  unfold Pure.commandAt; rw [commandFrom_eq cs c _ 0 rfl]; simp

theorem blankAt_eq (xs : Array String) (m : Int) :
    Pure.blankAt xs m = if 0 ≤ m ∧ m < xs.size then (if xs[m.toNat]! = "" then " " else xs[m.toNat]!) else " " := by
  unfold Pure.blankAt
  rw [textAt_eq]
  split_ifs <;> simp_all

theorem cellAt_eq (g : Array (Array String)) (y x : Int) :
    Pure.cellAt g y x = if 0 ≤ y ∧ y < g.size then Pure.blankAt g[y.toNat]! x else " " := by
  unfold Pure.cellAt
  rw [rowAt_eq]
  split_ifs
  · rfl
  · rw [blankAt_eq]; simp

theorem ownerAt_eq (g : Array (Array Int)) (y x : Int) :
    Pure.ownerAt g y x = if 0 ≤ y ∧ y < g.size ∧ 0 ≤ x ∧ x < (g[y.toNat]!).size then (g[y.toNat]!)[x.toNat]! else noStation := by
  unfold Pure.ownerAt; rw [ownersAt_eq, numberAt_eq]
  by_cases hy : 0 ≤ y ∧ y < g.size
  · rw [if_pos hy]
    by_cases hx : 0 ≤ x ∧ x < (g[y.toNat]!).size
    · rw [if_pos hx, if_pos ⟨hy.1, hy.2, hx.1, hx.2⟩]
    · rw [if_neg hx, if_neg (fun h => hx ⟨h.2.2.1, h.2.2.2⟩)]
  · have hn : ¬(0 ≤ y ∧ y < g.size ∧ 0 ≤ x ∧ x < (g[y.toNat]!).size) := fun h => hy ⟨h.1, h.2.1⟩
    simp only [if_neg hy, if_neg hn]
    simp

theorem selectedFrom_end (xs : Array MapStation) (k : Nat) (h : xs.size ≤ k) : Pure.selectedFrom xs k = noStation := by
  rw [Pure.selectedFrom, if_pos (by omega)]

theorem selectedFrom_hit (xs : Array MapStation) (k : Nat) (h : k < xs.size) (hs : xs[k]!.selected = true) :
    Pure.selectedFrom xs k = k := by
  rw [Pure.selectedFrom, if_neg (by omega), if_pos hs]

theorem selectedFrom_miss (xs : Array MapStation) (k : Nat) (h : k < xs.size) (hs : ¬xs[k]!.selected = true) :
    Pure.selectedFrom xs k = Pure.selectedFrom xs (k + 1) := by
  rw [Pure.selectedFrom, if_neg (by omega), if_neg hs]

theorem selectedMoveFrom_end (xs : Array MapMove) (k : Nat) (h : xs.size ≤ k) : Pure.selectedMoveFrom xs k = noStation := by
  rw [Pure.selectedMoveFrom, if_pos (by omega)]

theorem selectedMoveFrom_hit (xs : Array MapMove) (k : Nat) (h : k < xs.size) (hs : xs[k]!.selected = true) :
    Pure.selectedMoveFrom xs k = k := by
  rw [Pure.selectedMoveFrom, if_neg (by omega), if_pos hs]

theorem selectedMoveFrom_miss (xs : Array MapMove) (k : Nat) (h : k < xs.size) (hs : ¬xs[k]!.selected = true) :
    Pure.selectedMoveFrom xs k = Pure.selectedMoveFrom xs (k + 1) := by
  rw [Pure.selectedMoveFrom, if_neg (by omega), if_neg hs]

/-! A cell as a put writes it: never a control character, and a character of a text, which is never empty. -/

theorem plainCell_ok (ch : String) : Pure.isControl (Pure.plainCell ch) = false := by
  unfold Pure.plainCell
  split_ifs with hc
  · decide
  · unfold Pure.isControl; simpa using hc

theorem slice_one_ne (s : String) (k : Nat) (h : k < s.length) : JSString.slice s k (k + 1) ≠ "" := by
  rw [slice_one s k h]
  intro e
  have := congrArg String.length e
  simp at this

theorem plainCell_ne (ch : String) (h : ch ≠ "") : Pure.plainCell ch ≠ "" := by
  unfold Pure.plainCell
  split_ifs
  · decide
  · exact h

theorem cut_of (text : String) (room : Int) (ascii : Bool) (a : String)
    (h1 : (text.length : Int) ≤ room → a = text)
    (h2 : room < (text.length : Int) → 1 ≤ room → a = JSString.slice text 0 (if 1 < room then room - 1 else 0) ++ Pure.glyph "ellipsis" ascii)
    (h3 : room < (text.length : Int) → room < 1 → a = "") : a = Pure.cut text room ascii := by
  have hc := cut_eq text room ascii
  by_cases ha : (text.length : Int) ≤ room
  · rw [h1 ha, hc.1 ha]
  · by_cases hr : 1 ≤ room
    · rw [h2 (by omega) hr, hc.2.1 (by omega) (by omega)]
    · rw [h3 (by omega) (by omega), hc.2.2 (by omega) (by omega)]

theorem plainCell_def (ch : String) : Pure.plainCell ch = if Pure.isControl ch = true then " " else ch := by
  unfold Pure.plainCell Pure.isControl
  simp only [decide_eq_true_eq, ge_iff_le]

theorem paintCode_def (command : MapCommand) (k : Int) :
    Pure.paintCode command k = if command.selected = true then "S" else
      if JSString.slice command.tones k (k + 1) = "S" ∨ JSString.slice command.tones k (k + 1) = "" then " "
      else JSString.slice command.tones k (k + 1) := by
  unfold Pure.paintCode; rfl

/-! A grid with one row replaced: every cell of the other rows is as it was. -/

theorem cellAt_replace (g g' : Array (Array String)) (y : Int) (row : Array String)
    (hs : g'.size = g.size) (he : ∀ i < g'.size, i < g.size → g'[i]! = if (i : Int) = y then row else g[i]!)
    (i m : Int) :
    Pure.cellAt g' i m = if i = y ∧ 0 ≤ i ∧ i < g.size then Pure.blankAt row m else Pure.cellAt g i m := by
  rw [cellAt_eq g', cellAt_eq g]
  by_cases hi : 0 ≤ i ∧ i < g.size
  · have hg := he i.toNat (by omega) (by omega)
    rw [show ((i.toNat : Nat) : Int) = i by omega] at hg
    rw [if_pos ⟨hi.1, by omega⟩, if_pos hi, hg]
    by_cases hy : i = y
    · rw [if_pos hy, if_pos ⟨hy, hi⟩]
    · rw [if_neg hy, if_neg (fun h => hy h.1)]
  · rw [if_neg (fun h => hi ⟨h.1, by omega⟩), if_neg hi, if_neg (fun h => hi h.2)]

theorem ownerAt_replace (g g' : Array (Array Int)) (y : Int) (row : Array Int)
    (hs : g'.size = g.size) (he : ∀ i < g'.size, i < g.size → g'[i]! = if (i : Int) = y then row else g[i]!)
    (i m : Int) :
    Pure.ownerAt g' i m = if i = y ∧ 0 ≤ i ∧ i < g.size then Pure.numberAt row m noStation else Pure.ownerAt g i m := by
  unfold Pure.ownerAt
  by_cases hi : 0 ≤ i ∧ i < g.size
  · have hg := he i.toNat (by omega) (by omega)
    rw [show ((i.toNat : Nat) : Int) = i by omega] at hg
    rw [ownersAt_eq g', ownersAt_eq g, if_pos ⟨hi.1, by omega⟩, if_pos hi, hg]
    by_cases hy : i = y
    · rw [if_pos hy, if_pos ⟨hy, hi⟩]
    · rw [if_neg hy, if_neg (fun h => hy h.1)]
  · rw [ownersAt_eq g', ownersAt_eq g, if_neg (fun h => hi ⟨h.1, by omega⟩), if_neg hi, if_neg (fun h => hi h.2)]

theorem textAt_in (xs : Array String) (m : Nat) (h : m < xs.size) : Pure.textAt xs m = xs[m]! := by
  rw [textAt_eq, if_pos ⟨by omega, by omega⟩]; simp

theorem numberAt_in (xs : Array Int) (m : Nat) (fb : Int) (h : m < xs.size) : Pure.numberAt xs m fb = xs[m]! := by
  rw [numberAt_eq, if_pos ⟨by omega, by omega⟩]; simp

theorem labelTone_of (status : String) (a : String) (h1 : status = "now" → a = "g") (h2 : status = "to-do" → a = "m")
    (h3 : ¬status = "now" → ¬status = "to-do" → a = " ") : a = Pure.labelTone status := by
  unfold Pure.labelTone
  by_cases n : status = "now"
  · rw [if_pos n]; exact h1 n
  by_cases t : status = "to-do"
  · rw [if_neg n, if_pos t]; exact h2 t
  rw [if_neg n, if_neg t]; exact h3 n t

/-! A put leaves the cells outside its text as they were: past the old row's end, a blank. -/

theorem blank_keep (old new : Array String) (m : Nat) (hsz : old.size ≤ new.size)
    (h : m < new.size → new[m]! = if m < old.size then old[m]! else " ") :
    Pure.blankAt new m = Pure.blankAt old m := by
  rw [blankAt_eq, blankAt_eq]
  simp only [Int.toNat_natCast, Int.natCast_nonneg, true_and, Nat.cast_lt]
  by_cases hm : m < new.size
  · rw [h hm]
    by_cases ho : m < old.size <;> simp [hm, ho]
  · have ho : ¬ m < old.size := by omega
    simp [hm, ho]

theorem number_keep (old new : Array Int) (m : Nat) (hsz : old.size ≤ new.size)
    (h : m < new.size → new[m]! = if m < old.size then old[m]! else noStation) :
    Pure.numberAt new m noStation = Pure.numberAt old m noStation := by
  rw [numberAt_eq, numberAt_eq]
  simp only [Int.toNat_natCast, Int.natCast_nonneg, true_and, Nat.cast_lt]
  by_cases hm : m < new.size
  · rw [h hm]
    by_cases ho : m < old.size <;> simp [hm, ho]
  · have ho : ¬ m < old.size := by omega
    simp [hm, ho]

theorem cellAt_row (g : Array (Array String)) (y m : Int) : Pure.cellAt g y m = Pure.blankAt (Pure.rowAt g y) m := rfl

theorem ownerAt_row (g : Array (Array Int)) (y m : Int) : Pure.ownerAt g y m = Pure.numberAt (Pure.ownersAt g y) m noStation := rfl

theorem blankAt_in (xs : Array String) (m : Nat) (h : m < xs.size) :
    Pure.blankAt xs m = if xs[m]! = "" then " " else xs[m]! := by
  rw [blankAt_eq, if_pos ⟨by omega, by omega⟩]; simp

theorem paintCode_S (command : MapCommand) (k : Int) (h : Pure.paintCode command k = "S") : command.selected = true := by
  rw [paintCode_def] at h
  split_ifs at h with h1 h2
  · exact h1
  · exact absurd h (by decide)
  · exact absurd h (fun e => h2 (Or.inl e))

theorem paintCode_ne (command : MapCommand) (k : Int) : Pure.paintCode command k ≠ "" := by
  rw [paintCode_def]
  split_ifs with h1 h2
  · decide
  · decide
  · exact fun e => h2 (Or.inr e)

theorem blankAt_of (xs : Array String) (m : Nat) (h : m < xs.size) (hne : xs[m]! ≠ "") : Pure.blankAt xs m = xs[m]! := by
  rw [blankAt_in _ _ h, if_neg hne]

theorem blankAt_hit (xs : Array String) (m : Nat) (h : Pure.blankAt xs m ≠ " ") : m < xs.size ∧ Pure.blankAt xs m = xs[m]! := by
  rw [blankAt_eq] at h ⊢
  simp only [Int.toNat_natCast, Int.natCast_nonneg, true_and, Nat.cast_lt] at h ⊢
  split_ifs at h ⊢ with h1 h2
  · exact absurd rfl h
  · exact ⟨h1, rfl⟩
  · exact absurd rfl h

theorem numberAt_hit (xs : Array Int) (m : Nat) (v : Int) (hv : 0 ≤ v) (h : Pure.numberAt xs m noStation = v) : m < xs.size ∧ xs[m]! = v := by
  rw [numberAt_eq] at h
  simp only [Int.toNat_natCast, Int.natCast_nonneg, true_and, Nat.cast_lt] at h
  split_ifs at h with h1
  · exact ⟨h1, h⟩
  · simp [noStation] at h; omega

/-- A station's mark is one character a cell shows as it is. -/
theorem mark_cell (status : String) (ascii : Bool) :
    (Pure.stationMark status ascii).length = 1 ∧
      Pure.plainCell (JSString.slice (Pure.stationMark status ascii) 0 1) = Pure.stationMark status ascii ∧
      Pure.stationMark status ascii ≠ " " := by
  unfold Pure.stationMark
  split_ifs <;> decide

/-- A command that is not selected paints its first character in its first tone, when that tone is a status's. -/
theorem tone_code (command : MapCommand) (status : String) (h : ¬command.selected = true)
    (ht : command.tones = Pure.statusTone status) : Pure.paintCode command 0 = Pure.statusTone status := by
  rw [paintCode_def, if_neg h, ht]
  unfold Pure.statusTone
  split_ifs <;> first | rfl | (exfalso; simp_all; done) | (simp_all; done) | (revert ‹_›; decide)

/-- The first selected station, when there is one, is a station. -/
theorem selectedFrom_lt (xs : Array MapStation) :
    ∀ (n k : Nat), xs.size - k = n → 0 ≤ Pure.selectedFrom xs k → Pure.selectedFrom xs k < xs.size := by
  intro n
  induction n with
  | zero =>
    intro k hk h
    rw [selectedFrom_end xs k (by omega)] at h
    simp [noStation] at h
  | succ n ih =>
    intro k hk h
    by_cases hs : xs[k]!.selected = true
    · rw [selectedFrom_hit xs k (by omega) hs]; omega
    · rw [selectedFrom_miss xs k (by omega) hs] at h ⊢
      exact ih (k + 1) (by omega) h

/-- Whether the line reached station `i`, looked for from `k` on, is whether `i` is a station from `k` on not to do. -/
theorem reachedFrom_iff (xs : Array MapStation) (i : Int) :
    ∀ (n k : Nat), xs.size - k = n →
      (Pure.reachedFrom xs i k = true ↔ ((k : Int) ≤ i ∧ i < xs.size ∧ ¬xs[i.toNat]!.status = "to-do")) := by
  intro n
  induction n with
  | zero =>
    intro k hk
    unfold Pure.reachedFrom
    rw [if_pos (by omega)]
    simp only [Bool.false_eq_true, false_iff, not_and]
    intro _ h; omega
  | succ n ih =>
    intro k hk
    unfold Pure.reachedFrom
    rw [if_neg (by omega)]
    by_cases hki : (k : Int) = i
    · rw [if_pos hki]
      have e : i.toNat = k := by omega
      rw [e]
      simp only [decide_eq_true_eq]
      constructor
      · intro h; exact ⟨by omega, by omega, h⟩
      · intro h; exact h.2.2
    · rw [if_neg hki, ih (k + 1) (by omega)]
      constructor
      · intro h; exact ⟨by omega, h.2.1, h.2.2⟩
      · intro h; exact ⟨by omega, h.2.1, h.2.2⟩

theorem reachedAt_iff (xs : Array MapStation) (i : Int) :
    Pure.reachedAt xs i = true ↔ (0 ≤ i ∧ i < xs.size ∧ ¬xs[i.toNat]!.status = "to-do") := by
  unfold Pure.reachedAt
  rw [reachedFrom_iff xs i _ 0 rfl]
  simp

/-- The stage tag Plan, done, at 10 columns: the proof tests' example of both styles keeping the same words. -/
theorem tagText_plan10 (asc : Bool) :
    Pure.tagText { station := 0, name := "Plan", status := "done", done := 1, total := 1 } (labelRoom 10) asc =
      (if asc then "[x] P." else "✓ P…") := by
  have hr : labelRoom 10 = 6 := by rw [labelRoom_spec]; decide
  have m1 := (statusMarkOf_spec "done" false).1 rfl
  have m2 := (statusMarkOf_spec "done" true).1 rfl
  unfold Pure.tagText
  dsimp only
  rw [hr, m1, m2]
  simp only [Bool.false_eq_true, ↓reduceIte]
  have hl : Pure.larger (↑("✓" : String).length) (↑("[x]" : String).length) = 3 := by decide
  rw [hl]
  have c1 := (cut_eq "Plan" (6 - (3 + 1)) asc).2.1 (by decide) (by decide)
  rw [c1]
  cases asc <;> simp only [m1, m2, Pure.glyph, Bool.false_eq_true, ↓reduceIte] <;> decide

/-- A choice's flags pick it: with every flag set exactly at the choice picked, stationsPerRow gives that choice. -/
theorem pick_perRow (fits : Array Bool) (found : Bool) (picked : Int)
    (hf : ∀ k < fits.size, fits[k]! = true ↔ (found = true ∧ perRowChoice k = picked))
    (hex : found = true → ∃ k, k < fits.size ∧ perRowChoice k = picked)
    (hp : ¬found = true → picked = 1) (hge : found = true → 2 ≤ picked) :
    stationsPerRow fits = picked := by
  obtain ⟨s1, s2, s3⟩ := stationsPerRow_spec fits
  by_cases hfound : found = true
  · obtain ⟨k0, hk0, hc0⟩ := hex hfound
    have hfk0 : fits[k0]! = true := (hf k0 hk0).2 ⟨hfound, hc0⟩
    rcases s3 with h1 | ⟨i, hi, hfi, hci⟩
    · exfalso
      have h2 := hge hfound
      exact s2 k0 hk0 (by rw [hc0, h1]; omega) hfk0
    · have := ((hf i hi).1 hfi).2
      omega
  · rcases s3 with h1 | ⟨i, hi, hfi, _⟩
    · rw [h1, hp hfound]
    · exact absurd ((hf i hi).1 hfi).1 hfound

/-- No two of the seven choices are the same number of stations a row. -/
theorem perRowChoice_inj (k j : Nat) (hk : k < 7) (hj : j < 7) (h : perRowChoice k = perRowChoice j) : k = j := by
  rw [perRowChoice_spec, perRowChoice_spec] at h
  rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 by omega) with e | e | e | e | e | e | e <;>
    rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 by omega) with f | f | f | f | f | f | f <;>
    subst e <;> subst f <;> simp at h ⊢

/-- The first selected move, when there is one, is a move. -/
theorem selectedMoveFrom_lt (xs : Array MapMove) :
    ∀ (n k : Nat), xs.size - k = n → 0 ≤ Pure.selectedMoveFrom xs k → Pure.selectedMoveFrom xs k < xs.size := by
  intro n
  induction n with
  | zero =>
    intro k hk h
    rw [selectedMoveFrom_end xs k (by omega)] at h
    simp [noStation] at h
  | succ n ih =>
    intro k hk h
    by_cases hs : xs[k]!.selected = true
    · rw [selectedMoveFrom_hit xs k (by omega) hs]; omega
    · rw [selectedMoveFrom_miss xs k (by omega) hs] at h ⊢
      exact ih (k + 1) (by omega) h

end MetroMap
