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

theorem code_eq (station : MapStation) (a : String)
    (h1 : station.selected = true → a = "S") (h2 : ¬station.selected = true → a = Pure.labelTone station.status) :
    a = Pure.labelCode station := by
  unfold Pure.labelCode
  by_cases s : station.selected = true
  · rw [if_pos s]; exact h1 s
  · rw [if_neg s]; exact h2 s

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

end MetroMap
