import «flow-chart.types»
import LemmaScript.JSString

/-! Lemmas about flow-chart.ts's rows of parts: putting a part at or past a row's end keeps the row in order. -/

namespace FlowChart

theorem append_get_lt (row : Array Part) (x : Part) (j : Nat) (h : j < row.size) : (row ++ #[x])[j]! = row[j]! := by
  rw [getElem!_pos (row ++ #[x]) j (by simp; omega), getElem!_pos row j h]
  simp [Array.getElem_push_lt h]

theorem append_get_last (row : Array Part) (x : Part) : (row ++ #[x])[row.size]! = x := by
  rw [getElem!_pos (row ++ #[x]) row.size (by simp)]
  simp

theorem orderedFrom_append (row : Array Part) (x : Part) (hx : row.size = 0 ∨ Pure.rowEnd row ≤ x.col) :
    ∀ n k : Nat, row.size - k = n → Pure.orderedFrom row k = true → Pure.orderedFrom (row ++ #[x]) k = true := by
  intro n
  induction n with
  | zero =>
    intro k hk _
    rw [Pure.orderedFrom]; simp; omega
  | succ n ih =>
    intro k hk h
    rw [Pure.orderedFrom]
    by_cases hlast : k + 1 = row.size
    · have hs : ¬ (k + 1 ≥ (row ++ #[x]).size) := by simp; omega
      simp only [hs, ite_false]
      rw [append_get_lt row x k (by omega), show k + 1 = row.size from hlast, append_get_last]
      have hend : Pure.rowEnd row = (row[k]!).col + ((row[k]!).text).length := by
        rw [Pure.rowEnd]; simp [show row.size ≠ 0 by omega, show row.size - 1 = k by omega]
      have h2 : Pure.orderedFrom (row ++ #[x]) (row.size) = true := by rw [Pure.orderedFrom]; simp
      rcases hx with hx | hx
      · omega
      · simp only [Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨by omega, h2⟩
    · have hlt : k + 1 < row.size := by omega
      have hs : ¬ (k + 1 ≥ (row ++ #[x]).size) := by simp; omega
      simp only [hs, ite_false]
      rw [Pure.orderedFrom] at h
      simp only [show ¬ (k + 1 ≥ row.size) by omega, ite_false, Bool.and_eq_true, decide_eq_true_eq] at h
      rw [append_get_lt row x k (by omega), append_get_lt row x (k + 1) hlt]
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨h.1, ih (k + 1) (by omega) h.2⟩

theorem ordered_append (row : Array Part) (x : Part) (h : Pure.ordered row = true)
    (hx : (row.size = 0 ∧ x.col ≥ 0) ∨ Pure.rowEnd row ≤ x.col) : Pure.ordered (row ++ #[x]) = true := by
  unfold Pure.ordered at *
  simp only [Bool.and_eq_true, decide_eq_true_eq] at *
  refine ⟨?_, orderedFrom_append row x (by rcases hx with hx | hx <;> [exact Or.inl hx.1; exact Or.inr hx]) _ 0 rfl h.2⟩
  right
  by_cases hs : row.size = 0
  · rcases hx with hx | hx
    · have : (row ++ #[x])[0]! = x := by rw [show 0 = row.size by omega]; exact append_get_last row x
      rw [this]; exact hx.2
    · rw [Pure.rowEnd] at hx; simp [hs] at hx
      have : (row ++ #[x])[0]! = x := by rw [show 0 = row.size by omega]; exact append_get_last row x
      rw [this]; omega
  · rw [append_get_lt row x 0 (by omega)]
    rcases h.1 with h1 | h1
    · omega
    · exact h1

theorem put_ordered (row : Array Part) (col : Int) (text tone : String) (item box : Int) (h : Pure.ordered row = true) :
    Pure.ordered (Pure.put row col text tone item box) = true := by
  unfold Pure.put
  split
  · exact h
  · rename_i hc
    apply ordered_append row _ h
    simp only [not_or, not_lt] at hc
    by_cases hs : row.size = 0
    · exact Or.inl ⟨hs, hc.2⟩
    · exact Or.inr hc.1

theorem put_rowEnd (row : Array Part) (col : Int) (text tone : String) (item box : Int) (h1 : col ≥ Pure.rowEnd row) (h2 : col ≥ 0) :
    Pure.rowEnd (Pure.put row col text tone item box) = col + text.length := by
  unfold Pure.put
  simp only [show ¬ (col < Pure.rowEnd row ∨ col < 0) by omega, ite_false]
  rw [Pure.rowEnd]
  simp

theorem orderedFrom_le_last (row : Array Part) :
    ∀ n k : Nat, row.size - k = n → k < row.size → Pure.orderedFrom row k = true → (row[k]!).col ≤ (row[row.size - 1]!).col := by
  intro n
  induction n with
  | zero => intro k hk hlt _; omega
  | succ n ih =>
    intro k hk hlt h
    by_cases hl : k + 1 = row.size
    · rw [show row.size - 1 = k by omega]
    · rw [Pure.orderedFrom] at h
      simp only [show ¬ (k + 1 ≥ row.size) by omega, ite_false, Bool.and_eq_true, decide_eq_true_eq] at h
      have := ih (k + 1) (by omega) (by omega) h.2
      have : (0 : Int) ≤ ((row[k]!).text).length := by omega
      omega

theorem rowEnd_empty : Pure.rowEnd #[] = 0 := by
  rw [Pure.rowEnd]; simp

theorem rowEnd_nonneg (row : Array Part) (h : Pure.ordered row = true) : Pure.rowEnd row ≥ 0 := by
  unfold Pure.ordered at h
  simp only [decide_eq_true_eq] at h
  rw [Pure.rowEnd]
  split
  · omega
  · rename_i hs
    have hl := orderedFrom_le_last row _ 0 rfl (by omega) h.2
    rcases h.1 with h1 | h1
    · omega
    · have : (0 : Int) ≤ ((row[row.size - 1]!).text).length := by omega
      omega

theorem put_last (row : Array Part) (col : Int) (text tone : String) (item box : Int) (h1 : col ≥ Pure.rowEnd row) (h2 : col ≥ 0) :
    (Pure.put row col text tone item box).size = row.size + 1 ∧ ((Pure.put row col text tone item box)[row.size]!).col = col ∧
    ((Pure.put row col text tone item box)[row.size]!).text = text ∧ ((Pure.put row col text tone item box)[row.size]!).tone = tone ∧
    ((Pure.put row col text tone item box)[row.size]!).item = item ∧ ((Pure.put row col text tone item box)[row.size]!).box = box := by
  unfold Pure.put
  simp only [show ¬ (col < Pure.rowEnd row ∨ col < 0) by omega, ite_false, append_get_last]
  simp

theorem put_prefix (row : Array Part) (col : Int) (text tone : String) (item box : Int) (h1 : col ≥ Pure.rowEnd row) (h2 : col ≥ 0) :
    ∀ k : Nat, k < row.size → (Pure.put row col text tone item box)[k]! = row[k]! := by
  intro k hk
  unfold Pure.put
  simp only [show ¬ (col < Pure.rowEnd row ∨ col < 0) by omega, ite_false]
  exact append_get_lt row _ k hk

theorem cat_ordered (piece : Array Part) (text tone : String) (item box : Int) (h : Pure.ordered piece = true) :
    Pure.ordered (Pure.cat piece text tone item box) = true := by
  unfold Pure.cat; exact put_ordered _ _ _ _ _ _ h

theorem cat_rowEnd (piece : Array Part) (text tone : String) (item box : Int) (h : Pure.ordered piece = true) :
    Pure.rowEnd (Pure.cat piece text tone item box) = Pure.rowEnd piece + text.length := by
  unfold Pure.cat
  exact put_rowEnd _ _ _ _ _ _ (le_refl _) (rowEnd_nonneg piece h)

theorem ordered_empty : Pure.ordered #[] = true := by
  unfold Pure.ordered; rw [Pure.orderedFrom]; simp

theorem natCast_form (n : Nat) : (Nat.cast n : Int) = NatCast.natCast n := rfl

theorem natCast_norm (n : Nat) : (NatCast.natCast n : Int) = (n : Int) := rfl

end FlowChart

namespace FlowChart

theorem slice_length_le (s : String) (a b : Int) : (JSString.slice s a b).length ≤ s.length := by
  unfold JSString.slice
  simp only [String.length_ofList, List.length_take, List.length_drop, String.length_toList]
  omega

end FlowChart

namespace FlowChart

theorem push_ordered (a : Array (Array Part)) (x : Array Part) (ha : ∀ r < a.size, Pure.ordered a[r]! = true)
    (hx : Pure.ordered x = true) : ∀ r < (a.push x).size, Pure.ordered (a.push x)[r]! = true := by
  intro r hr
  simp only [Array.size_push] at hr
  by_cases h : r < a.size
  · rw [getElem!_pos (a.push x) r (by simp; omega), Array.getElem_push_lt h, ← getElem!_pos a r h]; exact ha r h
  · have : r = a.size := by omega
    subst this
    rw [getElem!_pos (a.push x) a.size (by simp)]; simp; exact hx

theorem push_rowEnd_le (a : Array (Array Part)) (x : Array Part) (w : Int) (ha : ∀ r < a.size, Pure.rowEnd a[r]! ≤ w)
    (hx : Pure.rowEnd x ≤ w) : ∀ r < (a.push x).size, Pure.rowEnd (a.push x)[r]! ≤ w := by
  intro r hr
  simp only [Array.size_push] at hr
  by_cases h : r < a.size
  · rw [getElem!_pos (a.push x) r (by simp; omega), Array.getElem_push_lt h, ← getElem!_pos a r h]; exact ha r h
  · have : r = a.size := by omega
    subst this
    rw [getElem!_pos (a.push x) a.size (by simp)]; simp; exact hx

theorem empty_ordered : ∀ r < (#[] : Array (Array Part)).size, Pure.ordered (#[] : Array (Array Part))[r]! = true := by
  intro r hr; simp at hr

end FlowChart

namespace FlowChart

end FlowChart

namespace FlowChart

theorem slice_prefix_le (s : String) (t : Int) (h : 0 ≤ t) : (NatCast.natCast (JSString.slice s 0 t).length : Int) ≤ t := by
  show ((JSString.slice s 0 t).length : Int) ≤ t
  unfold JSString.slice
  simp only [String.length_ofList, List.length_take, List.length_drop, String.length_toList]
  split_ifs <;> omega

end FlowChart
