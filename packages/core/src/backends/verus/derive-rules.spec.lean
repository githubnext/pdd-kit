import «derive-rules.types»

/-!
Lemmas for the proofs of `derive-rules.ts`.
-/

namespace DeriveRules


theorem spacesEnd_eq (t : String) (p : Nat) :
    Pure.spacesEnd t p = if p < t.length ∧ Pure.isSpace (JSString.slice t p (p + 1)) = true then Pure.spacesEnd t (p + 1) else p := by
  rw [Pure.spacesEnd]
  by_cases h1 : p < t.length <;> by_cases h2 : Pure.isSpace (JSString.slice t p (p + 1)) = true <;> simp [h1, h2]

theorem digitsEnd_eq (t : String) (p : Nat) :
    Pure.digitsEnd t p = if p < t.length ∧ 0 ≤ Pure.digitOf (JSString.slice t p (p + 1)) then Pure.digitsEnd t (p + 1) else p := by
  rw [Pure.digitsEnd]
  by_cases h1 : p < t.length <;> by_cases h2 : 0 ≤ Pure.digitOf (JSString.slice t p (p + 1)) <;> simp [h1, h2] <;> omega

theorem withoutSpaces_same (t : String) (f : Nat) : Pure.withoutSpaces t f f = "" := by
  rw [Pure.withoutSpaces]; simp

theorem withoutSpaces_succ (t : String) (f n : Nat) (h : f ≤ n) :
    Pure.withoutSpaces t f (n + 1) = if Pure.isSpace (JSString.slice t n (n + 1)) = true then Pure.withoutSpaces t f n else Pure.withoutSpaces t f n ++ JSString.slice t n (n + 1) := by
  rw [Pure.withoutSpaces]
  have : ¬ (n + 1 ≤ f) := by omega
  by_cases hs : Pure.isSpace (JSString.slice t n (n + 1)) = true <;> simp [this, hs]

theorem firstNonSpace_eq (t : String) (p e : Nat) :
    Pure.firstNonSpace t p e = if p < e ∧ Pure.isSpace (JSString.slice t p (p + 1)) = true then Pure.firstNonSpace t (p + 1) e else p := by
  rw [Pure.firstNonSpace]
  by_cases h1 : p < e <;> by_cases h2 : Pure.isSpace (JSString.slice t p (p + 1)) = true <;> simp [h1, h2]

theorem spacesStart_eq (t : String) (f b : Nat) :
    Pure.spacesStart t f b = if f < b ∧ Pure.isSpace (JSString.slice t (b - 1) b) = true then Pure.spacesStart t f (b - 1) else b := by
  rw [Pure.spacesStart]
  by_cases h1 : f < b <;> by_cases h2 : Pure.isSpace (JSString.slice t (b - 1) b) = true <;> simp [h1, h2]

theorem lastPieceFrom_eq (path : String) (i : Nat) (start : Int) :
    Pure.lastPieceFrom path i start = if i < path.length then (if JSString.slice path i (i + 2) = "::" then Pure.lastPieceFrom path (i + 2) (i + 2) else Pure.lastPieceFrom path (i + 1) start) else start := by
  rw [Pure.lastPieceFrom]
  by_cases h1 : i < path.length <;> simp [h1]

theorem contextFrom_lt (text : String) (i : Nat) (state : Int) (digits : String) (h : i < text.length) :
    Pure.contextFrom text i state digits =
      let c := JSString.slice text i (i + 1)
      let digit := Pure.digitOf c
      let space := Pure.isSpace c
      if state = 0 ∧ space then
        Pure.contextFrom text (i + 1) 0 digits
      else
        if state = 0 ∧ c = "/" then
          Pure.contextFrom text (i + 1) 1 digits
        else
          if state = 1 ∧ c = "*" then
            Pure.contextFrom text (i + 1) 2 digits
          else
            if state = 2 ∧ space then
              Pure.contextFrom text (i + 1) 2 digits
            else
              if state = 2 ∧ digit ≥ 0 then
                Pure.contextFrom text (i + 1) 3 digits
              else
                if state = 3 ∧ digit ≥ 0 then
                  Pure.contextFrom text (i + 1) 3 digits
                else
                  if state = 3 ∧ c = "#" then
                    Pure.contextFrom text (i + 1) 4 digits
                  else
                    if state = 4 ∧ digit ≥ 0 then
                      Pure.contextFrom text (i + 1) 5 c
                    else
                      if state = 5 ∧ digit ≥ 0 then
                        Pure.contextFrom text (i + 1) 5 (digits ++ c)
                      else
                        if state = 5 ∧ space then
                          Pure.contextFrom text (i + 1) 6 digits
                        else
                          if state = 5 ∧ c = "*" then
                            Pure.contextFrom text (i + 1) 7 digits
                          else
                            if state = 6 ∧ space then
                              Pure.contextFrom text (i + 1) 6 digits
                            else
                              if state = 6 ∧ c = "*" then
                                Pure.contextFrom text (i + 1) 7 digits
                              else
                                if state = 7 ∧ c = "/" then
                                  Pure.contextFrom text (i + 1) 8 digits
                                else
                                  if state = 8 ∧ space then
                                    Pure.contextFrom text (i + 1) 8 digits
                                  else
                                    if state = 8 ∧ c = "]" then
                                      digits
                                    else
                                      "" := by
  rw [Pure.contextFrom]; simp only [Nat.not_le.mpr h, ↓reduceIte]

theorem contextFrom_ge (text : String) (i : Nat) (state : Int) (digits : String) (h : ¬ i < text.length) :
    Pure.contextFrom text i state digits = "" := by
  rw [Pure.contextFrom]; simp [Nat.le_of_not_lt h]

theorem slice_toList_in (s : String) (a b : Int) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ s.length) :
    (JSString.slice s a b).toList = (s.toList.drop a.toNat).take (b.toNat - a.toNat) := by
  unfold JSString.slice
  have h1 : ¬ a < 0 := by omega
  have h2 : ¬ b < 0 := by omega
  have h3 : min (s.length : Int) a = a := by omega
  have h4 : min (s.length : Int) b = b := by omega
  simp only [h1, h2, ↓reduceIte, h3, h4, String.toList_ofList]

theorem slice_length_in (s : String) (a b : Int) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ s.length) :
    ((JSString.slice s a b).length : Int) = b - a := by
  rw [← String.length_toList, slice_toList_in s a b ha hab hb]
  simp only [List.length_take, List.length_drop, String.length_toList]
  omega

theorem slice_slice_one (s : String) (a b : Int) (k : Nat) (ha : 0 ≤ a) (hab : a + k < b) (hb : b ≤ s.length) :
    JSString.slice (JSString.slice s a b) k (k + 1) = JSString.slice s (a + k) (a + k + 1) := by
  have hl := slice_length_in s a b ha (by omega) hb
  apply String.toList_inj.mp
  rw [slice_toList_in _ k (k + 1) (by omega) (by omega) (by omega), slice_toList_in s a b ha (by omega) hb,
    slice_toList_in s (a + k) (a + k + 1) (by omega) (by omega) (by omega)]
  simp only [List.drop_take, List.take_take, List.drop_drop]
  have e1 : (k + 1 : Int).toNat - (k : Int).toNat = 1 := by omega
  have e2 : (a + k + 1).toNat - (a + k).toNat = 1 := by omega
  have e3 : (a + k).toNat = a.toNat + k := by omega
  rw [e1, e2, e3]
  have e4 : min 1 (b.toNat - a.toNat - k) = 1 := by omega
  simp only [Int.toNat_natCast, e4]

theorem slice_all (s : String) (a b : Int) (P : String → Prop) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ s.length)
    (hall : ∀ k : Nat, a ≤ k → (k : Int) < b → P (JSString.slice s k (k + 1))) :
    ∀ k < (JSString.slice s a b).length, P (JSString.slice (JSString.slice s a b) k (k + 1)) := by
  intro k hk
  have hl := slice_length_in s a b ha hab hb
  rw [slice_slice_one s a b k ha (by omega) hb]
  have h := hall (a + k).toNat (by omega) (by omega)
  have e : (((a + k).toNat : Nat) : Int) = a + k := by omega
  rw [e] at h
  exact h

theorem slice_append (s : String) (a b c : Int) (ha : 0 ≤ a) (hab : a ≤ b) (hbc : b ≤ c) (hc : c ≤ s.length) :
    JSString.slice s a b ++ JSString.slice s b c = JSString.slice s a c := by
  apply String.toList_inj.mp
  rw [String.toList_append, slice_toList_in s a b ha hab (by omega), slice_toList_in s b c (by omega) hbc hc,
    slice_toList_in s a c ha (by omega) hc]
  have e : c.toNat - a.toNat = (b.toNat - a.toNat) + (c.toNat - b.toNat) := by omega
  rw [e, List.take_add, List.drop_drop]
  have e2 : a.toNat + (b.toNat - a.toNat) = b.toNat := by omega
  rw [e2]

theorem slice_whole (s : String) : JSString.slice s 0 s.length = s := by
  apply String.toList_inj.mp
  rw [slice_toList_in s 0 s.length (by omega) (by omega) (by omega)]
  simp [String.length_toList]

end DeriveRules
