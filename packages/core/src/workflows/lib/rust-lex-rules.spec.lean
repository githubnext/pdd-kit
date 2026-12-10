import «rust-lex-rules.types»

/-! Facts about the rules the contracts of `rust-lex-rules.ts` are stated with: what a unit and a table read, and each
rule's equations, one case at a time. -/

namespace RustLexRules

/-- A one-element slice's first element is the element at its start, past the end as well. -/
@[simp, grind =] theorem extract_get0 {α : Type} [Inhabited α] (a : Array α) (i : Nat) : (a.extract i (i + 1))[0]! = a[i]! := by
  by_cases h : i < a.size
  · rw [getElem!_pos (a.extract i (i + 1)) 0 (by simp; omega), getElem!_pos a i h]
    simp
  · rw [getElem!_neg a i h, getElem!_neg (a.extract i (i + 1)) 0 (by simp; omega)]

theorem unitAt_of_lt (units : Array String) (i : Nat) (h : i < units.size) : Pure.unitAt units i = units[i]! := by
  simp [Pure.unitAt, h]

theorem flagAt_of_lt (flags : Array Bool) (i : Nat) (h : i < flags.size) : Pure.flagAt flags i = flags[i]! := by
  simp [Pure.flagAt, h]

theorem lineEndFrom_ge (u : Array String) (e : Nat) (h : u.size ≤ e) : Pure.lineEndFrom u e = u.size := by
  rw [Pure.lineEndFrom, ite_eq_left h]

theorem lineEndFrom_nl (u : Array String) (e : Nat) (h : e < u.size) (hc : Pure.unitAt u e = "\n") :
    Pure.lineEndFrom u e = e := by
  rw [Pure.lineEndFrom, ite_eq_right (by omega), ite_eq_left hc]

theorem lineEndFrom_step (u : Array String) (e : Nat) (h : e < u.size) (hc : ¬Pure.unitAt u e = "\n") :
    Pure.lineEndFrom u e = Pure.lineEndFrom u (e + 1) := by
  rw [Pure.lineEndFrom, ite_eq_right (by omega), ite_eq_right hc]

theorem blockEndFrom_ge (u : Array String) (e d : Nat) (h : u.size ≤ e) : Pure.blockEndFrom u e d = u.size := by
  rw [Pure.blockEndFrom, ite_eq_left h]

theorem blockEndFrom_open (u : Array String) (e d : Nat) (h : e < u.size)
    (hc : Pure.unitAt u e = "/" ∧ Pure.unitAt u (e + 1) = "*") :
    Pure.blockEndFrom u e d = Pure.blockEndFrom u (e + 2) (d + 1) := by
  rw [Pure.blockEndFrom, ite_eq_right (by omega), ite_eq_left hc]

theorem blockEndFrom_close_last (u : Array String) (e d : Nat) (h : e < u.size)
    (ho : ¬(Pure.unitAt u e = "/" ∧ Pure.unitAt u (e + 1) = "*"))
    (hc : Pure.unitAt u e = "*" ∧ Pure.unitAt u (e + 1) = "/") (hd : d ≤ 1) :
    Pure.blockEndFrom u e d = e + 2 := by
  rw [Pure.blockEndFrom, ite_eq_right (by omega), ite_eq_right ho, ite_eq_left hc, ite_eq_left hd]

theorem blockEndFrom_close (u : Array String) (e d : Nat) (h : e < u.size)
    (ho : ¬(Pure.unitAt u e = "/" ∧ Pure.unitAt u (e + 1) = "*"))
    (hc : Pure.unitAt u e = "*" ∧ Pure.unitAt u (e + 1) = "/") (hd : ¬d ≤ 1) :
    Pure.blockEndFrom u e d = Pure.blockEndFrom u (e + 2) (d - 1) := by
  rw [Pure.blockEndFrom, ite_eq_right (by omega), ite_eq_right ho, ite_eq_left hc, ite_eq_right hd]

theorem blockEndFrom_step (u : Array String) (e d : Nat) (h : e < u.size)
    (ho : ¬(Pure.unitAt u e = "/" ∧ Pure.unitAt u (e + 1) = "*"))
    (hc : ¬(Pure.unitAt u e = "*" ∧ Pure.unitAt u (e + 1) = "/")) :
    Pure.blockEndFrom u e d = Pure.blockEndFrom u (e + 1) d := by
  rw [Pure.blockEndFrom, ite_eq_right (by omega), ite_eq_right ho, ite_eq_right hc]

theorem quotedEndFrom_ge (u : Array String) (s : Nat) (q : String) (l : Bool) (h : u.size ≤ s) :
    Pure.quotedEndFrom u s q l = u.size := by
  rw [Pure.quotedEndFrom, ite_eq_left h]

theorem quotedEndFrom_close (u : Array String) (s : Nat) (q : String) (l : Bool) (h : s < u.size)
    (hc : Pure.unitAt u s = q ∨ ¬l = true ∧ Pure.unitAt u s = "\n") : Pure.quotedEndFrom u s q l = s + 1 := by
  rw [Pure.quotedEndFrom, ite_eq_right (by omega), ite_eq_left hc]

theorem quotedEndFrom_escape (u : Array String) (s : Nat) (q : String) (l : Bool) (h : s < u.size)
    (hc : ¬(Pure.unitAt u s = q ∨ ¬l = true ∧ Pure.unitAt u s = "\n")) (hb : Pure.unitAt u s = "\\") :
    Pure.quotedEndFrom u s q l = Pure.quotedEndFrom u (s + 2) q l := by
  rw [Pure.quotedEndFrom, ite_eq_right (by omega), ite_eq_right hc, ite_eq_left hb]

theorem quotedEndFrom_step (u : Array String) (s : Nat) (q : String) (l : Bool) (h : s < u.size)
    (hc : ¬(Pure.unitAt u s = q ∨ ¬l = true ∧ Pure.unitAt u s = "\n")) (hb : ¬Pure.unitAt u s = "\\") :
    Pure.quotedEndFrom u s q l = Pure.quotedEndFrom u (s + 1) q l := by
  rw [Pure.quotedEndFrom, ite_eq_right (by omega), ite_eq_right hc, ite_eq_right hb]

theorem hashesFrom_stop (u : Array String) (f : Nat) (h : u.size ≤ f ∨ ¬Pure.unitAt u f = "#") :
    Pure.hashesFrom u f = 0 := by
  rw [Pure.hashesFrom, ite_eq_left (by rcases h with h | h; left; omega; right; exact h)]

theorem hashesFrom_step (u : Array String) (f : Nat) (h : f < u.size) (hc : Pure.unitAt u f = "#") :
    Pure.hashesFrom u f = 1 + Pure.hashesFrom u (f + 1) := by
  rw [Pure.hashesFrom, ite_eq_right (by rintro (h' | h'); omega; exact h' hc)]

theorem rawCloseFrom_ge (u : Array String) (j n : Nat) (h : u.size ≤ j) : Pure.rawCloseFrom u j n = u.size := by
  rw [Pure.rawCloseFrom, ite_eq_left h]

theorem rawCloseFrom_close (u : Array String) (j n : Nat) (h : j < u.size)
    (hc : Pure.unitAt u j = "\"" ∧ Pure.allHashes u (j + 1) n = true) : Pure.rawCloseFrom u j n = j + 1 + n := by
  rw [Pure.rawCloseFrom, ite_eq_right (by omega), ite_eq_left hc]

theorem rawCloseFrom_step (u : Array String) (j n : Nat) (h : j < u.size)
    (hc : ¬(Pure.unitAt u j = "\"" ∧ Pure.allHashes u (j + 1) n = true)) :
    Pure.rawCloseFrom u j n = Pure.rawCloseFrom u (j + 1) n := by
  rw [Pure.rawCloseFrom, ite_eq_right (by omega), ite_eq_right hc]

theorem digitsEndFrom_stop (u : Array String) (a : Nat) (x : Bool)
    (h : u.size ≤ a ∨ ¬Pure.isDigitRun (Pure.unitAt u a) x = true) : Pure.digitsEndFrom u a x = a := by
  rw [Pure.digitsEndFrom, ite_eq_left (by rcases h with h | h; left; omega; right; exact h)]

theorem digitsEndFrom_step (u : Array String) (a : Nat) (x : Bool) (h : a < u.size)
    (hc : Pure.isDigitRun (Pure.unitAt u a) x = true) : Pure.digitsEndFrom u a x = Pure.digitsEndFrom u (a + 1) x := by
  rw [Pure.digitsEndFrom, ite_eq_right (by rintro (h' | h'); omega; exact h' hc)]

theorem nameEndFrom_stop (n w : Array Bool) (a : Nat) (h : n.size ≤ a ∨ ¬Pure.flagAt n a = true) :
    Pure.nameEndFrom n w a = a := by
  rw [Pure.nameEndFrom, ite_eq_left (by rcases h with h | h; left; omega; right; exact h)]

theorem nameEndFrom_wide (n w : Array Bool) (a : Nat) (h : a < n.size) (hc : Pure.flagAt n a = true)
    (hw : Pure.flagAt w a = true) : Pure.nameEndFrom n w a = Pure.nameEndFrom n w (a + 2) := by
  rw [Pure.nameEndFrom, ite_eq_right (by rintro (h' | h'); omega; exact h' hc), ite_eq_left hw]

theorem nameEndFrom_narrow (n w : Array Bool) (a : Nat) (h : a < n.size) (hc : Pure.flagAt n a = true)
    (hw : ¬Pure.flagAt w a = true) : Pure.nameEndFrom n w a = Pure.nameEndFrom n w (a + 1) := by
  rw [Pure.nameEndFrom, ite_eq_right (by rintro (h' | h'); omega; exact h' hc), ite_eq_right hw]

end RustLexRules
