import «mount-rules.types»

/-!
Lemmas for the proofs of `mount-rules.ts`: `Pure.holds` and `Pure.optionAt` as the clauses their contracts state, the
one index `mountOf`'s contract allows when a mount is the path's by those clauses, and tactics that check each index of
a SPOT's literal array.
-/

namespace MountRules

/-- A cast from `Nat` to `Int` as the generated Lean writes it, `NatCast.natCast`, as the `↑` that `omega` reads. -/
theorem natCast_eq (n : Nat) : (NatCast.natCast n : Int) = (n : Int) := rfl

/-- `Pure.holds` is the clause its contract states. -/
theorem holds_iff (m p : String) : Pure.holds m p = true ↔ (JSString.slice m 0 1 = "/" ∧ JSString.slice p 0 m.length = m ∧ (p.length = m.length ∨ JSString.slice m (m.length - 1) m.length = "/" ∨ JSString.slice p m.length (m.length + 1) = "/")) := by
  simp [Pure.holds]

/-- `Pure.optionAt` is the clause its contract states. -/
theorem optionAt_iff (o i : String) (a : Nat) : Pure.optionAt o i a = true ↔ (a + i.length ≤ o.length ∧ JSString.slice o a (a + i.length) = i ∧ (a = 0 ∨ Pure.isOptionSeparator (JSString.slice o (a - 1) a) = true) ∧ (a + i.length = o.length ∨ Pure.isOptionSeparator (JSString.slice o (a + i.length) (a + i.length + 1)) = true)) := by
  simp [Pure.optionAt]

/-- The index `mountOf` returns is `r` when the mount at `r` holds the path, no mount that does is longer, and every later one that does is shorter. -/
theorem mountOf_unique (mounts : Array MountEntry) (path : String) (a : Int) (r : Nat)
    (h2 : a < (mounts.size : Int))
    (h3 : a < 0 ↔ ∀ k < mounts.size, ¬Pure.holds mounts[k]!.mountPoint path = true)
    (h4 : 0 ≤ a → Pure.holds mounts[a.toNat]!.mountPoint path = true)
    (h5 : ∀ k : Nat, 0 ≤ a → k < mounts.size → Pure.holds mounts[k]!.mountPoint path = true →
      mounts[k]!.mountPoint.length ≤ mounts[a.toNat]!.mountPoint.length)
    (h6 : ∀ k : Nat, 0 ≤ a → a < (k : Int) → k < mounts.size → Pure.holds mounts[k]!.mountPoint path = true →
      mounts[k]!.mountPoint.length < mounts[a.toNat]!.mountPoint.length)
    (hr : r < mounts.size) (hh : Pure.holds mounts[r]!.mountPoint path = true)
    (hlong : ∀ k < mounts.size, Pure.holds mounts[k]!.mountPoint path = true →
      mounts[k]!.mountPoint.length ≤ mounts[r]!.mountPoint.length)
    (hlate : ∀ k : Nat, r < k → k < mounts.size → Pure.holds mounts[k]!.mountPoint path = true →
      mounts[k]!.mountPoint.length < mounts[r]!.mountPoint.length) :
    a = r := by
  have ha : 0 ≤ a := by
    by_contra hneg
    exact (h3.mp (by omega)) r hr hh
  have hat : (a.toNat : Int) = a := Int.toNat_of_nonneg ha
  have hn : a.toNat < mounts.size := by omega
  rcases Nat.lt_trichotomy r a.toNat with hlt | heq | hgt
  · have := hlate a.toNat hlt hn (h4 ha)
    have := h5 r ha hr hh
    omega
  · omega
  · have := h6 r ha (by omega) hr hh
    have := hlong a.toNat hn (h4 ha)
    omega

/-- The path is on a Windows drive, as `onWindowsDrive`'s contract states it, exactly when the index `mountOf` returns is
one and the mount there is a Windows drive. -/
theorem drive_iff (mounts : Array MountEntry) (path : String) (a : Int)
    (h2 : a < (mounts.size : Int))
    (h3 : a < 0 ↔ ∀ k < mounts.size, ¬Pure.holds mounts[k]!.mountPoint path = true)
    (h4 : 0 ≤ a → Pure.holds mounts[a.toNat]!.mountPoint path = true)
    (h5 : ∀ k : Nat, 0 ≤ a → k < mounts.size → Pure.holds mounts[k]!.mountPoint path = true →
      mounts[k]!.mountPoint.length ≤ mounts[a.toNat]!.mountPoint.length)
    (h6 : ∀ k : Nat, 0 ≤ a → a < (k : Int) → k < mounts.size → Pure.holds mounts[k]!.mountPoint path = true →
      mounts[k]!.mountPoint.length < mounts[a.toNat]!.mountPoint.length) :
    (∃ r < mounts.size, Pure.holds mounts[r]!.mountPoint path = true ∧
      (∀ k < mounts.size, Pure.holds mounts[k]!.mountPoint path = true →
        mounts[k]!.mountPoint.length ≤ mounts[r]!.mountPoint.length) ∧
      (∀ k : Nat, r < k → k < mounts.size → Pure.holds mounts[k]!.mountPoint path = true →
        mounts[k]!.mountPoint.length < mounts[r]!.mountPoint.length) ∧
      (mounts[r]!.fsType = "drvfs" ∨ mounts[r]!.fsType = "9p" ∧
        ∃ j ≤ mounts[r]!.superOptions.length, Pure.optionAt mounts[r]!.superOptions "aname=drvfs" j = true)) ↔
    (0 ≤ a ∧ (mounts[a.toNat]!.fsType = "drvfs" ∨ mounts[a.toNat]!.fsType = "9p" ∧
        ∃ j ≤ mounts[a.toNat]!.superOptions.length, Pure.optionAt mounts[a.toNat]!.superOptions "aname=drvfs" j = true)) := by
  constructor
  · rintro ⟨r, hr, hh, hlong, hlate, hw⟩
    have har := mountOf_unique mounts path a r h2 h3 h4 h5 h6 hr hh hlong hlate
    have ht : a.toNat = r := by omega
    exact ⟨by omega, ht ▸ hw⟩
  · rintro ⟨ha, hw⟩
    have hat : (a.toNat : Int) = a := Int.toNat_of_nonneg ha
    exact ⟨a.toNat, by omega, h4 ha, fun k hk hh => h5 k ha hk hh,
      fun k hrk hk hh => h6 k ha (by omega) hk hh, hw⟩

/-- `mountOf` returns -1 when no mount holds the path. -/
theorem mountOf_none (mounts : Array MountEntry) (path : String) (a : Int)
    (h1 : 0 - 1 ≤ a)
    (h3 : a < 0 ↔ ∀ k < mounts.size, ¬Pure.holds mounts[k]!.mountPoint path = true)
    (hno : ∀ k < mounts.size, ¬Pure.holds mounts[k]!.mountPoint path = true) : a = 0 - 1 := by
  have := h3.mpr hno
  omega

set_option hygiene false in
/-- Each index `k` of a literal array of at most three mounts, below its size, for a goal `∀ k < size, …`. -/
macro "every_index" : tactic => `(tactic| (intro k hk; simp at hk; rcases k with _ | _ | _ | k <;> first | omega | decide +kernel))

set_option hygiene false in
/-- Each index `k` of a literal array of at most three mounts after `r`, for a goal `∀ k, r < k → k < size → …`. -/
macro "every_later_index" : tactic => `(tactic| (intro k hrk hk; simp at hk; rcases k with _ | _ | _ | k <;> first | omega | decide +kernel))

set_option hygiene false in
/-- The mount at index `r` of a literal array is the one `mountOf` finds for the path. -/
macro "mount_at " r:num : tactic => `(tactic| (exact MountRules.mountOf_unique _ _ a $r ensures_2 ensures_3 ensures_4 ensures_5 ensures_6 (by decide) (by decide +kernel) (by every_index) (by every_later_index)))

set_option hygiene false in
/-- No mount of a literal array of at most three mounts is both the one the path is on and a Windows drive: each index fails to hold the path, isn't a drive, or loses to a longer or later mount. -/
macro "on_no_drive" : tactic => `(tactic| (cases a; rfl; exfalso; obtain ⟨r, hr, hh, hlong, hlate, hw⟩ := ensures_1.mp rfl; simp at hr; rcases r with _ | _ | _ | r <;> first
  | omega
  | exact absurd hh (by decide +kernel)
  | exact absurd hw (by decide +kernel)
  | exact absurd (hlong 1 (by decide) (by decide +kernel)) (by decide +kernel)
  | exact absurd (hlong 2 (by decide) (by decide +kernel)) (by decide +kernel)
  | exact absurd (hlate 2 (by decide) (by decide) (by decide +kernel)) (by decide +kernel)))

end MountRules
