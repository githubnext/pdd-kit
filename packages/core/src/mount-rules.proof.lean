import «mount-rules.def»
import «mount-rules.spec»

set_option velvet.semantics.termination "total"

open MountRules

prove_correct holds by
  velvet_vcgen [holds] with (expose_names; try finish)
  exact holds_iff _ _

prove_correct isOptionSeparator by
  velvet_vcgen [isOptionSeparator] with (expose_names; try finish)
  simp [Pure.isOptionSeparator]

prove_correct optionAt by
  velvet_vcgen [optionAt] with (expose_names; try finish)
  exact optionAt_iff _ _ _

-- Note: grind closes the loop's goals over the record array within twice the default heartbeats.
set_option maxHeartbeats 400000 in
prove_correct mountOf by
  velvet_vcgen [mountOf] with expose_names
  all_goals try rw [← holds_iff] at ensures_1
  all_goals try grind
  · intro _
    rw [Int.toNat_natCast]
    exact ensures_1.mp (by simp at if_cond; exact if_cond.1)
  · intro k _ hk hh
    rw [Int.toNat_natCast]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | heq
    · by_cases hb : best < 0
      · exact absurd hh ((invariant_4.mp hb) k hlt)
      · have hle : mounts[best.toNat]!.mountPoint.length ≤ mounts[pos]!.mountPoint.length := by
          simp [hb] at if_cond; exact if_cond.2
        have := invariant_6 k (by omega) hlt hh
        omega
    · subst heq; exact Nat.le_refl _

prove_correct hasOption by
  velvet_vcgen [hasOption] with expose_names
  all_goals try rw [← optionAt_iff] at ensures_1
  all_goals try grind

prove_correct isWindowsDrive by
  velvet_vcgen [isWindowsDrive] with (expose_names; try finish)

prove_correct onWindowsDrive by
  velvet_vcgen [onWindowsDrive] with expose_names
  all_goals simp only [natCast_eq] at *
  all_goals try omega
  · exact ⟨fun h => (by cases h), fun ⟨_, h2, _⟩ => (by omega)⟩
  · have e2 : a < (mounts.size : Int) := by exact_mod_cast ensures_2
    rw [invariant_2, drive_iff mounts path a e2 ensures_3 ensures_4 ensures_5 ensures_6]
    exact ⟨fun ⟨h1, _, h3⟩ => ⟨h1, h3⟩, fun ⟨h1, h3⟩ => ⟨h1, (by omega), h3⟩⟩
  · have hp : (pos : Int) = a := of_decide_eq_true if_cond
    have ht : a.toNat = pos := by omega
    rw [ht]
    exact ⟨fun _ => ⟨(by omega), (by omega), ensures_1_1.mp if_cond_1⟩, fun _ => trivial⟩
  · have hp : (pos : Int) = a := of_decide_eq_true if_cond
    have ht : a.toNat = pos := by omega
    rw [invariant_2, ht]
    exact ⟨fun ⟨_, h2, _⟩ => (by omega), fun ⟨_, _, h3⟩ => absurd (ensures_1_1.mpr h3) if_cond_1⟩
  · have hp : ¬ (pos : Int) = a := by simpa using if_cond
    rw [invariant_2]
    exact ⟨fun ⟨h1, h2, h3⟩ => ⟨h1, (by omega), h3⟩, fun ⟨h1, h2, h3⟩ => ⟨h1, (by omega), h3⟩⟩

prove_correct spotHomeOnRoot by
  velvet_vcgen [spotHomeOnRoot] with expose_names
  mount_at 0

prove_correct spotRunOnTmpfs by
  velvet_vcgen [spotRunOnTmpfs] with expose_names
  mount_at 1

prove_correct spotTmpfooOnRoot by
  velvet_vcgen [spotTmpfooOnRoot] with expose_names
  mount_at 0

prove_correct spotRootItself by
  velvet_vcgen [spotRootItself] with expose_names
  mount_at 0

prove_correct spotNoMounts by
  velvet_vcgen [spotNoMounts] with expose_names
  exact mountOf_none _ _ a ensures_1 ensures_3 (by decide)

prove_correct spotProjectOnDrive by
  velvet_vcgen [spotProjectOnDrive] with expose_names
  exact ensures_1.mpr ⟨1, by decide, by decide +kernel, by every_index, by every_later_index, Or.inr ⟨rfl, 3, by decide, by decide +kernel⟩⟩

prove_correct spotDriveItself by
  velvet_vcgen [spotDriveItself] with expose_names
  exact ensures_1.mpr ⟨1, by decide, by decide +kernel, by every_index, by every_later_index, Or.inr ⟨rfl, 3, by decide, by decide +kernel⟩⟩

prove_correct spotHomeNotOnDrive by
  velvet_vcgen [spotHomeNotOnDrive] with expose_names
  on_no_drive

prove_correct spotOvermountHidesDrive by
  velvet_vcgen [spotOvermountHidesDrive] with expose_names
  on_no_drive

prove_correct spotBoundFolderOnDrive by
  velvet_vcgen [spotBoundFolderOnDrive] with expose_names
  exact ensures_1.mpr ⟨1, by decide, by decide +kernel, by every_index, by every_later_index, Or.inr ⟨rfl, 3, by decide, by decide +kernel⟩⟩

prove_correct spotBesideBoundFolder by
  velvet_vcgen [spotBesideBoundFolder] with expose_names
  on_no_drive

prove_correct spotMntTmpfsNotDrive by
  velvet_vcgen [spotMntTmpfsNotDrive] with expose_names
  on_no_drive

prove_correct spotDriversNotDrive by
  velvet_vcgen [spotDriversNotDrive] with expose_names
  cases a
  · rfl
  · exact absurd (ensures_1.mp rfl) (by decide +kernel)

prove_correct spotDrvfsType by
  velvet_vcgen [spotDrvfsType] with expose_names
  exact ensures_1.mpr (Or.inl rfl)

prove_correct spotDriveWithMetadata by
  velvet_vcgen [spotDriveWithMetadata] with expose_names
  exact ensures_1.mpr (Or.inr ⟨rfl, 11, by decide, by decide +kernel⟩)

prove_correct spotLongerOptionNotDrive by
  velvet_vcgen [spotLongerOptionNotDrive] with expose_names
  cases a
  · rfl
  · exact absurd (ensures_1.mp rfl) (by decide +kernel)
