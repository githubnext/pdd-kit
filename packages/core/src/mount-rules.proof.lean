import «mount-rules.def»
import «mount-rules.spec»

set_option velvet.semantics.termination "total"

open MountRules

prove_correct isOptionSeparator by
  velvet_vcgen [isOptionSeparator] with (expose_names; try finish)
  simp [Pure.isOptionSeparator]

prove_correct optionAt by
  velvet_vcgen [optionAt] with (expose_names; try finish)
  exact optionAt_iff _ _ _

prove_correct hasOption by
  velvet_vcgen [hasOption] with expose_names
  all_goals try rw [← optionAt_iff] at ensures_1
  all_goals try grind

prove_correct isWindowsDrive by
  velvet_vcgen [isWindowsDrive] with (expose_names; try finish)

prove_correct spotDrive9p by
  velvet_vcgen [spotDrive9p] with expose_names
  exact ensures_1.mpr (Or.inr ⟨rfl, 3, by decide +kernel, by decide +kernel⟩)

prove_correct spotDriveWithMetadata by
  velvet_vcgen [spotDriveWithMetadata] with expose_names
  exact ensures_1.mpr (Or.inr ⟨rfl, 11, by decide +kernel, by decide +kernel⟩)

prove_correct spotOptionAtEnd by
  velvet_vcgen [spotOptionAtEnd] with expose_names
  exact ensures_1.mpr (Or.inr ⟨rfl, 3, by decide +kernel, by decide +kernel⟩)

prove_correct spotDrvfsType by
  velvet_vcgen [spotDrvfsType] with expose_names
  exact ensures_1.mpr (Or.inl rfl)

prove_correct spotDriversNotDrive by
  velvet_vcgen [spotDriversNotDrive] with expose_names
  cases a
  · rfl
  · exact absurd (ensures_1.mp rfl) (by decide +kernel)

prove_correct spotLongerOptionNotDrive by
  velvet_vcgen [spotLongerOptionNotDrive] with expose_names
  cases a
  · rfl
  · exact absurd (ensures_1.mp rfl) (by decide +kernel)

prove_correct spotOptionPrefixNotDrive by
  velvet_vcgen [spotOptionPrefixNotDrive] with expose_names
  cases a
  · rfl
  · exact absurd (ensures_1.mp rfl) (by decide +kernel)

prove_correct spotTmpfsNotDrive by
  velvet_vcgen [spotTmpfsNotDrive] with expose_names
  cases a
  · rfl
  · exact absurd (ensures_1.mp rfl) (by decide +kernel)

prove_correct spotExt4NotDrive by
  velvet_vcgen [spotExt4NotDrive] with expose_names
  cases a
  · rfl
  · exact absurd (ensures_1.mp rfl) (by decide +kernel)
