import «toolchain-rules.def»
import «toolchain-rules.spec»

set_option velvet.semantics.termination "total"

open ToolchainRules

prove_correct leanOverrides by
  velvet_vcgen [leanOverrides] with (expose_names; try finish)

prove_correct replacedName by
  velvet_vcgen [replacedName] with (expose_names; try finish)
  simp [Pure.replacedName]

prove_correct keptVariables by
  velvet_vcgen [keptVariables] with (expose_names; try finish)
  intro k hk
  rw [push_get_bool kept (!a) k (by omega)]
  split
  · exact invariant_3 k (by omega)
  · have hk' : k = «at» := by omega
    subst hk'
    cases a <;> simp_all [Pure.replacedName]

prove_correct pathIndex by
  velvet_vcgen [pathIndex] with (expose_names; try finish)

prove_correct pinnedSettings by
  velvet_vcgen [pinnedSettings] with (expose_names; try finish)
  all_goals (try intro k h1 h2; try (have : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 := by omega
                                     rcases this with rfl | rfl | rfl | rfl | rfl | rfl))
  all_goals (try intros)
  all_goals simp_all (config := { decide := true }) [Pure.pinnedSettings, Pure.replacedName, Pure.leanOverrides]

prove_correct toolchainParts by
  velvet_vcgen [toolchainParts] with (expose_names; try finish)
  · intro h; unfold Pure.toolchainParts; simp [h]
  · intro h
    unfold Pure.toolchainParts
    simp only [show ¬ (JSString.indexOf text ":" < 0) by omega, ↓reduceIte]
    split_ifs <;> rfl
  · intro h; exact (parts_facts text h).1
  · intro h; exact (parts_facts text h).2
  · intro h
    unfold Pure.toolchainParts at h ⊢
    simp only at h ⊢
    split_ifs at h ⊢ <;> simp_all

prove_correct isDigit by
  velvet_vcgen [isDigit] with (expose_names; try finish)

prove_correct digitsEnd by
  velvet_vcgen [digitsEnd] with (expose_names; try finish)
  · exact digitsEnd_ge s p
  · exact digitsEnd_le s p
  · exact digitsEnd_digits s p
  · exact digitsEnd_stop s p

prove_correct isReleaseNumber by
  velvet_vcgen [isReleaseNumber] with (expose_names; try finish)
  exact release_iff t

prove_correct toolchainTag by
  velvet_vcgen [toolchainTag] with (expose_names; try finish)
  all_goals (try intro h)
  all_goals simp_all [Pure.toolchainTag]

prove_correct spotKeepsOtherVariable by
  velvet_vcgen [spotKeepsOtherVariable] with (expose_names; try finish)
  have h := ensures_2 0 (by simp)
  simp (config := { decide := true }) [Pure.replacedName, Pure.leanOverrides] at h
  simpa using h

prove_correct spotDropsOverride by
  velvet_vcgen [spotDropsOverride] with (expose_names; try finish)
  have h := ensures_2 1 (by simp)
  simp (config := { decide := true }) [Pure.replacedName, Pure.leanOverrides] at h
  simpa using h

prove_correct spotDropsToolchainVariable by
  velvet_vcgen [spotDropsToolchainVariable] with (expose_names; try finish)
  have h := ensures_2 0 (by simp)
  simp (config := { decide := true }) at h
  simpa using h

prove_correct spotDropsPath by
  velvet_vcgen [spotDropsPath] with (expose_names; try finish)
  have h := ensures_2 0 (by simp)
  simp (config := { decide := true }) at h
  simpa using h

prove_correct spotKeepsLongerName by
  velvet_vcgen [spotKeepsLongerName] with (expose_names; try finish)
  have h := ensures_2 0 (by simp)
  simp (config := { decide := true }) [Pure.replacedName, Pure.leanOverrides] at h
  simpa using h

prove_correct spotPathFirstOnWindows by
  velvet_vcgen [spotPathFirstOnWindows] with (expose_names; try finish)
  decide

prove_correct spotPathAloneWhenEmpty by
  velvet_vcgen [spotPathAloneWhenEmpty] with (expose_names; try finish)
  decide

prove_correct spotPathKeepsSpelling by
  velvet_vcgen [spotPathKeepsSpelling] with (expose_names; try finish)
  decide

prove_correct spotNamesPinnedToolchain by
  velvet_vcgen [spotNamesPinnedToolchain] with (expose_names; try finish)
  decide

prove_correct spotOverrideLeanOff by
  velvet_vcgen [spotOverrideLeanOff] with (expose_names; try finish)
  decide

prove_correct spotElanEmpty by
  velvet_vcgen [spotElanEmpty] with (expose_names; try finish)
  decide

prove_correct spotFirstPath by
  velvet_vcgen [spotFirstPath] with (expose_names; try finish)

prove_correct spotNoPath by
  velvet_vcgen [spotNoPath] with (expose_names; try finish)

prove_correct spotBareRelease by
  velvet_vcgen [spotBareRelease] with (expose_names; try finish)
  simp (config := { decide := true }) [Pure.spotBareRelease, Pure.toolchainTag, Pure.isReleaseNumber, Pure.digitsEnd, JSString.slice]

prove_correct spotReleaseCandidate by
  velvet_vcgen [spotReleaseCandidate] with (expose_names; try finish)
  simp (config := { decide := true }) [Pure.spotReleaseCandidate, Pure.toolchainTag, Pure.isReleaseNumber, Pure.digitsEnd, JSString.slice]

prove_correct spotTaggedRelease by
  velvet_vcgen [spotTaggedRelease] with (expose_names; try finish)
  simp (config := { decide := true }) [Pure.spotTaggedRelease, Pure.toolchainTag, Pure.isReleaseNumber, Pure.digitsEnd, JSString.slice]

prove_correct spotTwoParts by
  velvet_vcgen [spotTwoParts] with (expose_names; try finish)
  simp (config := { decide := true }) [Pure.spotTwoParts, Pure.toolchainTag, Pure.isReleaseNumber, Pure.digitsEnd, JSString.slice]

prove_correct spotRcWithoutNumber by
  velvet_vcgen [spotRcWithoutNumber] with (expose_names; try finish)
  simp (config := { decide := true }) [Pure.spotRcWithoutNumber, Pure.toolchainTag, Pure.isReleaseNumber, Pure.digitsEnd, JSString.slice]

prove_correct spotChannel by
  velvet_vcgen [spotChannel] with (expose_names; try finish)
  simp (config := { decide := true }) [Pure.spotChannel, Pure.toolchainTag, Pure.isReleaseNumber, Pure.digitsEnd, JSString.slice]

prove_correct spotDatedNightly by
  velvet_vcgen [spotDatedNightly] with (expose_names; try finish)
  simp (config := { decide := true }) [Pure.spotDatedNightly, Pure.toolchainTag, Pure.isReleaseNumber, Pure.digitsEnd, JSString.slice]

prove_correct spotSplitsAtFirstColon by
  velvet_vcgen [spotSplitsAtFirstColon] with (expose_names; try finish)
  decide

prove_correct spotNoColonIsLean by
  velvet_vcgen [spotNoColonIsLean] with (expose_names; try finish)
  decide

prove_correct spotForkOwner by
  velvet_vcgen [spotForkOwner] with (expose_names; try finish)
  decide

prove_correct spotTwoSlashes by
  velvet_vcgen [spotTwoSlashes] with (expose_names; try finish)
  decide

prove_correct spotNoSlash by
  velvet_vcgen [spotNoSlash] with (expose_names; try finish)
  decide

prove_correct spotPathFirstOnPosix by
  velvet_vcgen [spotPathFirstOnPosix] with (expose_names; try finish)
  decide

prove_correct spotElanHome by
  velvet_vcgen [spotElanHome] with (expose_names; try finish)
  decide

prove_correct spotLeanProgram by
  velvet_vcgen [spotLeanProgram] with (expose_names; try finish)
  decide

prove_correct spotLeanSysroot by
  velvet_vcgen [spotLeanSysroot] with (expose_names; try finish)
  decide

prove_correct spotEmptyOwnerSplits by
  velvet_vcgen [spotEmptyOwnerSplits] with (expose_names; try finish)
  decide

prove_correct spotVersionAfterLeadingColon by
  velvet_vcgen [spotVersionAfterLeadingColon] with (expose_names; try finish)
  decide
