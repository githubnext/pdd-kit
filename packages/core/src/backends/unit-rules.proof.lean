import «unit-rules.def»
import «unit-rules.spec»

set_option velvet.semantics.termination "total"

open UnitRules

prove_correct isLocationDigit by
  velvet_vcgen [isLocationDigit] with (expose_names; try finish)

prove_correct locationRangeFrom by
  velvet_vcgen [locationRangeFrom] with (expose_names; try finish)

prove_correct locationAnchorFrom by
  velvet_vcgen [locationAnchorFrom] with (expose_names; try finish)

prove_correct locationAt by
  velvet_vcgen [locationAt] with (expose_names; try finish)

prove_correct withoutLocation by
  velvet_vcgen [withoutLocation] with (expose_names; try finish)

prove_correct testFolderAt by
  velvet_vcgen [testFolderAt] with (expose_names; try finish)

prove_correct lastNameStart by
  velvet_vcgen [lastNameStart] with (expose_names; try finish)

prove_correct lastDotIn by
  velvet_vcgen [lastDotIn] with (expose_names; try finish)

prove_correct isTestName by
  velvet_vcgen [isTestName] with (expose_names; try finish)

prove_correct isTestPath by
  velvet_vcgen [isTestPath] with (expose_names; try finish)

prove_correct mentionsFrom by
  velvet_vcgen [mentionsFrom] with (expose_names; try finish)

prove_correct firstMentioned by
  velvet_vcgen [firstMentioned] with (expose_names; try finish)

prove_correct exactSetting by
  velvet_vcgen [exactSetting] with (expose_names; try finish)

prove_correct keyEnd by
  velvet_vcgen [keyEnd] with (expose_names; try finish)

prove_correct startsAnyFrom by
  velvet_vcgen [startsAnyFrom] with (expose_names; try finish)

prove_correct folderKey by
  velvet_vcgen [folderKey] with (expose_names; try finish)

prove_correct unitWidth by
  velvet_vcgen [unitWidth] with (expose_names; try finish)

prove_correct widthOf by
  velvet_vcgen [widthOf] with (expose_names; try finish)

prove_correct keyWidth by
  velvet_vcgen [keyWidth] with (expose_names; try finish)

prove_correct folderSetting by
  velvet_vcgen [folderSetting] with (expose_names; try finish)

prove_correct isModuleChar by
  velvet_vcgen [isModuleChar] with (expose_names; try finish)

prove_correct capitalOf by
  velvet_vcgen [capitalOf] with (expose_names; try finish)

prove_correct moduleWordsPrefix by
  velvet_vcgen [moduleWordsPrefix] with (expose_names; try finish)

prove_correct tlaModuleName by
  velvet_vcgen [tlaModuleName] with (expose_names; try finish)
  · rw [moduleWordsPrefix_zero]
  · rw [invariant_2, moduleWordsPrefix_succ, ensures_1_2, ← ensures_1]
    simp only [if_cond, Bool.true_eq_false, ↓reduceIte]
    have : pos = 0 ∨ Pure.isModuleChar (JSString.slice name (↑pos - 1) ↑pos) = false := by
      rw [← ensures_1_1]; cases a_1 <;> simp_all
    simp [this]
  · rw [invariant_2, moduleWordsPrefix_succ, ← ensures_1]
    simp only [if_cond, Bool.true_eq_false, ↓reduceIte]
    have : ¬ (pos = 0 ∨ Pure.isModuleChar (JSString.slice name (↑pos - 1) ↑pos) = false) := by
      rw [← ensures_1_1]; cases a_1 <;> simp_all
    simp [this]
  · rw [invariant_2, moduleWordsPrefix_succ, ← ensures_1]
    simp [if_cond]

prove_correct spotLineRangeCut by
  velvet_vcgen [spotLineRangeCut] with (expose_names; try finish)
  obtain ⟨k, hk, ha, hc, hall⟩ := ensures_1
  have hk' : k = 7 := first_index_unique (fun j => Pure.locationAt "src/a.c:18-27" j = true) _ k 7 hk (by decide) hc
    (Or.inr (by simp (config := { decide := true }) [Pure.locationAt, Pure.locationRangeFrom]))
    hall (by intro j hj; rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6) with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
  subst hk'
  rw [ha]
  decide

prove_correct spotAnchorCut by
  velvet_vcgen [spotAnchorCut] with (expose_names; try finish)
  obtain ⟨k, hk, ha, hc, hall⟩ := ensures_1
  have hk' : k = 7 := first_index_unique (fun j => Pure.locationAt "src/a.c#L18-L27" j = true) _ k 7 hk (by decide) hc
    (Or.inr (by simp (config := { decide := true }) [Pure.locationAt, Pure.locationAnchorFrom]))
    hall (by intro j hj; rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6) with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
  subst hk'
  rw [ha]
  decide

prove_correct spotDriveColonKept by
  velvet_vcgen [spotDriveColonKept] with (expose_names; try finish)
  obtain ⟨k, hk, ha, hc, hall⟩ := ensures_1
  have hk' : k = 6 := first_index_unique (fun j => Pure.locationAt "C:/a.c:3" j = true) _ k 6 hk (by decide) hc
    (Or.inr (by simp (config := { decide := true }) [Pure.locationAt, Pure.locationRangeFrom]))
    hall (by intro j hj; rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5) with rfl | rfl | rfl | rfl | rfl | rfl <;> simp (config := { decide := true }) [Pure.locationAt, Pure.locationRangeFrom])
  subst hk'
  rw [ha]
  decide

prove_correct spotBareColonKept by
  velvet_vcgen [spotBareColonKept] with (expose_names; try finish)
  obtain ⟨k, hk, ha, hc, hall⟩ := ensures_1
  have hk' : k = 8 := first_index_unique (fun j => Pure.locationAt "src/a.c:" j = true) _ k 8 hk (by decide) hc
    (Or.inl (by decide))
    hall (by intro j hj; rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp (config := { decide := true }) [Pure.locationAt, Pure.locationRangeFrom])
  subst hk'
  rw [ha]
  decide

prove_correct spotTestsFolder by
  velvet_vcgen [spotTestsFolder] with (expose_names; try finish)
  rw [ensures_1]
  exact Or.inl ⟨4, by decide, by decide⟩

prove_correct spotSpecFolderNotTest by
  velvet_vcgen [spotSpecFolderNotTest] with (expose_names; try finish)
  revert ensures_1; cases a <;> simp (config := { decide := true }) [Pure.isTestName, Pure.lastNameStart, Pure.lastDotIn]

prove_correct spotTestName by
  velvet_vcgen [spotTestName] with (expose_names; try finish)
  rw [ensures_1]
  right
  simp (config := { decide := true }) [Pure.isTestName, Pure.lastNameStart, Pure.lastDotIn]

prove_correct spotTestWithoutExtension by
  velvet_vcgen [spotTestWithoutExtension] with (expose_names; try finish)
  revert ensures_1; cases a <;> simp (config := { decide := true }) [Pure.isTestName, Pure.lastNameStart, Pure.lastDotIn]

prove_correct spotContestNotTest by
  velvet_vcgen [spotContestNotTest] with (expose_names; try finish)
  revert ensures_1; cases a <;> simp (config := { decide := true }) [Pure.isTestName, Pure.lastNameStart, Pure.lastDotIn]

prove_correct spotPlanOrder by
  velvet_vcgen [spotPlanOrder] with (expose_names; try finish)
  have h40 := ensures_4 0 (by decide)
  have hb : Pure.mentionsFrom "f in src/a.ts, beside src/b.ts" "src/b.ts" 0 = true := by
    simp (config := { decide := true }) [Pure.mentionsFrom]
  simp [hb] at h40 ensures_2
  omega

prove_correct spotNoFileMentioned by
  velvet_vcgen [spotNoFileMentioned] with (expose_names; try finish)
  have hn : Pure.mentionsFrom "the parser" "src/a.ts" 0 = false := by
    simp (config := { decide := true }) [Pure.mentionsFrom]
  simp at ensures_2
  by_contra h
  have h0 : a = 0 := by omega
  subst h0
  have h3 := ensures_3 (by decide)
  simp [hn] at h3

prove_correct spotNameFirst by
  velvet_vcgen [spotNameFirst] with (expose_names; try finish)

prove_correct spotDeepestFolder by
  velvet_vcgen [spotDeepestFolder] with (expose_names; try finish)
  have f0 : Pure.folderKey "lib" { toList := ["lib/crypto/sum.c"] } = true := by
    simp (config := { decide := true }) [Pure.folderKey, Pure.keyEnd, Pure.startsAnyFrom, JSString.slice]
  have e0 : Pure.keyWidth "lib" = 3 := by
    simp (config := { decide := true }) [Pure.keyWidth, Pure.widthOf, Pure.unitWidth, Pure.keyEnd, JSString.slice]
  have h40 := ensures_4 0 (by decide)
  have h50 := ensures_5 0
  have f1 : Pure.folderKey "lib/crypto/" { toList := ["lib/crypto/sum.c"] } = true := by
    simp (config := { decide := true }) [Pure.folderKey, Pure.keyEnd, Pure.startsAnyFrom, JSString.slice]
  have e1 : Pure.keyWidth "lib/crypto/" = 10 := by
    simp (config := { decide := true }) [Pure.keyWidth, Pure.widthOf, Pure.unitWidth, Pure.keyEnd, JSString.slice]
  have h41 := ensures_4 1 (by decide)
  have h51 := ensures_5 1
  simp at ensures_1 ensures_2
  have hr : a = 0 - 1 ∨ a = 0 ∨ a = 1 := by omega
  rcases hr with rfl | rfl | rfl <;> simp [f0, e0, f1, e1] at ensures_3 h40 h50 h41 h51 ⊢

prove_correct spotWholeFolderNames by
  velvet_vcgen [spotWholeFolderNames] with (expose_names; try finish)
  have f0 : Pure.folderKey "lib/cry" { toList := ["lib/crypto/sum.c"] } = false := by
    simp (config := { decide := true }) [Pure.folderKey, Pure.keyEnd, Pure.startsAnyFrom, JSString.slice]
  have e0 : Pure.keyWidth "lib/cry" = 7 := by
    simp (config := { decide := true }) [Pure.keyWidth, Pure.widthOf, Pure.unitWidth, Pure.keyEnd, JSString.slice]
  have h40 := ensures_4 0 (by decide)
  have h50 := ensures_5 0
  have f1 : Pure.folderKey "lib" { toList := ["lib/crypto/sum.c"] } = true := by
    simp (config := { decide := true }) [Pure.folderKey, Pure.keyEnd, Pure.startsAnyFrom, JSString.slice]
  have e1 : Pure.keyWidth "lib" = 3 := by
    simp (config := { decide := true }) [Pure.keyWidth, Pure.widthOf, Pure.unitWidth, Pure.keyEnd, JSString.slice]
  have h41 := ensures_4 1 (by decide)
  have h51 := ensures_5 1
  simp at ensures_1 ensures_2
  have hr : a = 0 - 1 ∨ a = 0 ∨ a = 1 := by omega
  rcases hr with rfl | rfl | rfl <;> simp [f0, e0, f1, e1] at ensures_3 h40 h50 h41 h51 ⊢

prove_correct spotFirstOfEqualFolders by
  velvet_vcgen [spotFirstOfEqualFolders] with (expose_names; try finish)
  have f0 : Pure.folderKey "lib/" { toList := ["lib/sum.c"] } = true := by
    simp (config := { decide := true }) [Pure.folderKey, Pure.keyEnd, Pure.startsAnyFrom, JSString.slice]
  have e0 : Pure.keyWidth "lib/" = 3 := by
    simp (config := { decide := true }) [Pure.keyWidth, Pure.widthOf, Pure.unitWidth, Pure.keyEnd, JSString.slice]
  have h40 := ensures_4 0 (by decide)
  have h50 := ensures_5 0
  have f1 : Pure.folderKey "lib" { toList := ["lib/sum.c"] } = true := by
    simp (config := { decide := true }) [Pure.folderKey, Pure.keyEnd, Pure.startsAnyFrom, JSString.slice]
  have e1 : Pure.keyWidth "lib" = 3 := by
    simp (config := { decide := true }) [Pure.keyWidth, Pure.widthOf, Pure.unitWidth, Pure.keyEnd, JSString.slice]
  have h41 := ensures_4 1 (by decide)
  have h51 := ensures_5 1
  simp at ensures_1 ensures_2
  have hr : a = 0 - 1 ∨ a = 0 ∨ a = 1 := by omega
  rcases hr with rfl | rfl | rfl <;> simp [f0, e0, f1, e1] at ensures_3 h40 h50 h41 h51 ⊢

prove_correct spotSlashesNoFolder by
  velvet_vcgen [spotSlashesNoFolder] with (expose_names; try finish)
  have f0 : Pure.folderKey "/" { toList := ["/lib/sum.c"] } = false := by
    simp (config := { decide := true }) [Pure.folderKey, Pure.keyEnd, Pure.startsAnyFrom, JSString.slice]
  have e0 : Pure.keyWidth "/" = 0 := by
    simp (config := { decide := true }) [Pure.keyWidth, Pure.widthOf, Pure.keyEnd, JSString.slice]
  have h40 := ensures_4 0 (by decide)
  have h50 := ensures_5 0
  have f1 : Pure.folderKey "//" { toList := ["/lib/sum.c"] } = false := by
    simp (config := { decide := true }) [Pure.folderKey, Pure.keyEnd, Pure.startsAnyFrom, JSString.slice]
  have e1 : Pure.keyWidth "//" = 0 := by
    simp (config := { decide := true }) [Pure.keyWidth, Pure.widthOf, Pure.keyEnd, JSString.slice]
  have h41 := ensures_4 1 (by decide)
  have h51 := ensures_5 1
  simp at ensures_1 ensures_2
  have hr : a = 0 - 1 ∨ a = 0 ∨ a = 1 := by omega
  rcases hr with rfl | rfl | rfl <;> simp [f0, e0, f1, e1] at ensures_3 h40 h50 h41 h51 ⊢

prove_correct spotModuleWords by
  velvet_vcgen [spotModuleWords] with (expose_names; try finish)
  have hw : Pure.moduleWordsPrefix "send a Chat message" "send a Chat message".length = "SendAChatMessage" := by
    simp (config := { decide := true }) [Pure.moduleWordsPrefix, Pure.capitalOf, JSString.slice, JSString.indexOf, JSString.indexOf.go]
  simp (config := { decide := true }) [hw, Pure.isLocationDigit, JSString.indexOf, JSString.indexOf.go, JSString.slice] at ensures_1 ensures_2 ensures_3
  exact ensures_3

prove_correct spotLeadingDigit by
  velvet_vcgen [spotLeadingDigit] with (expose_names; try finish)
  have hw : Pure.moduleWordsPrefix "2pc commit" "2pc commit".length = "2pcCommit" := by
    simp (config := { decide := true }) [Pure.moduleWordsPrefix, Pure.capitalOf, JSString.slice, JSString.indexOf, JSString.indexOf.go]
  simp (config := { decide := true }) [hw, Pure.isLocationDigit, JSString.indexOf, JSString.indexOf.go, JSString.slice] at ensures_1 ensures_2 ensures_3
  exact ensures_2

prove_correct spotNoWord by
  velvet_vcgen [spotNoWord] with (expose_names; try finish)
  have hw : Pure.moduleWordsPrefix "--" "--".length = "" := by
    simp (config := { decide := true }) [Pure.moduleWordsPrefix]
  simp (config := { decide := true }) [hw, Pure.isLocationDigit, JSString.indexOf, JSString.indexOf.go, JSString.slice] at ensures_1 ensures_2 ensures_3
  exact ensures_1

prove_correct spotNonAsciiSplits by
  velvet_vcgen [spotNonAsciiSplits] with (expose_names; try finish)
  have hw : Pure.moduleWordsPrefix "café au lait" "café au lait".length = "CafAuLait" := by
    simp (config := { decide := true }) [Pure.moduleWordsPrefix, Pure.capitalOf, JSString.slice, JSString.indexOf, JSString.indexOf.go]
  simp (config := { decide := true }) [hw, Pure.isLocationDigit, JSString.indexOf, JSString.indexOf.go, JSString.slice] at ensures_1 ensures_2 ensures_3
  exact ensures_3


prove_correct spotColonJoinedRange by
  velvet_vcgen [spotColonJoinedRange] with (expose_names; try finish)
  obtain ⟨k, hk, ha, hc, hall⟩ := ensures_1
  have hk' : k = 7 := first_index_unique (fun j => Pure.locationAt "src/a.c:3:4" j = true) _ k 7 hk (by decide) hc
    (Or.inr (by simp (config := { decide := true }) [Pure.locationAt, Pure.locationRangeFrom]))
    hall (by intro j hj; rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6) with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
  subst hk'
  rw [ha]
  decide

prove_correct spotDashFirstKept by
  velvet_vcgen [spotDashFirstKept] with (expose_names; try finish)
  obtain ⟨k, hk, ha, hc, hall⟩ := ensures_1
  have hk' : k = 10 := first_index_unique (fun j => Pure.locationAt "src/a.c:-3" j = true) _ k 10 hk (by decide) hc
    (Or.inl (by decide))
    hall (by intro j hj; rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp (config := { decide := true }) [Pure.locationAt, Pure.locationRangeFrom])
  subst hk'
  rw [ha]
  decide

prove_correct spotOneLineAnchorCut by
  velvet_vcgen [spotOneLineAnchorCut] with (expose_names; try finish)
  obtain ⟨k, hk, ha, hc, hall⟩ := ensures_1
  have hk' : k = 7 := first_index_unique (fun j => Pure.locationAt "src/a.c#L5" j = true) _ k 7 hk (by decide) hc
    (Or.inr (by simp (config := { decide := true }) [Pure.locationAt, Pure.locationAnchorFrom]))
    hall (by intro j hj; rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6) with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
  subst hk'
  rw [ha]
  decide

prove_correct spotAnchorWithoutSecondL by
  velvet_vcgen [spotAnchorWithoutSecondL] with (expose_names; try finish)
  obtain ⟨k, hk, ha, hc, hall⟩ := ensures_1
  have hk' : k = 7 := first_index_unique (fun j => Pure.locationAt "src/a.c#L18-27" j = true) _ k 7 hk (by decide) hc
    (Or.inr (by simp (config := { decide := true }) [Pure.locationAt, Pure.locationAnchorFrom]))
    hall (by intro j hj; rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6) with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
  subst hk'
  rw [ha]
  decide

prove_correct spotOpenAnchorKept by
  velvet_vcgen [spotOpenAnchorKept] with (expose_names; try finish)
  obtain ⟨k, hk, ha, hc, hall⟩ := ensures_1
  have hk' : k = 12 := first_index_unique (fun j => Pure.locationAt "src/a.c#L18-" j = true) _ k 12 hk (by decide) hc
    (Or.inl (by decide))
    hall (by intro j hj; rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 ∨ j = 10 ∨ j = 11) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp (config := { decide := true }) [Pure.locationAt, Pure.locationAnchorFrom])
  subst hk'
  rw [ha]
  decide

prove_correct spotTestFolderFirst by
  velvet_vcgen [spotTestFolderFirst] with (expose_names; try finish)
  rw [ensures_1]
  exact Or.inl ⟨0, by decide, by decide⟩

prove_correct spotTestsFolderNamed by
  velvet_vcgen [spotTestsFolderNamed] with (expose_names; try finish)
  rw [ensures_1]
  exact Or.inl ⟨4, by decide, by decide⟩

prove_correct spotTestPrefix by
  velvet_vcgen [spotTestPrefix] with (expose_names; try finish)
  rw [ensures_1]
  right
  simp (config := { decide := true }) [Pure.isTestName, Pure.lastNameStart]

prove_correct spotTestSuffix by
  velvet_vcgen [spotTestSuffix] with (expose_names; try finish)
  rw [ensures_1]
  right
  simp (config := { decide := true }) [Pure.isTestName, Pure.lastNameStart, Pure.lastDotIn]

prove_correct spotSpecName by
  velvet_vcgen [spotSpecName] with (expose_names; try finish)
  rw [ensures_1]
  right
  simp (config := { decide := true }) [Pure.isTestName, Pure.lastNameStart, Pure.lastDotIn]

prove_correct spotDotTestName by
  velvet_vcgen [spotDotTestName] with (expose_names; try finish)
  rw [ensures_1]
  right
  simp (config := { decide := true }) [Pure.isTestName, Pure.lastNameStart, Pure.lastDotIn]

prove_correct spotTrailingDotNotTest by
  velvet_vcgen [spotTrailingDotNotTest] with (expose_names; try finish)
  revert ensures_1; cases a <;> simp (config := { decide := true }) [Pure.isTestName, Pure.lastNameStart, Pure.lastDotIn]

prove_correct spotZeroInRange by
  velvet_vcgen [spotZeroInRange] with (expose_names; try finish)
  obtain ⟨k, hk, ha, hc, hall⟩ := ensures_1
  have hk' : k = 7 := first_index_unique (fun j => Pure.locationAt "src/a.c:10" j = true) _ k 7 hk (by decide) hc
    (Or.inr (by simp (config := { decide := true }) [Pure.locationAt, Pure.locationRangeFrom]))
    hall (by intro j hj; rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6) with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
  subst hk'
  rw [ha]
  decide

prove_correct spotCapitalAKept by
  velvet_vcgen [spotCapitalAKept] with (expose_names; try finish)
  have hw : Pure.moduleWordsPrefix "A to Z" "A to Z".length = "AToZ" := by
    simp (config := { decide := true }) [Pure.moduleWordsPrefix, Pure.capitalOf, JSString.slice, JSString.indexOf, JSString.indexOf.go]
  simp (config := { decide := true }) [hw, JSString.slice] at ensures_1 ensures_2 ensures_3
  exact ensures_3

prove_correct spotAstralWidth by
  velvet_vcgen [spotAstralWidth] with (expose_names; try finish)
  have f0 : Pure.folderKey "😀" { toList := ["😀/a.ts", "ab/b.ts"] } = true := by
    simp (config := { decide := true }) [Pure.folderKey, Pure.keyEnd, Pure.startsAnyFrom, JSString.slice]
  have e0 : Pure.keyWidth "😀" = 2 := by
    simp (config := { decide := true }) [Pure.keyWidth, Pure.widthOf, Pure.unitWidth, Pure.keyEnd, JSString.slice]
  have h40 := ensures_4 0 (by decide)
  have h50 := ensures_5 0
  have f1 : Pure.folderKey "ab" { toList := ["😀/a.ts", "ab/b.ts"] } = true := by
    simp (config := { decide := true }) [Pure.folderKey, Pure.keyEnd, Pure.startsAnyFrom, JSString.slice]
  have e1 : Pure.keyWidth "ab" = 2 := by
    simp (config := { decide := true }) [Pure.keyWidth, Pure.widthOf, Pure.unitWidth, Pure.keyEnd, JSString.slice]
  have h41 := ensures_4 1 (by decide)
  have h51 := ensures_5 1
  simp at ensures_1 ensures_2
  have hr : a = 0 - 1 ∨ a = 0 ∨ a = 1 := by omega
  rcases hr with rfl | rfl | rfl <;> simp [f0, e0, f1, e1] at ensures_3 h40 h50 h41 h51 ⊢
