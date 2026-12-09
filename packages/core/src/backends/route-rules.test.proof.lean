import «route-rules.test.def»

set_option velvet.semantics.termination "total"

prove_correct spotPlanWins by
  velvet_vcgen [spotPlanWins] with (expose_names)
  have h := firstRoute_spec true "verus" true "lemmascript" SubjectOrNone.protocol true "pulse-c" true "lemmascript"
  simp only [Pure.spotPlanWins]
  generalize firstRoute _ _ _ _ _ _ _ _ _ = r at *
  obtain ⟨b, v, m⟩ := r
  cases v <;> simp_all

prove_correct spotUnitSettingNext by
  velvet_vcgen [spotUnitSettingNext] with (expose_names)
  have h := firstRoute_spec false "" true "lemmascript" SubjectOrNone.protocol true "pulse-c" true "verus"
  simp only [Pure.spotUnitSettingNext]
  generalize firstRoute _ _ _ _ _ _ _ _ _ = r at *
  obtain ⟨b, v, m⟩ := r
  cases v <;> simp_all

prove_correct spotExplicitRefusalStops by
  velvet_vcgen [spotExplicitRefusalStops] with (expose_names)
  have h := afterAnswer_spec { backend := "lemmascript", via := Via.«unit-setting», model := "" } false true true "tla" #["lemmascript"]
  simp only [Pure.spotExplicitRefusalStops]
  generalize afterAnswer _ _ _ _ _ _ = r at *
  obtain ⟨a, b⟩ := r
  cases a <;> simp_all (config := { decide := true })

prove_correct spotProtocolGoesToTla by
  velvet_vcgen [spotProtocolGoesToTla] with (expose_names)
  have h := firstRoute_spec false "" false "" SubjectOrNone.protocol true "lemmascript" true "lemmascript"
  simp only [Pure.spotProtocolGoesToTla]
  generalize firstRoute _ _ _ _ _ _ _ _ _ = r at *
  obtain ⟨b, v, m⟩ := r
  cases v <;> simp_all

prove_correct spotStateMachineLanguageFirst by
  velvet_vcgen [spotStateMachineLanguageFirst] with (expose_names)
  have h := firstRoute_spec false "" false "" SubjectOrNone.«state-machine» false "" true "lemmascript"
  simp only [Pure.spotStateMachineLanguageFirst]
  generalize firstRoute _ _ _ _ _ _ _ _ _ = r at *
  obtain ⟨b, v, m⟩ := r
  cases v <;> simp_all

prove_correct spotStateMachineKeepsModel by
  velvet_vcgen [spotStateMachineKeepsModel] with (expose_names)
  have h := firstRoute_spec false "" false "" SubjectOrNone.«state-machine» false "" true "lemmascript"
  simp only [Pure.spotStateMachineKeepsModel]
  generalize firstRoute _ _ _ _ _ _ _ _ _ = r at *
  obtain ⟨b, v, m⟩ := r
  cases v <;> simp_all

prove_correct spotRefusedStateMachineGoesToTla by
  velvet_vcgen [spotRefusedStateMachineGoesToTla] with (expose_names)
  have h := afterAnswer_spec { backend := "lemmascript", via := Via.«language-default», model := "tla" } false true false "" #["lemmascript"]
  simp only [Pure.spotRefusedStateMachineGoesToTla]
  generalize afterAnswer _ _ _ _ _ _ = r at *
  obtain ⟨a, b⟩ := r
  cases a <;> simp_all (config := { decide := true })

prove_correct spotStateMachineWithoutLanguage by
  velvet_vcgen [spotStateMachineWithoutLanguage] with (expose_names)
  have h := firstRoute_spec false "" false "" SubjectOrNone.«state-machine» false "" false ""
  simp only [Pure.spotStateMachineWithoutLanguage]
  generalize firstRoute _ _ _ _ _ _ _ _ _ = r at *
  obtain ⟨b, v, m⟩ := r
  cases v <;> simp_all

prove_correct spotNoBackendStaysTrusted by
  velvet_vcgen [spotNoBackendStaysTrusted] with (expose_names)
  have h := firstRoute_spec false "" false "" SubjectOrNone.«stateful-or-async» false "" false ""
  simp only [Pure.spotNoBackendStaysTrusted]
  generalize firstRoute _ _ _ _ _ _ _ _ _ = r at *
  obtain ⟨b, v, m⟩ := r
  cases v <;> simp_all

prove_correct spotRefusalWithoutFallbackStaysTrusted by
  velvet_vcgen [spotRefusalWithoutFallbackStaysTrusted] with (expose_names)
  have h := afterAnswer_spec { backend := "lemmascript", via := Via.«language-default», model := "" } false true false "" #["lemmascript"]
  simp only [Pure.spotRefusalWithoutFallbackStaysTrusted]
  generalize afterAnswer _ _ _ _ _ _ = r at *
  obtain ⟨a, b⟩ := r
  cases a <;> simp_all (config := { decide := true })

prove_correct spotTriedFallbackRepeats by
  velvet_vcgen [spotTriedFallbackRepeats] with (expose_names)
  have h := afterAnswer_spec { backend := "verus", via := Via.«language-default», model := "" } false false true "verus" #["verus", "lemmascript"]
  simp only [Pure.spotTriedFallbackRepeats]
  generalize afterAnswer _ _ _ _ _ _ = r at *
  obtain ⟨a, b⟩ := r
  cases a <;> simp_all (config := { decide := true })

prove_correct spotRepeatNamesTheFallback by
  velvet_vcgen [spotRepeatNamesTheFallback] with (expose_names)
  have h := afterAnswer_spec { backend := "verus", via := Via.«language-default», model := "tla" } false false true "lemmascript" #["verus", "tla", "lemmascript"]
  simp only [Pure.spotRepeatNamesTheFallback]
  generalize afterAnswer _ _ _ _ _ _ = r at *
  obtain ⟨a, b⟩ := r
  cases a <;> simp_all (config := { decide := true })

prove_correct spotTakenIsKept by
  velvet_vcgen [spotTakenIsKept] with (expose_names)
  have h := afterAnswer_spec { backend := "verus", via := Via.plan, model := "" } true true false "" #["verus"]
  simp only [Pure.spotTakenIsKept]
  generalize afterAnswer _ _ _ _ _ _ = r at *
  obtain ⟨a, b⟩ := r
  cases a <;> simp_all (config := { decide := true })
