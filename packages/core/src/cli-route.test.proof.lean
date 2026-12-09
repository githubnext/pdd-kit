import «cli-route.test.def»

set_option velvet.semantics.termination "total"

prove_correct spotCommandWords by
  velvet_vcgen [spotCommandWords]
  simp [Pure.spotCommandWords, isCommandWord_spec]

prove_correct spotToolKeepsOptions by
  velvet_vcgen [spotToolKeepsOptions]
  simp only [Pure.spotToolKeepsOptions]
  have h := routeLeadingWords_spec #["tool", "verus", "--help", "-x", "--"]
  simp at h
  exact h

prove_correct spotSetupKeepsWords by
  velvet_vcgen [spotSetupKeepsWords]
  simp only [Pure.spotSetupKeepsWords]
  have h := routeLeadingWords_spec #["setup", "--dry-run", "--agents", "claude", "--no-such-option"]
  simp at h
  exact h

prove_correct spotUninstallKeepsWords by
  velvet_vcgen [spotUninstallKeepsWords]
  simp only [Pure.spotUninstallKeepsWords]
  have h := routeLeadingWords_spec #["uninstall", "--yes", "--purge"]
  simp at h
  exact h

prove_correct spotHelpUninstall by
  velvet_vcgen [spotHelpUninstall]
  simp only [Pure.spotHelpUninstall]
  have h := routeLeadingWords_spec #["help", "uninstall"]
  simp at h
  exact h

prove_correct spotOptionFirstParses by
  velvet_vcgen [spotOptionFirstParses]
  simp only [Pure.spotOptionFirstParses]
  have h := routeLeadingWords_spec #["--help", "tool"]
  simp at h
  exact h

prove_correct spotUnknownCommand by
  velvet_vcgen [spotUnknownCommand]
  simp only [Pure.spotUnknownCommand]
  have h := routeParsed_spec #["provision"] false false
  simp [isCommandWord_spec] at h
  exact h

prove_correct spotUnknownCommandBeatsOptions by
  velvet_vcgen [spotUnknownCommandBeatsOptions]
  simp only [Pure.spotUnknownCommandBeatsOptions]
  have h := routeParsed_spec #["provision", "tool"] true true
  simp [isCommandWord_spec] at h
  exact h

prove_correct spotUnknownHelpTopic by
  velvet_vcgen [spotUnknownHelpTopic]
  simp only [Pure.spotUnknownHelpTopic]
  have h := routeParsed_spec #["help", "provision"] false false
  simp [isCommandWord_spec] at h
  exact h

prove_correct spotHelpTool by
  velvet_vcgen [spotHelpTool]
  simp only [Pure.spotHelpTool]
  have h := routeParsed_spec #["tool"] true false
  simp [isCommandWord_spec] at h
  exact h

prove_correct spotHelpMcp by
  velvet_vcgen [spotHelpMcp]
  simp only [Pure.spotHelpMcp]
  have h := routeParsed_spec #["help", "mcp"] false false
  simp [isCommandWord_spec] at h
  exact h

prove_correct spotMcpHelpWithWords by
  velvet_vcgen [spotMcpHelpWithWords]
  simp only [Pure.spotMcpHelpWithWords]
  have h := routeParsed_spec #["mcp", "provision"] true false
  simp [isCommandWord_spec] at h
  exact h

prove_correct spotMcpWords by
  velvet_vcgen [spotMcpWords]
  simp only [Pure.spotMcpWords]
  have h := routeParsed_spec #["mcp", "a", "b"] false false
  simp [isCommandWord_spec] at h
  exact h
