import «program-environment-rules.def»

set_option velvet.semantics.termination "total"

prove_correct isLineEnd by
  velvet_vcgen [isLineEnd] with finish

prove_correct noLineEndFrom by
  velvet_vcgen [noLineEndFrom] with finish

prove_correct startupState by
  velvet_vcgen [startupState] with finish

prove_correct shellState by
  velvet_vcgen [shellState] with (expose_names; finish [Pure.startupState, Pure.noLineEndFrom])

prove_correct pathIndex by
  velvet_vcgen [pathIndex] with (expose_names; finish)

prove_correct programKeeps by
  velvet_vcgen [programKeeps] with (expose_names; finish)

prove_correct childKeeps by
  velvet_vcgen [childKeeps] with finish [Pure.childKeeps]


/-! The spots: the shell-state rule decided on each name they give it. -/

theorem state_git : Pure.startupState "BASH_FUNC_git%%" = true := by decide +kernel
theorem state_git_older : Pure.startupState "BASH_FUNC_git()" = true := by decide +kernel
theorem state_env : Pure.startupState "BASH_ENV" = true := by decide +kernel
theorem state_shellopts : Pure.startupState "SHELLOPTS" = true := by decide +kernel
theorem state_bashopts : Pure.startupState "BASHOPTS" = true := by decide +kernel
theorem state_no_name : Pure.startupState "BASH_FUNC_%%" = false := by decide +kernel
theorem state_line_feed : Pure.startupState "BASH_FUNC_a\nb%%" = false := by decide +kernel
theorem state_return : Pure.startupState "BASH_FUNC_a\rb()" = false := by decide +kernel
theorem state_no_ending : Pure.startupState "BASH_FUNC_git" = false := by decide +kernel
theorem state_envx : Pure.startupState "BASH_ENVX" = false := by decide +kernel
theorem state_home : Pure.startupState "HOME" = false := by decide +kernel
theorem state_ls : Pure.startupState "BASH_FUNC_ls%%" = true := by decide +kernel

prove_correct spotShellStateFunction by
  velvet_vcgen [spotShellStateFunction] with (expose_names; try finish)
  all_goals simp_all [state_git]

prove_correct spotShellStateOlderFunction by
  velvet_vcgen [spotShellStateOlderFunction] with (expose_names; try finish)
  all_goals simp_all [state_git_older]

prove_correct spotShellStateNames by
  velvet_vcgen [spotShellStateNames] with (expose_names; try finish)
  all_goals simp_all [state_env, state_shellopts, state_bashopts]

prove_correct spotShellStateNoName by
  velvet_vcgen [spotShellStateNoName] with (expose_names; try finish)
  all_goals simp_all [state_no_name, state_line_feed, state_return]

prove_correct spotShellStateOthers by
  velvet_vcgen [spotShellStateOthers] with (expose_names; try finish)
  all_goals simp_all [state_no_ending, state_envx, state_home]

prove_correct spotProgramKeepsHome by
  velvet_vcgen [spotProgramKeepsHome] with (expose_names; try finish)
  all_goals simp_all [state_home]

prove_correct spotProgramDropsPathAndFunction by
  velvet_vcgen [spotProgramDropsPathAndFunction] with (expose_names; try finish)
  all_goals simp_all [state_ls]
