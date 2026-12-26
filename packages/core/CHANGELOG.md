# Changelog

## [Unreleased]

## [0.0.20] - 2026-12-26

### Fixed

- `pdd-kit tool tla tlc` and the TLA+ prove and CI commands report `UNCHECKED` when TLC warns that it checked liveness under a `CONSTRAINT` or `ACTION_CONSTRAINT`. They could pass a false liveness property before. To check liveness, bound the model in an action's guard instead. A safety property under a constraint still passes. With TLC's `-nowarning`, `tlc` also reports `UNCHECKED` for any configuration with both a constraint and a property, so run it without that option.
  ([#809](https://github.com/githubnext/pdd-kit/issues/809))
- `pdd-kit tool tla tlc` and the TLA+ prove and CI commands report `UNCHECKED` when TLC finds no state, as with an initial predicate that contradicts itself. They passed such a model before, though TLC explored nothing. A module that checks only its `ASSUME`s still passes, and its `PASS` line now says so.
  ([#807](https://github.com/githubnext/pdd-kit/pull/807) by [@kanaiyathacker1980](https://github.com/kanaiyathacker1980))
- `pdd-kit tool verus trust` tells apart two impls that a macro puts in one place in your source, such as `Tag<u8>` and a second impl of `Tag<u16>` that an attribute macro adds. Before, an impl that Verus doesn't verify could pass as verified, and the one that Verus verifies was reported instead. Such a crate can now fail: add the `// TRUSTED:` comment that a `MISSING` line asks for, or the name that a `NOT LISTED` line prints. Then run `pdd-kit tool verus trust-gate` to update the gate your CI runs.
  ([#814](https://github.com/githubnext/pdd-kit/issues/814))
- `pdd-kit tool verus trust` counts a binary's verified impls as verified when its library has the same name and both have trait impls. Before, it reported them as impls that Verus doesn't verify. If you gave one a `// TRUSTED:` comment or a line in `trusted.txt` for that, remove it.
  ([#814](https://github.com/githubnext/pdd-kit/issues/814))
- The committed Verus trust gate ends every program that a command started when the command runs out of time. Before, it ended the command alone, and `cargo`'s own `rustc` could keep running. Run `pdd-kit tool verus trust-gate` to update a committed trust gate.
  ([#812](https://github.com/githubnext/pdd-kit/issues/812))

## [0.0.19] - 2026-12-26

### Fixed

- `pdd-kit tool lemmascript trust` accepts a `declare function` that carries the `//@ extern` contract of a function the file imports by name, such as `//@ extern roundUp` above `declare function roundUpContract(x: number): number;`. Since 0.0.18, it refused that contract as `UNFAITHFUL`.
  ([#804](https://github.com/githubnext/pdd-kit/pull/804) by [@kanaiyathacker1980](https://github.com/kanaiyathacker1980))
- `pdd-kit tool lemmascript trust` refuses an `//@ extern` contract that names something undefined, such as a misspelled constant, a `const` of the same file, or a function that your code never calls. Lean takes such a name as any value, or as one of its own, so the contract could prove anything. Write what the name stands for.
  ([#805](https://github.com/githubnext/pdd-kit/issues/805) by [@kanaiyathacker1980](https://github.com/kanaiyathacker1980))
- `pdd-kit tool lemmascript trust` checks the clauses of the `//@ extern` contracts that you write, as it checks those of your functions. It refuses an array read with nothing showing that the index is in range, a subtraction that stops at 0 in Lean, and a contract that promises that two arrays or records differ, because Lean compares their contents. Run `pdd-kit tool lemmascript trust-gate` to update the gate your CI runs.
  ([#806](https://github.com/githubnext/pdd-kit/pull/806))
- `pdd-kit tool lemmascript trust` refuses a contract that types an imported function's result as a natural number with `//@ type nat`. Your code reads the import's own type, which doesn't say so, and a proof could rest on a subtraction that stops at 0 in Lean. Leave the type a number, and promise the bound, such as `//@ ensures \result >= 0`.
  ([#806](https://github.com/githubnext/pdd-kit/pull/806))
- `proved` no longer rests on a file outside the unit's own folder that can change unseen. A passing trust check now records the files that it and its tools read, such as a `#[path]` module, a path dependency, an imported TypeScript or Lean file, a C header, an MSBuild import or a module a TLA+ spec extends. If git ignores one, or it is outside the project, PDD Kit names it and doesn't count the run. An ignored `Cargo.lock`, `lake-manifest.json` or `package-lock.json` that the check read counts too, and so does a file such as `.cargo/config.toml` or `tsconfig.json` that git ignores, once one appears where the check looked and found none. Let git track the file, then run the check again. The check's own result and exit code don't change. A plan you haven't recorded as `proved` yet needs its trust check run once more after you update, since earlier receipts don't list the files.
  ([#800](https://github.com/githubnext/pdd-kit/issues/800))
- An edit to a file marked with `git update-index --assume-unchanged` or `--skip-worktree` now makes an earlier passing check out of date, as an edit to any other file does.
  ([#801](https://github.com/githubnext/pdd-kit/pull/801) by [@jay23606](https://github.com/jay23606))
- A Verus crate that links to a package outside the project no longer has its passing check left out of the progress record. When an unrelated crate's check can't be counted, `proved` no longer blames that crate's file.
  ([#800](https://github.com/githubnext/pdd-kit/issues/800))
- When a passing check can't be recorded because TLC's `--config` is outside the project, or because `--crate` is a link or outside the project, PDD Kit says so and names the fix. Before, it printed nothing.
  ([#800](https://github.com/githubnext/pdd-kit/issues/800))
- `pdd-kit tool tla tlc --config` works with a configuration outside the spec's folder. Before, TLC said `File not found`.
  ([#800](https://github.com/githubnext/pdd-kit/issues/800))
- `pdd-kit tool verus trust` reports an impl that Verus doesn't verify when a macro in its body writes another impl that Verus does verify. Before, it took the inner impl's verified method for the outer impl's. Such a crate can now fail: add the `// TRUSTED:` comment that a `MISSING` line asks for, or the name that a `NOT LISTED` line prints. The inner impl needs one too, because nothing places an impl that a macro writes this way.
  ([#812](https://github.com/githubnext/pdd-kit/issues/812))
- `pdd-kit tool verus trust` asks for a `// TRUSTED:` comment on an attribute such as `#[no_mangle]` in the matcher of a `macro_rules!` definition that a `macro` item writes.
  ([#812](https://github.com/githubnext/pdd-kit/issues/812))
- The committed Verus trust gate ends the `cargo` and `rustc` it started when only its own process is stopped, as when a CI job is cancelled. Run `pdd-kit tool verus trust-gate` to update a committed trust gate.
  ([#812](https://github.com/githubnext/pdd-kit/issues/812))
- `pdd-kit tool verus trust --expect trusted.txt` no longer passes over trust that only your sources show: an attribute that links an item, such as `#[no_mangle]`, a build script, an `external_trait_specification`, and an attribute or module that only the build compiles. Review each `NOT LISTED` line, and add its name to the list, such as `linking_attribute no_mangle on malloc in src/lib.rs`. Where it says that no line can approve an item, change the code as it says. A line names an item, not its content. To keep each reason on the code it is about, move the project in place, with no `trusted.txt`. It refuses a hand-written `#[automatically_derived]` whatever the list says.
  ([#799](https://github.com/githubnext/pdd-kit/issues/799))
- `pdd-kit tool verus trust` recognizes a trait that a dependency re-exports under another name, such as `pub use core::cmp::Eq as Same;`, with a trust list or without one. A crate that passed before can now need a `// TRUSTED:` comment on `impl dep::Same for T {}`.
  ([#799](https://github.com/githubnext/pdd-kit/issues/799))
- `pdd-kit tool verus trust` counts a `Drop` impl that Verus verifies, one with `opens_invariants none no_unwind` inside `verus!`, as verified. If you gave one a `// TRUSTED:` comment, the check now reports the comment as `STRAY`. Remove it, or remove the type's `drop` line from `trusted.txt`.
  ([#799](https://github.com/githubnext/pdd-kit/issues/799))
- `pdd-kit tool verus trust` no longer asks for a `// TRUSTED:` comment on an attribute in a `macro_rules!` matcher, such as `$(#[$m:meta])*`. If you added one there, remove it. An attribute that the macro writes, such as `#[$m]`, still needs one, and so does a matcher's when another macro could rewrite the definition.
  ([#799](https://github.com/githubnext/pdd-kit/issues/799))
- `pdd-kit tool verus trust` no longer reports a library's `Drop` impl when it checks a binary with the same name as the library, whether Verus verifies the impl or its `// TRUSTED:` comment is in place.
  ([#799](https://github.com/githubnext/pdd-kit/issues/799))
- `ast_grep` refuses PDD Kit's `.pdd-kit` state folder when a path reaches it through a link, from a linked working folder, or in another case on a file system that ignores case. Before, it searched the files there.
  ([#775](https://github.com/githubnext/pdd-kit/pull/775) by [@brixtonpham](https://github.com/brixtonpham))
- The `pulse-csharp` CI step checks C# files whose path has a space or a character outside ASCII. Before, it could pass without checking an annotated file that no project compiles. To update the step in your CI, run `pdd-ship` again.
  ([#776](https://github.com/githubnext/pdd-kit/pull/776) by [@kanaiyathacker1980](https://github.com/kanaiyathacker1980))
- Installing elan, Lean, Verus or rustup, and checking out LemmaScript, tries again after a short network failure. Before, one refused or stalled connection stopped the install, and a stalled one took five minutes to fail. To update these steps in your CI, run `pdd-ship` again.
  ([#790](https://github.com/githubnext/pdd-kit/pull/790))
- `pdd-kit tool lemmascript ready` and `pdd-kit tool verus ready` find a package whose path has a space or a character outside ASCII. Before, LemmaScript's check could pass without building such a package.
  ([#784](https://github.com/githubnext/pdd-kit/pull/784) by [@kanaiyathacker1980](https://github.com/kanaiyathacker1980))
- `proved` no longer rests on a file that can change unseen. When a trust check passes but git ignores a file of the unit, such as a `.proof.lean` or a generated `.rs` file, PDD Kit no longer counts the run, and names the file. Let git track the file, or take it out of the unit, then run the check again. The check's own result and exit code don't change.
  ([#769](https://github.com/githubnext/pdd-kit/issues/769))
- `pdd-kit tool tla cfg` comments out every line of a `fairness` that spans several. Before, TLC read the lines after the first as configuration and refused the file.
  ([#789](https://github.com/githubnext/pdd-kit/pull/789) by [@kanaiyathacker1980](https://github.com/kanaiyathacker1980))
- `pdd-kit tool tla tlc` reports a property that the initial state violates, such as the `Init` of a specification it should refine, as a `COUNTEREXAMPLE` with that state. Before, it said that TLC couldn't check the spec.
  ([#787](https://github.com/githubnext/pdd-kit/pull/787) by [@kanaiyathacker1980](https://github.com/kanaiyathacker1980))
- `pdd-kit tool verus trust --expect trusted.txt` no longer passes when a `pdd_spot` test isn't verified, such as one that no test target compiles. It also fails on each trait impl that it would ask for a `// TRUSTED:` comment on without a list, when the list doesn't name that impl itself, such as `unsafe impl Send for Handle`. Copy the name from each `NOT LISTED` line into the list, for example `unsafe_impl core::marker::Send for app::Handle`. Then run `pdd-kit tool verus trust-gate` to update the gate your CI runs.
  ([#785](https://github.com/githubnext/pdd-kit/issues/785), [#799](https://github.com/githubnext/pdd-kit/issues/799))
- `pdd-kit tool verus trust` no longer passes over an impl whose header holds a const argument in braces, such as `unsafe impl Fits<{ N }> for Buf<N>`, or whose trait is renamed to a raw or non-ASCII name. It asks for a `// TRUSTED:` comment on each, so a crate that passed before can now fail.
  ([#797](https://github.com/githubnext/pdd-kit/pull/797))
- Under WSL, when your project is on a Windows drive that can't keep PDD Kit's receipts, `proved` and `pdd-kit tool progress open` now name that as the cause and tell you how to move the project. Before, they said that your files had changed or that no run was recorded, even right after a passing check.
  ([#760](https://github.com/githubnext/pdd-kit/issues/760))

## [0.0.18] - 2026-12-22

### Added

- `pdd-kit tool lemmascript trust --report <files>` runs the trust gate, then prints what `pdd-kit tool lemmascript report --axioms` prints of the same files, reading Lean's audits from the gate's own run instead of running them again. The gate's account, exit code and receipt are the same as without `--report`. A file whose audit the gate didn't credit, such as one whose build failed, is audited again, as the standalone report does. When a project file changes or a file of the unit is written while the command runs, or git can't fingerprint the unit's files, it prints a `No report:` line instead. On the trial project, the gate and the report take 40 s together instead of 48 s, and on `graph-rules.ts` with `marks.ts`, 745 s instead of 811 s.
  ([#745](https://github.com/githubnext/pdd-kit/issues/745))

### Changed

- LemmaScript's proof check and `report --axioms` audit the files of one Lake package in one run of Lean's audit. That run imports the files' common imports and Lean's own modules once, instead of once per file, and still checks each file in an environment of its own, through Lean's kernel. On the trial project, `pdd-kit tool lemmascript trust` takes about 29 s instead of 35 s, with the same peak memory, and prints the same account. When the run fails or prints anything unexpected, each file is audited alone, as before, so refusals and errors read the same.
  ([#744](https://github.com/githubnext/pdd-kit/issues/744))

### Fixed

- The LemmaScript and Pulse for C# checks no longer garble a character that reaches them split between two chunks of a program's output, such as a `«` in a module's name in a large Lean audit. A garbled character could make the gate refuse a proof it should accept. Run `pdd-kit tool BACKEND trust-gate` to update a committed trust gate.
  ([#746](https://github.com/githubnext/pdd-kit/issues/746), by [@kanaiyathacker1980](https://github.com/kanaiyathacker1980))
- The LemmaScript trust gate now needs a `// TRUSTED:` comment at the import of a function with a `//@ requires`, even when a file the gate checks proves it. lsc writes each call to an imported function as a plain Lean term, so nothing makes a proof show the call meets the `requires`. The comment says why each call does. Run `pdd-kit tool lemmascript trust-gate` to update a committed trust gate.
  ([#746](https://github.com/githubnext/pdd-kit/issues/746))
- `pdd-kit tool lemmascript trust` and the committed trust gate now refuse every node and `//@` clause read that `report` marks `UNFAITHFUL`, the same faithful-subset check CI's clause check runs. Before, the gate could say `justified` for a proof that holds of code lsc's Lean computes otherwise than Node. Run `pdd-kit tool lemmascript trust-gate` to update a committed trust gate.
  ([#746](https://github.com/githubnext/pdd-kit/issues/746))
- The `pulse-c` tools that run PAL find a header in a folder whose name has a character outside ASCII, such as `inclúde/`.
  ([#771](https://github.com/githubnext/pdd-kit/pull/771), by [@kanaiyathacker1980](https://github.com/kanaiyathacker1980))

## [0.0.17] - 2026-12-22

### Added

- Under WSL, `pdd-kit tool <backend> ready` warns once when the project, a Lake package's `.lake`, pdd-kit's tools folder or `TMPDIR` is on a Windows drive (drvfs, or 9P serving drvfs), and `mutate` warns about a `--work` there when it starts. Proof checks there run about five times slower. The warning names each folder and the fix: clone the project into the Linux filesystem, such as `~/project`, and open it from Windows as `\\wsl$\<distribution>\home\<you>\project`. ([#740](https://github.com/githubnext/pdd-kit/issues/740))

### Changed

- `pdd-kit tool <backend> mutate` prints what it spent before its first mutant, the unmutated check's share of it and how many outcomes its cache holds, before any mutant runs, and again on the summary's `Fixed costs:` line. `--budget` now counts from the first mutant, so a budget shorter than the unmutated check still runs mutants. Each mutant's outcome is the same as before. `--help` explains what more `--jobs` cost and when they help, and the spec-quality guide records one measurement of it. ([#742](https://github.com/githubnext/pdd-kit/issues/742))
- On Linux x64, LemmaScript's proof check, mutation's refuted-SPOT step and `report --axioms` run Lean's audit and command reader as native programs. They are about twice as fast and print exactly what `lean --run` prints. `pdd-kit tool lemmascript install` builds them once per pinned Lean, in `<tools>/lean-helpers/`, which uses about 450 MB. pdd-kit runs a build only when its SHA-256 matches the one pdd-kit pins. Otherwise, as on other platforms, both programs run through Lean's interpreter. `pdd-kit tool lemmascript trust` and the committed trust gate say on stderr which way each program ran. Run `pdd-kit tool lemmascript install` once to build them.
  ([#743](https://github.com/githubnext/pdd-kit/issues/743))
- An agent's progress hook and status line, and the other `pdd-kit tool progress` commands, no longer load every proof backend: each starts in about a quarter of a second instead of nearly one, with the same output. ([#741](https://github.com/githubnext/pdd-kit/issues/741))
- When a gate's receipt can't be written, pdd-kit says that the run's output and exit code stand but the progress record can't count it toward `proved`. For a project on a Windows drive mounted without `metadata`, it names the drive as the cause: no folder there can be made private, which a receipt needs. ([#740](https://github.com/githubnext/pdd-kit/issues/740))

## [0.0.16] - 2026-12-21

### Fixed

- LemmaScript accepts numeric reads from arrays and readonly arrays when `@types/node` repeats the standard library's `at` method. If another declaration blocks a read, the diagnostic names its file and line.
  ([#735](https://github.com/githubnext/pdd-kit/issues/735))

## [0.0.15] - 2026-12-21

### Added

- Verify self-contained Go packages in place with Gobra. The trust gate checks the verified files against the Go build, accounts for assumptions and checks false claims separately.
  ([#730](https://github.com/githubnext/pdd-kit/pull/730))

## [0.0.14] - 2026-12-20

### Fixed

- First-time verifier installs download public archives without a GitHub sign-in. PDD Kit checks every part against its pinned SHA-256 before unpacking it.
  ([#726](https://github.com/githubnext/pdd-kit/pull/726))
- The CLI checks for built-in TypeScript support and module hooks instead of requiring Node.js 24.20. Node.js 24.14.1 works without an upgrade. Your coding agent may have its own minimum.
  ([#726](https://github.com/githubnext/pdd-kit/pull/726))

## [0.0.13] - 2026-12-19

### Added

- When the full drawing does not fit, the graph can show a compact line with a mark per step, return counts and stage names. Use `--drawing compact` with `progress show --format graph` or `progress watch` to request it directly.
  ([#684](https://github.com/githubnext/pdd-kit/pull/684))
- `pdd-kit tool progress show --format graph` draws a metro map. Add `--drawing flow` for a flow chart. Use `--format mermaid` for a diagram you can paste into a pull request. LemmaScript checks the flow chart’s layout rules. Tests cover the drawing itself.
  ([#684](https://github.com/githubnext/pdd-kit/pull/684))
- `pdd-kit tool progress watch --view graph` opens the graph. Press `g` to switch views without losing your selection or Tab to show the next plan.
  ([#684](https://github.com/githubnext/pdd-kit/pull/684))
- Default file links exclude scripts such as `.js`, `.sh` and `.py`. Set `PDD_KIT_FILE_LINKS=off` to disable file links. Windows Terminal uses `wsl.localhost` for WSL files. Links stay off over SSH, in Codespaces and in dev containers.
  ([#720](https://github.com/githubnext/pdd-kit/pull/720), [#723](https://github.com/githubnext/pdd-kit/pull/723))

### Changed

- The checklist shows when the run moved back, how often it repeated a step and how many attempts and repairs a loop took since the last return to planning.
  ([#684](https://github.com/githubnext/pdd-kit/pull/684))
- The current step appears in orange on 256-colour terminals and yellow otherwise.
  ([#684](https://github.com/githubnext/pdd-kit/pull/684))
- `pdd-kit tool lemmascript report` reuses a TypeScript program for compatible compiler options and asks `lsc` for each file’s typed representation once. Changing `strict` preserves explicit settings such as `strictNullChecks`.
  ([#722](https://github.com/githubnext/pdd-kit/pull/722))

### Fixed

- A narrow panel keeps the plan's percentage in the title and the `g` shortcut in the footer.
  ([#684](https://github.com/githubnext/pdd-kit/pull/684))
- Long step names wrap instead of getting cut off. The Now line keeps retry counts such as “try 2 of 5” together.
  ([#684](https://github.com/githubnext/pdd-kit/pull/684))
- ASCII terminals use the compact line when a full drawing would cut a word. The panel shows selected answers, setup rows and chat links in full.
  ([#684](https://github.com/githubnext/pdd-kit/pull/684))
- Counts above 99 appear in the checklist. The compact line highlights Ship when the run finishes.
  ([#684](https://github.com/githubnext/pdd-kit/pull/684))
- The graph wraps words wider than the panel and rounds fractional widths down.
  ([#684](https://github.com/githubnext/pdd-kit/pull/684))
- A step's file list keeps the selected file visible when the panel resizes. Pressing a number moves the pointer even if the file has disappeared.
  ([#684](https://github.com/githubnext/pdd-kit/pull/684))
- When you press Tab quickly, the panel shows the last plan you chose, even if an earlier load finishes later.
  ([#684](https://github.com/githubnext/pdd-kit/pull/684))
- If a record contains duplicate setup entries for a checker, the panel selects the last entry and opens its chat.
  ([#684](https://github.com/githubnext/pdd-kit/pull/684))
- If a record repeats a plan name, Tab visits each plan once using the last entry for that name.
  ([#684](https://github.com/githubnext/pdd-kit/pull/684))

## [0.0.12] - 2026-12-19

### Added

- `/pdd-status` and `pdd-kit tool progress open` list the files behind each step and show whether its evidence is current. You can inspect contracts, proof tests and proofs before the plan quotes them.
- Use the arrow keys and Enter to open a file at the relevant section, or press `1`–`9` to open it directly. Press `o` to open the same line in VS Code when `code` is on your `PATH`.

### Changed

- Opening a step's chat uses less memory when a tool printed a large result.
  ([#711](https://github.com/githubnext/pdd-kit/pull/711) by [@vincentkoc](https://github.com/vincentkoc))
- Failed `trust`, `tlc` and `ready` checks now record the failure without scanning the project again.
  ([#714](https://github.com/githubnext/pdd-kit/pull/714) by [@vincentkoc](https://github.com/vincentkoc))
- Reopening a step ignores late replies from its previous preview. A plan without an applicable trust gate lists its CI workflows without claiming a gate passed.
- Narrow file previews wrap status marks and paths to fit. The arrow keys keep the selected file visible even when only one content row fits.
- A step's chat excerpt now follows its files. When the chat can't be read, its note is shown in a muted colour instead of as a warning.

### Fixed

- `ast_grep` keeps matches in path order across pages, even when filenames mix uppercase and lowercase letters.
  ([#712](https://github.com/githubnext/pdd-kit/pull/712) by [@vincentkoc](https://github.com/vincentkoc))
- When two checks finish together, each result replaces the previous result for its own targets. One failure no longer restores another target’s earlier pass.
- Narrow checklists and chat previews count terminal columns and keep combining marks and emoji together.
- `pdd-kit tool progress show` keeps long labels from pushing status words off the edge of a narrow checklist.
  ([#709](https://github.com/githubnext/pdd-kit/pull/709) by [@vincentkoc](https://github.com/vincentkoc))
- During a quick check, `pdd-kit tool progress show` hides the previous plan’s percentage and decisions. They return when the check ends.
  ([#710](https://github.com/githubnext/pdd-kit/pull/710) by [@vincentkoc](https://github.com/vincentkoc))
- `pdd-kit tool progress open --width` and the status panel now wrap long titles, session IDs and message headings without cutting off the chat.
  ([#713](https://github.com/githubnext/pdd-kit/pull/713) by [@vincentkoc](https://github.com/vincentkoc))

## [0.0.11] - 2026-12-18

### Breaking Changes

- A passing `trust` or `tlc` check saves evidence but no longer marks a plan `proved`. If you script progress, record `prove.attack --try N` for each review round. Run `pdd-kit tool progress record <key> proved` only after both independent reviewers pass the same round. After repairs, start a new round. ([#706](https://github.com/githubnext/pdd-kit/issues/706))

### Fixed

- Plan diagnostics now allow contracts in both the entrypoint and invariant sections. C# setup instructions no longer hide all of `PalSpecs.cs` from Release builds. ([#706](https://github.com/githubnext/pdd-kit/issues/706))

## [0.0.10] - 2026-12-18

### Added

- `pdd-kit update` installs a newer stable release with the existing installer. It preserves your last agent selection and skips setup on a fresh minimal install. A source checkout gets `git pull` instructions instead.
  ([#699](https://github.com/githubnext/pdd-kit/issues/699))
- Agents share one background check per day. A notice never installs anything. Set `PDD_KIT_NO_UPDATE_CHECK=1` to turn off notices and checks. `PDD_KIT_OFFLINE=1` also blocks manual updates.
  ([#699](https://github.com/githubnext/pdd-kit/issues/699))

## [0.0.9] - 2026-12-17

### Fixed

- Integrations can now call `refresh(cwd)` to switch the live display to the current project without changing the saved progress record. ([#697](https://github.com/githubnext/pdd-kit/pull/697))

## [0.0.8] - 2026-12-17

### Added

- `pdd-kit tool lean install` installs Lean and Lake for new native Lean projects. It checks release archives against pinned checksums and leaves LemmaScript's Lean toolchain unchanged. ([#690](https://github.com/githubnext/pdd-kit/pull/690))

### Changed

- For native `.lean` files, `pdd-kit tool backend` now points you to Lean and Lake instead of suggesting tests alone. The command doesn't run a proof. ([#690](https://github.com/githubnext/pdd-kit/pull/690))
- TLA+ checks and trace replay now find models beside their source. Use `pdd-kit tool tla knowledge` with the model's `.tla` path to refresh your CI commands. Existing projects can keep their current paths. ([#690](https://github.com/githubnext/pdd-kit/pull/690))

## [0.0.7] - 2026-12-16

### Breaking Changes

- Use the operation path below `plans/` without `.md` for progress commands. For example, check `plans/billing/refund.md` and record steps for `billing/refund`. Move the status to the plan's first line and answers to `## Decisions` under `# Summary`. Plan checks can read linked glossaries and recognize scenarios split across operations. ([#685](https://github.com/githubnext/pdd-kit/pull/685))

## [0.0.5] - 2026-12-15

### Changed

- During plan questions, the status line and `/pdd-status` say “Clarifying your intent”. The separate approval prompt still names the plan.
  ([#672](https://github.com/githubnext/pdd-kit/issues/672))

### Fixed

- Status lines hide the 100% bar five seconds after verification finishes, or on the next refresh. `pdd-kit tool progress show` still shows the result and history.
  ([#678](https://github.com/githubnext/pdd-kit/issues/678))

## [0.0.4] - 2026-12-14

### Breaking Changes

- Fresh verifier installations require read access to `githubnext/pdd-kit`. Sign in with GitHub CLI before you run `pdd-kit tool BACKEND install`. Replace `BACKEND` with the backend name. In CI, put PDD Kit on `PATH` and supply `GITHUB_TOKEN` only to the install step. PDD Kit checks each archive and reuses valid installations offline. ([#658](https://github.com/githubnext/pdd-kit/issues/658))

### Added

- C# project discovery recognizes the `FStarLang.PalCSharp.Annotations` NuGet package.
  ([#658](https://github.com/githubnext/pdd-kit/issues/658))
- The progress record keeps up when your agent forgets a step. A passing `pdd-kit tool plan check`, `trust` (`tlc` for TLA+), `trust-gate --check` or `ready` records the step it proves, such as `proved`. Each step must still follow the one before it and have its evidence, and a project with no progress record sees no change. ([#535](https://github.com/githubnext/pdd-kit/issues/535))
- `pdd-kit tool progress watch` opens the `/pdd-status` panel full-screen in its own
  terminal, live, to keep beside any agent in a split pane or a second tab. Use the arrows,
  Enter and Page Up/Down to move and open a step's chat; press `q` or Esc to quit.
  ([#662](https://github.com/githubnext/pdd-kit/pull/662))
- `pdd-kit tool progress show --format json --links` lists each row that opens, with the
  number `pdd-kit tool progress open` takes for it.
  ([#662](https://github.com/githubnext/pdd-kit/pull/662))

### Changed

- The C# verifier uses the prebuilt F* nightly and the matching Pulse library. Run `pdd-kit tool pulse-csharp install` to refresh cached archives. Regenerate the CI gate with `pdd-kit tool pulse-csharp trust-gate`. ([#663](https://github.com/githubnext/pdd-kit/pull/663))

- While a plan's contracts are written, the status line reads "Writing and checking the contracts". Writing and checking share one milestone, so the line stays true when the agent checks them without recording `plan.check`. ([#535](https://github.com/githubnext/pdd-kit/issues/535))

### Fixed

- The C# trust gate now rejects proofs that rely on conditional calls or argument side effects that Release omits. It checks nested calls unless both `palcs` and Release omit runtime evaluation, and still checks bindings. Regenerate your CI gate with `pdd-kit tool pulse-csharp trust-gate`.
  ([#658](https://github.com/githubnext/pdd-kit/issues/658))
- Progress requires matching file fingerprints before and after a proof. Each backend must cover a file of the plan, and the checks together must cover all linked files. A failed check of multiple plans records no steps. Verus respects `--files` and crate boundaries. Every TLC configuration in a model folder must pass with its own module. Run the checks again to replace older proof receipts. ([#535](https://github.com/githubnext/pdd-kit/issues/535))
- `pdd-kit tool progress record SLUG ship.done` is recorded once each backend's trust gate is current. Before, it was always refused, saying the trust gate was missing. ([#535](https://github.com/githubnext/pdd-kit/issues/535))

## [0.0.4-rc.1] - 2026-12-14

### Breaking Changes

- Fresh verifier installations require read access to `githubnext/pdd-kit`. Sign in with GitHub CLI before you run `pdd-kit tool BACKEND install`. Replace `BACKEND` with the backend name. In CI, put PDD Kit on `PATH` and supply `GITHUB_TOKEN` only to the install step. PDD Kit checks each archive and reuses valid installations offline. ([#658](https://github.com/githubnext/pdd-kit/issues/658))

### Added

- C# project discovery recognizes the `FStarLang.PalCSharp.Annotations` NuGet package.
  ([#658](https://github.com/githubnext/pdd-kit/issues/658))
- The progress record keeps up when your agent forgets a step. A passing `pdd-kit tool plan check`, `trust` (`tlc` for TLA+), `trust-gate --check` or `ready` records the step it proves, such as `proved`. Each step must still follow the one before it and have its evidence, and a project with no progress record sees no change. ([#535](https://github.com/githubnext/pdd-kit/issues/535))
- `pdd-kit tool progress watch` opens the `/pdd-status` panel full-screen in its own
  terminal, live, to keep beside any agent in a split pane or a second tab. Use the arrows,
  Enter and Page Up/Down to move and open a step's chat; press `q` or Esc to quit.
  ([#662](https://github.com/githubnext/pdd-kit/pull/662))
- `pdd-kit tool progress show --format json --links` lists each row that opens, with the
  number `pdd-kit tool progress open` takes for it.
  ([#662](https://github.com/githubnext/pdd-kit/pull/662))

### Changed

- While a plan's contracts are written, the status line reads "Writing and checking the contracts". Writing and checking share one milestone, so the line stays true when the agent checks them without recording `plan.check`. ([#535](https://github.com/githubnext/pdd-kit/issues/535))

### Fixed

- The C# trust gate now rejects proofs that rely on conditional calls or argument side effects that Release omits. It checks nested calls unless both `palcs` and Release omit runtime evaluation, and still checks bindings. Regenerate your CI gate with `pdd-kit tool pulse-csharp trust-gate`.
  ([#658](https://github.com/githubnext/pdd-kit/issues/658))
- Progress requires matching file fingerprints before and after a proof. Each backend must cover a file of the plan, and the checks together must cover all linked files. A failed check of multiple plans records no steps. Verus respects `--files` and crate boundaries. Every TLC configuration in a model folder must pass with its own module. Run the checks again to replace older proof receipts. ([#535](https://github.com/githubnext/pdd-kit/issues/535))
- `pdd-kit tool progress record SLUG ship.done` is recorded once each backend's trust gate is current. Before, it was always refused, saying the trust gate was missing. ([#535](https://github.com/githubnext/pdd-kit/issues/535))

## [0.0.1] - 2026-12-13

### Added

- `pdd-kit tool progress show --format checklist` shows which steps are complete, which need your input, and what comes next. `pdd-kit tool progress record` refuses to mark a proof complete if the project's files have changed since the checks passed. ([#508](https://github.com/githubnext/pdd-kit/pull/508) by [@disamhembere](https://github.com/disamhembere))
- Add `--links` to the checklist command to number the steps and answered questions. For example, `pdd-kit tool progress open 1` shows the messages around the first entry without changing the chat. If the chat is unavailable, the command explains why. ([#652](https://github.com/githubnext/pdd-kit/pull/652) by [@disamhembere](https://github.com/disamhembere))

### Fixed

- LemmaScript checks `pdd_refute` examples in a neighboring `.test.ts` file even when it has no `pdd_spot` marker. If a proof succeeds for an example you marked as impossible, the check fails. ([#641](https://github.com/githubnext/pdd-kit/pull/641))
- A plan can record a successful check across several Rust crates or TLA+ models. Running the checker on a second set of files no longer replaces the first set's result. ([#597](https://github.com/githubnext/pdd-kit/pull/597))
- `pdd-kit tool tla tlc` returns a nonzero exit code when TLC finds a counterexample, so a script can distinguish it from a passing run. ([#597](https://github.com/githubnext/pdd-kit/pull/597))
