Status: draft

Both reviewers approved this plan in round 5, the last allowed review round, so the plan is reviewed. It waits for your intent review.

# Intent review: the question for you

**Does this plan match what you meant?** Not answered yet.

It covers the keys `watch` reads, proven with LemmaScript for every key:

- **Behavior:** g alone switches view, Tab alone moves to the next plan, and every key that meant an action before means the same after; watch opens only with two terminals; its window keeps the pointer in view; `open` opens a row only while it still holds its target.
- **Scope:** watch-rules.ts. Atomic and Pi decode their own keys outside this proof, and tests check them.
- **Trust limits:** splitting the input into whole keys is tested, not proven.

Answer with one of:

- **Matches my intent**
- **Change the intent**: name the promise to change.
- **Explain or simplify**: another example or a diagram, with the same promises.
- **Review the formal spec**

You chose to give one intent review, on these restructured plans. Start with the `pdd-graph` plan: it lists the seven entrypoints, says for each what is proven, modelled, tested only and trusted, and names the unit plans below it. Your answer goes in this file; the plan stays a draft until then.

# Assumed decisions

These calls were made while nobody could answer. Each one is an assumption you can override.

- **Two new keys, and nothing else changes:** g means switch view, Tab means the next plan, and every other key keeps the action it had before. Both reviewers confirmed that the contract fixes the action of every key.
- **Only the lower-case g and the Tab character:** a capital G, Alt-g, Shift-Tab and Alt-q are other keys, which the panel reads as text.
- **The plan shows every rule of watch-rules.ts:** `missingTerminal`, `screenWindow` and `currentSelection` came with their proofs in #662, and /pdd-graph leaves them unchanged. The plan shows them because `pdd-kit tool plan check` needs every test in watch-rules.test.ts to be a scenario, and their tests share that file with the key tests.
- **Code and contract together:** the two new clauses were written with the code, before anyone approved a plan, because the run had to go on unattended. Two independent reviewers then read the contract and tried to break it.
- **The per-unit gate proves the unit:** `pdd-kit tool lemmascript ready` fails in this repository, because `scripts/tools/lean/smoke` has a lakefile and no `lean-toolchain`. The trust gate for watch-rules.ts with its test file proves the unit.

# Review findings and fixes

Two independent reviewers read the contract and tried to break it, in five rounds. Each finding below is followed by its fix.

## First review

- **The contract was exact, but its tests didn't test it.** The key tests sat in watch-rules.ts and ran `watchAction`'s body. Removing the two new clauses, or every clause, still passed. Fix: at first the gap was recorded as a known limit, for the reason in the next finding. The second review's fix closed it.
- **The contract named the file's `esc` and `interruptKey` constants,** so a test in another file couldn't use it. LemmaScript 0.6.19 refuses `\x` and `\u` escapes in a contract, and its Lean library has no `String.fromCharCode`.
- **The rule names an action but doesn't make the panel act.** A panel with two plans received switch-view and next-plan and handled neither. Fix: the panel now switches view on g and moves to the next plan on Tab. The panel's own plan, status-panel, checks that switching view keeps the selection.

## Second review

- **One reviewer approved, and its attack held.** All seven clauses from before were unchanged, the two new clauses fixed every other key as other, and 0 of the keys it compared with main changed.
- **The other reviewer's attack broke the tests, not the code.** Of 273 keys compared with main, only g and Tab changed. Deleting the g clause still passed every proof and all 16 Node tests.
- **Fix:** the contract now writes Esc and Ctrl-C as the characters themselves, so it names only its key. The key tests moved to watch-rules.test.ts and hold through the imported contract. Deleting the g clause now fails three of their proofs. That check was run by hand and isn't a committed test.

## Third review

- **One reviewer approved, and its attack held.** It compared 65,802 inputs with the code before this feature, and only g and Tab changed. Deleting the g clause failed five proofs of the key tests.
- **The other reviewer found that lone Esc could be dropped from the close clause.** The key tests' proofs and the Node tests still passed. Down, Enter, Page Up, Page Down, and `missingTerminal` with the input not a terminal, had no test either.
- **Fix:** new tests `spotEsc`, with its refuted twin `refuteEsc`, `spotDown`, `spotEnter`, `spotPageUp`, `spotPageDown`, `spotPipedInput` and `spotNoTerminals`. Dropping lone Esc from the close clause now fails the proof of `spotEsc`. That check was run by hand and isn't a committed test.

## Fourth review

- **Both reviewers found that the newline and keypad Enter weren't pinned.** Dropping the newline and keypad Enter from the open clause, or making keypad Enter other in the body and the contract, still passed every proof and Node test. The application-mode arrows, Esc O A and Esc O B, had no proof test either.
- **The code itself held.** One reviewer compared 65,803 inputs with the code before this feature, and only g and Tab changed.
- **Fix:** new tests `spotUpApplication`, `spotDownApplication`, `spotNewline`, `spotKeypadEnter` and the refuted `refuteKeypadEnter`.
- **Round 5 checked this fix.** The trust gate passed on watch-rules.ts with its test file.

## Fifth review

- **One reviewer approved, and its attack held.** It compared 65,829 complete keys with the code before this feature, and only g and Tab changed. It also checked the application-mode arrows, the newline and keypad Enter through their proof tests.
- **The other reviewer approved, and its attack held.** The trust gate passed with the test file. It confirmed that the round-4 tests hold through `watchAction`'s imported contract. It checked 17,025 key strings in Node against the contract and watch.ts's `splitKeys` and `panelKeyOf`, and found no difference.
- **One small fix:** the plan's link to the panel's switch-view and next-plan handling in view.ts named lines that had moved. It now names their lines at the current commit.

## After round 5

`watchAction` and its tests are unchanged since round 5. These changes are in the code that reads keys for the panel. The panel's sixth and seventh review rounds checked them as fixes, where those rounds came after them.

- **Atomic and Pi read the panel's letter keys through `matchesKey`.** At first only g and Tab went through it. A seventh-round reviewer found that q, j, k and p still compared the raw character, so the Kitty keyboard protocol's forms of those keys did nothing. Fix: j, k, p and q go through `matchesKey` too, and p is the PanelKey paste. Tests in apps/atomic-extension/test and apps/pi-extension/test cover the Kitty forms. No reviewer has checked this last fix.
- **Each Tab moves one plan on.** The sixth-round reviewer found that two Tabs before a load finished moved only one plan. Fix: Tab moves on from the last plan it chose. A seventh-round reviewer then found that Tab stayed put when that plan had left the record. Fix: Tab moves on from the plan shown in that case. No reviewer has checked this last fix.

# In the restructure

- watch-keys is one of the unit plans under the `pdd-graph` plan's entrypoint 6, `watch`. Its contracts didn't change.
