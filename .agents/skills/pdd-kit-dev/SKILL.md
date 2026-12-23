---
name: pdd-kit-dev
description: >
  Develop PDD Kit itself, using PDD Kit to plan, prove and check the change. Use for any work in the
  githubnext/pdd-kit repository: a bug fix, a feature, a proof backend, an agent integration, a skill, a tool pin,
  the installer, CI, docs, a changelog entry, a release, or opening or reviewing a pull request. Use it also for
  questions about how this repository works or which checks to run, even when the request doesn't name PDD Kit.
  To verify code in another project, use pdd-kit-manual instead.
license: MIT
---

# Develop PDD Kit with PDD Kit

PDD Kit tells people that passing tests aren't a proof, so its own code meets that bar. The code that makes its
decisions is proven where it lives, and CI checks those proofs again. Keep it that way: when you change a decision,
change its contract, proof and tests with it.

This skill gives the order of work. The guides it links hold the detail, so open the one you need instead of
working from memory.

## Use this checkout, not the installed PDD Kit

The `pdd-kit` command on `PATH` and the skills your agent has installed usually come from a release. They don't have
your change, so they can pass code that this checkout refuses.

- **Command:** where a skill or guide says `pdd-kit`, run `node bin/pdd-kit.mjs` from the repository root.
- **Skills:** read `apps/skills/core/NAME/SKILL.md`, not the installed copy of the same name. Start with
  [pdd-kit-manual](../../../apps/skills/core/pdd-kit-manual/SKILL.md), which picks the path for a request.

You are also the product's user here. When a skill misleads you, a command's message doesn't say what to do next, or
a check passes something it shouldn't, that's a defect in PDD Kit. Fix it if it's part of your task. Otherwise tell
the person, and offer to open an issue.

## 1. Before you edit

1. Read the [hard rules](../../../CONTRIBUTING.md#hard-rules) and [Before you start](../../../CONTRIBUTING.md#before-you-start).
   A feature, or a change in how a skill or backend behaves, needs an agreed issue first.
2. Look for earlier work in the commits, issues and pull requests. The reason for odd-looking code is often there.
3. For a bug, write the test that fails on `main` first. It shows that you found the cause, and the pull request
   needs it.
4. Open the guide for what you're changing:

| You're changing | Read |
| --- | --- |
| A proof backend, its routing or its trust gate | [Backend internals](../../../docs/agent-guides/backends.md) |
| The `pdd-kit` command, or a tool pin | [The core package](../../../docs/agent-guides/core.md) |
| A skill | [Skills](../../../docs/agent-guides/skills.md) |
| An agent integration | [Agent integrations](../../../docs/agent-guides/agent-integrations.md) |
| The installer, setup or uninstall | [Installing and removing](../../../docs/agent-guides/installing.md) |
| `ast_grep` or `pdd-kit mcp` | [`ast_grep` and `pdd-kit mcp`](../../../docs/agent-guides/ast-grep.md) |
| A release | [Release PDD Kit](../../../docs/agent-guides/releasing.md) |
| Something you can't place yet | [Architecture](../../../docs/agent-guides/architecture.md), then the [repository map](../../../docs/agent-guides/project-and-development.md#repository-map) |

## 2. Find out what is proven

Look beside the file before you edit it:

| You find | The code is | Its checker |
| --- | --- | --- |
| `NAME.proof.lean` beside `NAME.ts` | Proven in place | LemmaScript |
| A `NAME.model/` folder | Modeled: the order of events between processes, sessions or screens | TLA+ |
| A file in `packages/natives/kernel/` | Proven in place | Verus |
| None of these | Covered by tests only | None |

The page at the same path under `plans/` says what the code guarantees, and the one under `research/` says why.
`node bin/pdd-kit.mjs tool backend FILE` names the checker for a file.

## 3. Pick the path

- **No decision changes** (docs, wording, moving code, wiring): edit and test. Don't add a proof for show.
- **Proven code changes, and its contract still says the right thing:** edit the code, then
  [prove it again](#prove-a-changed-unit-again). Never weaken the contract to get a proof through.
- **The contract has to change, or there's a new decision to get right:** follow
  [pdd-plan](../../../apps/skills/core/pdd-plan/SKILL.md). Once the person asks for the proof, follow
  [pdd-prove](../../../apps/skills/core/pdd-prove/SKILL.md). New decisions here usually go in a `NAME-rules.ts` file
  beside their caller, with no I/O, so all of it can be proven. The caller's reads and writes stay outside the
  proof. Test them, and say so in the pull request.
- **The bug depends on timing or order** (two processes, a retry, a cancelled run): model it with
  [tla](../../../apps/skills/core/tla/SKILL.md) in a `.model/` folder beside the source, and replay real traces
  against it.

If the person asks for tests only or a quick fix, do that, and say which guarantees weren't checked again.

### Prove a changed unit again

For a LemmaScript unit in `packages/core`, regenerate its Lean files, then run the trust check:

```bash
eval "$(node bin/pdd-kit.mjs tool env)"
(cd packages/core && lsc gen --backend=lean src/NAME.ts && lsc gen --backend=lean src/NAME.test.ts)
node bin/pdd-kit.mjs tool lemmascript trust packages/core/src/NAME.ts packages/core/src/NAME.test.ts
```

Replace `NAME` with the unit's path under `src/`. The check passes when it ends with `trust account: justified` and
exits 0. Never skip `lsc gen`: `trust` proves the Lean files on disk, so with old ones it can pass code that breaks its
contract. If `node bin/pdd-kit.mjs tool lemmascript report FILE` prints `DIFFERS`, they are old.

The check takes minutes, and an edit while it runs can spoil the result, so finish editing first. Commit the regenerated
`.types.lean` and `.def.lean` files. A new unit also needs its entries in the package's `lakefile.lean`.

For another checker, `node bin/pdd-kit.mjs tool BACKEND knowledge FILE` prints the commands. The `knowledge` list in
[`.atomic/blueprint.yaml`](../../../.atomic/blueprint.yaml) has tested commands and known problems for each area,
such as proving in a new worktree. Add to it when you learn something the hard way.

## 4. Regenerate what your change feeds

CI fails when one of these committed files is stale:

| After you change | Run, then commit the result |
| --- | --- |
| A skill in `apps/skills/core/`, or a plugin script | `npm run sync:skill-copies` |
| `trust-kit/`, a Verus account file, or a module either imports | The commands in [Trust gates](../../../docs/agent-guides/backends.md#trust-gates) |
| A backend's CI steps | The matching `run` steps in `.github/workflows/test.yml` |
| A tool pin | The steps in [Change a pinned tool](../../../docs/agent-guides/core.md#change-a-pinned-tool) |

## 5. Check the change

Run the narrowest check that can fail first, then the wider ones:

```bash
node --import ./packages/core/test/support/hermetic.ts --test --test-force-exit PATH/TO/FILE.test.ts
npm run typecheck
npm run changelog:check
npm test
```

- When you add a check that refuses something, also test a case that it must accept. A check that refuses
  everything passes every test of its refusals.
- To find out what an agent or a proof tool supports, run it or read its source at the pinned version. Its docs and
  your memory don't count as evidence.
- Go through [Lessons from code review](../../../docs/agent-guides/review-lessons.md) against your diff. When a
  review finds a new kind of mistake, add it there in the same change.

## 6. Open the pull request

1. If someone who uses PDD Kit can notice the change,
   [add a changelog entry](../../../CONTRIBUTING.md#add-a-changelog-entry). It ends with a link to the issue or the pull
   request. If there's no issue, add the link as soon as the pull request has a number.
2. Follow [Open a pull request](../../../CONTRIBUTING.md#open-a-pull-request), and write it as
   [pdd-voice](../../../apps/skills/core/pdd-voice/SKILL.md) says.
3. Under "How you tested it", give each command and its result. Keep three things apart: what a checker proved, what
   tests cover, and what nobody checked. Say "proven" only for what a checker passed on this version of the code. If
   no independent reviewer tried to break the proof, say that too.

When you review someone else's pull request, run the checks yourself on their latest commit. Their description is a
claim, not evidence.

Merge, push a tag or publish only when the person asks for it. A tag starts a public release.
