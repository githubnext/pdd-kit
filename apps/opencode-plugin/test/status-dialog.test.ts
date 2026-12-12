import assert from "node:assert/strict";
import { mkdirSync, rmSync, writeFileSync } from "node:fs";
import { join } from "node:path";
import { after, test } from "node:test";

import { eventually } from "../../../packages/core/test/support/eventually.ts";
import { temporary } from "../../../packages/core/test/support/hermetic.ts";
import { registerStatusDialog } from "../tui-plugin.ts";

const scratch = temporary("pdd-kit-opencode-status-");
after(() => rmSync(scratch, { recursive: true, force: true }));

/** A project with the plan `refunds` past its contracts, and one answered question in its decisions.md. */
function project(): string {
  const folder = join(scratch, "project");
  mkdirSync(join(folder, ".pdd-kit", "state"), { recursive: true });
  mkdirSync(join(folder, ".pdd-kit", "plans", "refunds"), { recursive: true });
  writeFileSync(join(folder, ".pdd-kit", "state", "progress.json"), JSON.stringify({
    version: 1, setup: [], active: { kind: "plan", slug: "refunds" },
    plans: [{ slug: "refunds", step: "plan.spec", tries: { review: 0, attack: 0 }, backends: [], history: [{ step: "plan.intent", at: "2026-12-11T10:00:00.000Z" }, { step: "plan.spec", at: "2026-12-11T10:05:00.000Z" }] }],
  }));
  writeFileSync(join(folder, ".pdd-kit", "plans", "refunds", "decisions.md"), "Status: draft\n\n- **Rounding.** **Answer:** half up.\n");
  return folder;
}

/** OpenCode 1's command layer and dialogs as fakes: what is registered, and what each dialog was given. */
function fakeApi(directory: string) {
  const commands: { name: string; slashName: string; run(): void }[] = [];
  const dialogs: { kind: "select" | "alert"; props: Record<string, any> }[] = [];
  const api = {
    state: { path: { directory } },
    keymap: { registerLayer(layer: { commands: typeof commands }) { commands.push(...layer.commands); return () => void commands.splice(0); } },
    ui: {
      dialog: { replace(render: () => unknown) { render(); }, clear() {} },
      DialogSelect(props: Record<string, any>) { dialogs.push({ kind: "select", props }); return null; },
      DialogAlert(props: Record<string, any>) { dialogs.push({ kind: "alert", props }); return null; },
    },
  };
  return { api: api as never, commands, dialogs };
}

test("OpenCode 1's /pdd-status lists each recorded step under its stage and each answered question, and opens one's card", async t => {
  const { api, commands, dialogs } = fakeApi(project());
  const unregister = registerStatusDialog(api);
  assert.deepEqual(commands.map(command => [command.name, command.slashName]), [["pdd-kit.status", "pdd-status"]]);
  commands[0]!.run();
  await eventually(() => dialogs.at(-1)?.kind === "select", t);
  const list = dialogs.at(-1)!.props;
  assert.match(list.title, /^PDD Kit · refunds · 19% · Writing the contracts$/);
  assert.deepEqual(list.options.map((option: Record<string, string>) => [option.category, option.title, option.description]), [
    ["Plan", "✓ What it should do, and how to check it", "done"],
    ["Plan", "● Contracts written and checked", "now"],
    ["Decisions", "Rounding", ""],
  ]);
  list.onSelect({ value: list.options[1].value });
  const card = dialogs.at(-1)!;
  assert.equal(card.kind, "alert");
  assert.equal(card.props.title, "Contracts written and checked");
  assert.match(card.props.message, /^Wrote the contracts · 11 Dec 10:05 UTC\n\nThis step was recorded before pdd-kit kept links to the\nchat\.$/);
  card.props.onConfirm();
  await eventually(() => dialogs.filter(dialog => dialog.kind === "select").length === 2, t);
  unregister!();
  assert.equal(commands.length, 0);
});

test("without OpenCode's command layer or dialogs, /pdd-status registers nothing", () => {
  assert.equal(registerStatusDialog({ state: { path: { directory: scratch } } } as never), undefined);
});
