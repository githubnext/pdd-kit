import assert from "node:assert/strict";
import { EventEmitter } from "node:events";
import { existsSync, mkdirSync, readFileSync, rmSync, writeFileSync } from "node:fs";
import { join } from "node:path";
import { after, test } from "node:test";
import { fileURLToPath } from "node:url";

import { eventually } from "../../../packages/core/test/support/eventually.ts";
import { temporary } from "../../../packages/core/test/support/hermetic.ts";
import { pddKitTui } from "../tui-plugin.ts";

const pluginFolder = fileURLToPath(new URL("..", import.meta.url));
const scratch = temporary("pdd-kit-opencode-tui-");
after(() => rmSync(scratch, { recursive: true, force: true }));

/** A project folder with a progress record of one plan at `step`, or none until `record` writes one. */
function projectAt(name: string, step?: string): { folder: string; record(step: string): void } {
  const folder = join(scratch, name);
  mkdirSync(join(folder, ".pdd-kit", "state"), { recursive: true });
  const record = (at: string) => writeFileSync(join(folder, ".pdd-kit", "state", "progress.json"), JSON.stringify({
    version: 1, setup: [], active: { kind: "plan", slug: "refunds" },
    plans: [{ slug: "refunds", step: at, tries: { review: 0, attack: 0 }, backends: [], history: [{ step: at, at: "2026-12-11T10:00:00.000Z" }] }],
  }));
  if (step !== undefined) record(step);
  return { folder, record };
}

/** A stand-in for tui.tsx's view of the line: it keeps the line shown, and draws it as text with the colour it was given. */
function fakeView() {
  const view = { line: undefined as string | undefined, shown: [] as (string | undefined)[], colour: () => "" as unknown };
  const plugin = pddKitTui(colour => {
    view.colour = colour;
    return { show: line => { view.line = line; view.shown.push(line); }, draw: () => `${String(view.colour())}: ${view.line ?? ""}` as never };
  });
  return { view, plugin };
}

/** OpenCode's renderer: its width in columns, and a resize event. */
const terminal = (width: number) => Object.assign(new EventEmitter(), { width });

const short = "⊢ PDD refunds 19% · Writing the contrac…";

test("the TUI plugin is the package's exports[\"./tui\"], and its default passes both OpenCode loaders' checks", () => {
  const manifest = JSON.parse(readFileSync(join(pluginFolder, "package.json"), "utf8"));
  assert.deepEqual(manifest.exports, { ".": "./server.ts", "./tui": "./tui.tsx" }, "no ./server key, which OpenCode 1 would load before main");
  assert.equal(manifest.main, "./index.ts");
  assert.ok(existsSync(join(pluginFolder, "tui.tsx")));
  const { plugin } = fakeView();
  assert.equal(plugin.id, "pdd-kit", "OpenCode 1 needs an id for a file:// plugin; OpenCode 2 needs a non-empty one");
  assert.equal(typeof plugin.tui, "function", "OpenCode 1 calls tui()");
  assert.equal(typeof plugin.setup, "function", "OpenCode 2 calls setup()");
  assert.ok(!("server" in plugin), "OpenCode 1 refuses a module with both server() and tui()");
});

test("OpenCode 1: the line sits right of the prompt in the theme's muted colour, follows the record and the terminal's width, and stops at unload", async t => {
  const project = projectAt("opencode-1", "plan.spec");
  const { view, plugin } = fakeView();
  const slots: Record<string, () => unknown>[] = [];
  const disposers: (() => void)[] = [];
  const renderer = terminal(200);
  await plugin.tui({
    state: { path: { directory: project.folder } },
    theme: { current: { textMuted: "muted" } },
    renderer,
    slots: { register: ({ slots: registered }: { slots: Record<string, () => unknown> }) => { slots.push(registered); return "pdd-kit"; } },
    lifecycle: { onDispose: (dispose: () => void) => { disposers.push(dispose); return () => {}; } },
  } as never);
  assert.deepEqual(slots.map(registered => Object.keys(registered).sort()), [["home_prompt_right", "session_prompt_right"]]);
  await eventually(() => view.line, { signal: t.signal });
  assert.equal(slots[0]!.session_prompt_right!(), `muted: ${short}`, "at most 40 columns");
  assert.equal(slots[0]!.home_prompt_right!(), `muted: ${short}`);

  renderer.width = 60;
  renderer.emit("resize");
  await eventually(() => view.line !== short, { signal: t.signal });
  assert.equal(view.line, "⊢ PDD refunds 19% · Writing t…", "half of 60 columns");

  project.record("plan.check");
  await eventually(() => view.line?.includes("Checking"), { signal: t.signal });
  assert.equal(view.line, "⊢ PDD refunds 19% · Checking …");

  for (const dispose of disposers) dispose();
  assert.equal(view.line, undefined, "unloading hides the line");
  assert.equal(renderer.listenerCount("resize"), 0, "and stops following the terminal");
});

test("OpenCode 2: the line is under a session's prompt and in the home screen's footer, and setup's cleanup takes it away", async t => {
  const project = projectAt("opencode-2", "plan.spec");
  const { view, plugin } = fakeView();
  const claims = new Map<string, (input?: { sessionID?: string }) => unknown>();
  const renderer = terminal(200);
  const cleanup = plugin.setup({
    location: { directory: project.folder },
    renderer,
    theme: { text: { muted: "muted" } },
    ui: { slot: ({ append, render }: { append: string; render: (input?: { sessionID?: string }) => unknown }) => { claims.set(append, render); return () => void claims.delete(append); } },
  } as never);
  assert.deepEqual([...claims.keys()].sort(), ["home.footer.status", "prompt.footer.status"]);
  await eventually(() => view.line, { signal: t.signal });
  const underPrompt = (input: { sessionID?: string }) => (claims.get("prompt.footer.status")!(input) as () => unknown)();
  assert.equal(underPrompt({ sessionID: "ses_1" }), `muted: ${short}`);
  assert.equal(underPrompt({}), undefined, "the home screen's prompt leaves it to the footer, so it shows once");
  assert.equal(claims.get("home.footer.status")!(), `muted: ${short}`);
  cleanup();
  assert.deepEqual([...claims.keys()], []);
  assert.equal(view.line, undefined);
  assert.equal(renderer.listenerCount("resize"), 0);
});

test("a project with no progress record shows no line until a record appears", async t => {
  const project = projectAt("no-record");
  const { view, plugin } = fakeView();
  const cleanup = plugin.setup({ location: { directory: project.folder }, renderer: terminal(200), theme: { text: { muted: "muted" } }, ui: { slot: () => () => {} } } as never);
  t.after(cleanup);
  await eventually(() => view.shown.length > 0, { signal: t.signal });
  assert.deepEqual(view.shown, [undefined]);
  project.record("plan.spec");
  await eventually(() => view.line, { signal: t.signal });
  assert.equal(view.line, short);
});
