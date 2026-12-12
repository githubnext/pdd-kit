import { progressDisplay } from "@githubnext/pdd-kit-core";

/** The terminal OpenCode draws in, as its renderer reports it: how many columns it has, and when that changes. */
interface Terminal {
  readonly width: number;
  on(event: "resize", listener: () => void): unknown;
  off(event: "resize", listener: () => void): unknown;
}

/**
 * The part of OpenCode 1's TUI plugin API this plugin uses, as `@opencode-ai/plugin` 1.19.6 declares it in
 * `dist/tui.d.ts`. Its own types pull in OpenTUI, which the host provides at run time, so this file doesn't import them.
 * A colour is an OpenTUI RGBA from the theme, passed through to the text as it is.
 */
interface OpenCode1TuiApi {
  state: { path: { directory: string } };
  theme: { current: { textMuted: unknown } };
  renderer: Terminal;
  slots: { register(plugin: { slots: { session_prompt_right(): unknown; home_prompt_right(): unknown } }): string };
  lifecycle: { onDispose(dispose: () => void): () => void };
}

/**
 * The part of OpenCode 2's TUI plugin context this plugin uses, as `@opencode/plugin` 2.5.1 declares it in
 * `src/tui/context.ts`. The package isn't a dependency, as in server.ts.
 */
interface OpenCode2TuiContext {
  location: { directory: string } | undefined;
  renderer: Terminal;
  theme: { text: { muted: unknown } };
  ui: {
    slot(claim: { append: "prompt.footer.status"; render: (input: { sessionID?: string }) => unknown }): () => void;
    slot(claim: { append: "home.footer.status"; render: () => unknown }): () => void;
  };
}

/** The progress line on screen: `show` sets the line, and undefined hides it; `draw` renders it in its slot. */
export interface LineView {
  show(line: string | undefined): void;
  draw(): unknown;
}

/**
 * The line shares its row with OpenCode's own words (the agent and model in OpenCode 1, the prompt's state and key
 * hints in OpenCode 2), so it takes at most 40 columns, and half the terminal's in a narrow one. It gives up what comes
 * next, then the bar, before it cuts its words.
 */
export const lineWidth = (columns: number): number => Math.min(40, Math.floor(columns / 2));

/** Keeps `show` in step with the progress line of the project `directory` is in, until the returned function is called. */
function followProgress(directory: string, terminal: Terminal, show: (line: string | undefined) => void): () => void {
  const display = progressDisplay({
    get columns() { return lineWidth(terminal.width); },
    on: (event, listener) => terminal.on(event, listener),
    off: (event, listener) => terminal.off(event, listener),
  });
  void display.start(directory, { setStatus: (_key, line) => show(line) });
  return display.stop;
}

/**
 * PDD Kit's TUI plugin for OpenCode 1.19.6 (`tui`) and OpenCode 2 (`setup`): the project's verification progress as one
 * line in the theme's muted text colour. OpenCode 1 shows it right of the prompt's agent and model, on the home screen
 * and in a session. OpenCode 2 shows it under a session's prompt, and in the home screen's footer, which has more room
 * than the home prompt's. It follows the project's progress record, and shows nothing while the project has none.
 * `lineView` makes the line's view, given the colour to draw it in.
 */
export function pddKitTui(lineView: (colour: () => unknown) => LineView) {
  return {
    id: "pdd-kit",
    tui: async (api: OpenCode1TuiApi): Promise<void> => {
      const view = lineView(() => api.theme.current.textMuted);
      api.lifecycle.onDispose(followProgress(api.state.path.directory, api.renderer, view.show));
      api.slots.register({ slots: { session_prompt_right: view.draw, home_prompt_right: view.draw } });
    },
    setup: (ctx: OpenCode2TuiContext): (() => void) => {
      const view = lineView(() => ctx.theme.text.muted);
      const stop = followProgress(ctx.location?.directory ?? process.cwd(), ctx.renderer, view.show);
      const claims = [
        ctx.ui.slot({ append: "prompt.footer.status", render: input => () => input.sessionID === undefined ? undefined : view.draw() }),
        ctx.ui.slot({ append: "home.footer.status", render: view.draw }),
      ];
      return () => {
        for (const dispose of claims) dispose();
        stop();
      };
    },
  };
}
