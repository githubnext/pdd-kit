/** @jsxImportSource @opentui/solid */
import { createSignal, Show } from "solid-js";

import { pddKitTui } from "./tui-plugin.ts";

/**
 * PDD Kit in OpenCode's TUI: the project's verification progress beside the prompt. OpenCode 1.19.6 and OpenCode 2 load
 * this file through the package's `exports["./tui"]`, and each calls its own entry of the one default export.
 */
export default pddKitTui(colour => {
  const [line, setLine] = createSignal<string>();
  return {
    show: text => void setLine(text),
    draw: () => <Show when={line()}>{text => <text fg={colour()} wrapMode="none" truncate>{text()}</text>}</Show>,
  };
});
