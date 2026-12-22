import type { BackendTitles } from "./render.ts";

/**
 * backendTitles (view.ts) of pdd-kit's own backends, in the registry's order, written out so that an agent's hook and
 * status line and the progress commands name them without loading every backend. backends-registry.test.ts checks it
 * against the registry.
 */
export const registryTitles: BackendTitles = {
  verus: "Verus",
  lemmascript: "LemmaScript on Lean",
  "pulse-c": "Pulse through PAL",
  "pulse-csharp": "Pulse through pal-csharp",
  gobra: "Go verified in place with Gobra (Viper + Z3)",
  tla: "TLA+ model checked by TLC",
};
