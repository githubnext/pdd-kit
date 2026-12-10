/**
 * What the two Pulse backends share: the F* skills they name, the libraries F* loads from their checked files, the Pulse
 * SPOT template, and the readers of F*'s output (`report.ts`). It
 * exports no backend: each Pulse backend pins its own F*.
 */
import { maskSource } from "../trust-kit/sites.ts";
import type { Unit } from "../types.ts";

export { describeFStarOutput, escapeNames, escapeReport, fstarEnvironmentNotes, readFStarMessages, scanFStarSource, solverOverrides, tacticAdmit, type FStarMessage } from "./report.ts";

/** The vendored F* skills every Pulse backend names: checking, debugging stuck proofs, SMT profiling, reviewing specs, and the F* coder's conventions. */
export const fstarSkills = ["fstarverifier", "proofdebugging", "smtprofiling", "specreview", "fstar-coder"] as const;

/** The library namespaces F* must load from their checked files, never check again, as PAL's own makefiles pass them. */
export const pulseLibraries = ["Prims", "FStar", "Pulse.Nolib", "Pulse.Class", "Pulse.Lib", "PulseCore"] as const;

const snake = (name: string) => name.replace(/([a-z0-9])([A-Z])/g, "$1_$2").replace(/[^A-Za-z0-9_]/g, "_").toLowerCase();

/**
 * A SPOT written in Pulse, the shape of AlgoStar's insertion-sort SPOT: a `fn` that needs nothing, runs the contract
 * under test on one concrete input and returns whether the expected output came back, proved to be `true`. It calls the
 * contract-only declaration, never the body.
 */
export const pulseSpotTemplate = (unit: Unit) => [
    `fn spot_${snake(unit.name)}_<case> ()`,
    "  requires emp",
    "  returns r: bool",
    "  ensures pure (r == true)",
    "{",
    "  let out = <the contract-only declaration applied to a concrete input>;",
    "  (out = <the expected output>)",
    "}",
].join("\n");

/**
 * `text` with its comments blanked to spaces, every newline and every other character where it was, as the trust gates
 * read `language` (`maskSource`). A C source is read as every C dialect gcc and clang lex, and a character counts as
 * comment only where all of them read it so; a C# source is read with its verbatim, interpolated and raw strings. So a
 * literal never hides code from a scan, a quote never runs past its line, and each line keeps its number.
 */
export function withoutCComments(text: string, language: "c" | "csharp"): string {
    return maskSource(text, language).uncommented;
}

