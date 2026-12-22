/**
 * The LemmaScript trust account through the API, for pdd-status-trial.ts --bench: the gate `pdd-kit tool lemmascript
 * trust` runs, without the command line's start, its receipts or its progress record. It loads the gate from the PDD Kit
 * checkout whose packages/core is `core`, checks `files` in the current folder, and writes `{"ms", "exitCode"}` to `out`,
 * timing only the account.
 *
 * Usage: node tests/support/trust-api.ts <checkout>/packages/core <out.json> <file>…
 */
import { writeFileSync } from "node:fs";
import { join } from "node:path";
import { pathToFileURL } from "node:url";

const [core = "", out = "", ...files] = process.argv.slice(2);
const load = (path: string) => import(pathToFileURL(join(core, path)).href);
await load("bin/load-typescript.mjs");
(await load("src/program-launch.ts")).searchPathOnly();
const { trustGate } = await load("src/backends/trust-kit/main.ts");
const { leanAuditProgram } = await load("src/backends/lean-kit/audit.ts");
const started = performance.now();
const result = await trustGate(["lemmascript", ...files], leanAuditProgram);
const ms = performance.now() - started;
process.stdout.write(result.text.endsWith("\n") ? result.text : `${result.text}\n`);
writeFileSync(out, `${JSON.stringify({ ms, exitCode: result.exitCode })}\n`);
process.exitCode = result.exitCode;
