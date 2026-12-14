// What /pdd-status does: prints the checklist, then offers the steps and answers that open, and prints the one picked.
import { installedPddKit, runPddKit } from "../../../scripts/pdd-kit.mjs";

const nothing = "PDD Kit can't show progress: pdd-kit printed nothing.";

/** Runs `pdd-kit tool progress <args>` in the project folder, which is the folder Copilot CLI starts the extension in. */
export function runProgress(args) {
  const installed = installedPddKit();
  if (!installed) return { ok: false, text: "PDD Kit can't show progress: pdd-kit isn't in an absolute folder on PATH." };
  const result = runPddKit(installed, ["tool", "progress", ...args], { stdio: ["ignore", "pipe", "pipe"], encoding: "utf8", timeout: 20_000 });
  if (result.status === 0) return { ok: true, text: result.stdout.trimEnd() };
  return { ok: false, text: (result.stderr || result.stdout || "").trimEnd() || `PDD Kit can't show progress: ${result.error?.message ?? `pdd-kit exited with ${result.status}`}` };
}

/** The rows of `show --format checklist --links` that end with a number for `open`, each as a choice for the picker. */
export function numberedRows(checklist) {
  return checklist.split("\n").flatMap((line) => {
    const match = /^(.*?)\s*#(\d+)$/.exec(line.trim());
    if (!match) return [];
    const parts = match[1].replace(/^[^\p{L}\p{N}]\s+/u, "").replace(/\s*·$/, "").split(/\s{2,}/);
    return [{ number: match[2], label: `${match[2]}. ${parts.join(" · ")}` }];
  });
}

const print = (result, log) => log(result.text || nothing, result.ok && result.text ? undefined : "error");

/**
 * `/pdd-status`: the checklist; `/pdd-status links`: the checklist with a number on each row that opens;
 * `/pdd-status <number>`: what that number opens. After a checklist, a picker offers the rows that open, where the
 * person can pick one or press Esc.
 */
export async function pddStatus(args, { run, log, select }) {
  const [word] = args.trim().split(/\s+/);
  if (/^\d+$/.test(word ?? "")) return print(run(["open", word]), log);
  const links = word === "links";
  const shown = run(["show", "--format", "checklist", ...(links ? ["--links"] : [])]);
  await print(shown, log);
  if (!shown.ok || !shown.text || select === undefined) return;
  const listed = links ? shown : run(["show", "--format", "checklist", "--links"]);
  const rows = listed.ok ? numberedRows(listed.text) : [];
  if (rows.length === 0) return;
  const picked = await select("Open what happened at a step or answer? Esc closes.", rows.map((row) => row.label));
  const row = rows.find((row) => row.label === picked || row.number === picked?.trim());
  if (row) await print(run(["open", row.number]), log);
}
