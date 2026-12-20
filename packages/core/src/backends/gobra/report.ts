import { relative } from "node:path";

import { readGobraOutput } from "../../readers/gobra.ts";
import { TrustLedger } from "../../trust/ledger.ts";
import { printedPath, printedTail, printedText } from "../../workflows/lib/printed-path.ts";
import { tail } from "../../workflows/lib/processes.ts";
import { containedFolder } from "../contained-writes.ts";
import { gobraPin } from "../gobra-kit/pins.ts";
import { gobraMarkers } from "./annotations.ts";
import { runGobra } from "./gobra-run.ts";
import { gobraSoundnessProblems } from "./soundness.ts";
import { gobraErrorLines, gobraMemberStatus, hasGobraEvidence, type GobraMemberStat } from "./stats.ts";
import { goPackages, gobraOverrides } from "./unit.ts";

export function summarizeStats(stats: readonly GobraMemberStat[]): string[] {
  return stats.map(member => `  ${gobraMemberStatus(member).padEnd(10)} ${printedText(member.name + member.args)} (${member.nodeType})`);
}

async function inspectPackage(files: readonly string[], cwd: string, report: boolean) {
  const problems: string[] = [];
  const markers: string[] = [];
  const folder = await containedFolder(cwd);
  try {
    for (const file of files) {
      const path = relative(cwd, file);
      const source = await folder.read(file);
      if (!source) throw new Error(`${printedPath(path)} could not be read`);
      for (const problem of gobraSoundnessProblems(path, source.text)) problems.push(`UNSOUND ${problem.message}`);
      if (!report) continue;
      for (const marker of gobraMarkers(source.text, path)) {
        if (marker.marker === "trusted" || marker.marker === "axiom") {
          markers.push(`Go ${printedPath(path)}:${marker.line}: ${marker.marker}: ${printedText(marker.text)}`);
        }
      }
    }
  } finally {
    folder.close();
  }
  return { problems, markers };
}

export function mutationJudged(run: { output: string; exitCode: number; stats?: readonly GobraMemberStat[] }, lines: string[]): boolean {
  const ledger = new TrustLedger();
  const subject = "Gobra mutation check";
  ledger.source(subject);
  const problem = ledger.obligation(subject, "local-body", subject, subject);
  if (problem) lines.push(problem);
  const { errors } = ledger.readWhole(readGobraOutput(run.output, "", gobraPin.commit), subject, lines);
  const failed = run.exitCode === 1 && errors !== undefined && errors > 0;
  const passed = run.exitCode === 0 && errors === 0;
  if ((failed || passed) && run.stats?.some(member => member.viperMembers.some(vm => hasGobraEvidence(member, vm, failed)))) {
    ledger.evidence("local-body", subject, failed ? "failed local verification" : "verified local body");
  }
  return ledger.verdict().justified;
}

export async function gobraCheck(files: readonly string[], cwd: string, signal: AbortSignal, mutant = false) {
  const lines: string[] = [];
  for (const inputs of await goPackages(files, cwd)) {
    const { problems } = await inspectPackage(inputs, cwd, false);
    if (problems.length) return { text: [...lines, ...problems].join("\n"), exitCode: 125 };
    const run = await runGobra(inputs, { cwd, collectStats: mutant }, signal);
    lines.push(printedTail(run.output.trimEnd()));
    if (run.error || run.exitCode === null) {
      lines.push(`Could not run Gobra: ${printedText(run.error ?? "process ended without an exit status")}`);
      return { text: lines.join("\n"), exitCode: 125 };
    }
    if (mutant && !mutationJudged({ output: run.output, exitCode: run.exitCode, stats: run.stats }, lines)) {
      lines.push(printedText(run.statsError ?? "Gobra did not record a matching verification result for a local body."));
      return { text: lines.join("\n"), exitCode: 125 };
    }
    if (run.exitCode !== 0) return { text: lines.join("\n"), exitCode: run.exitCode };
    if (!run.output.includes("Gobra found 0 errors.") || gobraErrorLines(run.output).length) {
      lines.push("Gobra did not report a successful verification.");
      return { text: lines.join("\n"), exitCode: 125 };
    }
  }
  return { text: lines.join("\n"), exitCode: 0 };
}

export async function gobraReport(files: readonly string[], cwd: string, signal: AbortSignal): Promise<string> {
  const lines: string[] = [];
  for (const inputs of await goPackages(files, cwd)) {
    const { problems, markers } = await inspectPackage(inputs, cwd, true);
    lines.push(...problems, ...markers);
    if (problems.length) {
      lines.push("Gobra did not run on this package because of the soundness findings above.");
      continue;
    }
    const run = await runGobra(inputs, { cwd, checkConsistency: true, collectStats: true }, signal);
    if (run.error || run.exitCode === null) throw new Error(`Could not run Gobra: ${printedTail(run.error ?? run.output)}`);
    lines.push(`$ ${printedText(run.command)}`, `exit ${run.exitCode}`);
    const errors = gobraErrorLines(run.output);
    if (errors.length) {
      lines.push("Gobra errors:", ...errors.map(err => `  ${err}`));
    } else if (run.exitCode === 0 && run.output.includes("Gobra found 0 errors.")) {
      lines.push("Gobra reported 0 errors.");
    } else {
      lines.push("PROBLEM Gobra did not report a successful verification.", printedTail(tail(run.output, 1_500)));
    }
    if (run.stats) {
      lines.push(run.stats.length ? "Gobra stats.json members:" : "Gobra stats.json recorded no members.", ...summarizeStats(run.stats));
    } else if (run.statsError) {
      lines.push(`PROBLEM ${printedText(run.statsError)}`);
    }
  }
  const notes = gobraOverrides.filter(name => Object.hasOwn(process.env, name)).map(name => `${name} is set`);
  lines.push(notes.length ? `Environment notes: ${notes.join("; ")}` : "No JVM or solver override is set.");
  return lines.join("\n");
}
