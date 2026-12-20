import { printedPath, printedTail } from "../../workflows/lib/printed-path.ts";
import { tail } from "../../workflows/lib/processes.ts";
import { pathFrom } from "../../workflows/lib/repository-paths.ts";
import { containedFolder } from "../contained-writes.ts";
import { filesOnDisk } from "../planned.ts";
import type { Support, Unit } from "../types.ts";
import { gobraErrorLines, runGobra } from "./gobra-run.ts";
import { gobraSoundnessProblems } from "./soundness.ts";
import { gobraUnitFiles, goPackages, isGoFile } from "./unit.ts";

export const goErasureCommand = { argv: ["go", "build", "./..."] } as const;

const detail = (error: unknown) => printedTail(error instanceof Error ? error.message : String(error));

export async function gobraSupports(unit: Unit, signal: AbortSignal, cwd = process.cwd()): Promise<Support> {
  const source = unit.source.split("::")[0]!;
  if (!isGoFile(source)) return { ok: false, reasons: [`${printedPath(source)} is not a .go or .gobra file.`] };

  const relation = { kind: "in-place", erasure: goErasureCommand } as const;
  const { existing } = await filesOnDisk(gobraUnitFiles(unit), cwd);
  if (!existing.length) {
    return { ok: true, relation, why: "No Go files exist for this unit yet; Gobra verifies Go in place once they are written." };
  }

  let packages: string[][];
  try {
    packages = await goPackages(existing, cwd);
  } catch (error) {
    return { ok: false, reasons: [`Could not read the Go package: ${detail(error)}`] };
  }

  const reasons: string[] = [];
  const folder = await containedFolder(cwd);
  try {
    for (const file of packages.flat()) {
      signal.throwIfAborted();
      const given = pathFrom(cwd, file);
      let read;
      try {
        read = await folder.read(file);
      } catch (error) {
        reasons.push(`${printedPath(given)} could not be read: ${detail(error)}`);
        continue;
      }
      if (read === undefined) {
        reasons.push(`${printedPath(given)} could not be read: file not found`);
        continue;
      }
      for (const problem of gobraSoundnessProblems(given, read.text)) reasons.push(problem.message);
    }
  } finally {
    folder.close();
  }
  if (reasons.length) return { ok: false, reasons };

  for (const files of packages) {
    const run = await runGobra(files, { cwd, noVerify: true }, signal);
    if (run.error !== undefined || run.exitCode === null) {
      const message = run.error ?? (run.output.trim() || "process exited without a status code");
      throw new Error(`Could not run Gobra: ${printedTail(message)}`);
    }
    const errors = gobraErrorLines(run.output);
    if (errors.length) reasons.push(...errors);
    else if (run.exitCode !== 0) {
      const output = printedTail(tail(run.output.trim(), 1500));
      reasons.push(`Gobra exited with code ${run.exitCode}${output ? `: ${output}` : ""}`);
    }
  }
  return reasons.length ? { ok: false, reasons } : { ok: true, relation };
}
