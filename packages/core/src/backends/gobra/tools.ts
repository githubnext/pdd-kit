import { resolve } from "node:path";

import { justifiedLine } from "../../trust/ledger.ts";
import { printedText } from "../../workflows/lib/printed-path.ts";
import { UsageError, type ToolHelp } from "../tool-help.ts";
import { fileWords, trustGateTool, trustTool } from "../trust-kit/tools.ts";
import type { BackendGate, BackendTool } from "../types.ts";
import { gobraCheck, gobraReport } from "./report.ts";
import { goInputs, isGoFile } from "./unit.ts";

const inputs = [{ term: "<file.go>…", description: "One or more .go or .gobra files. Each package includes sibling sources, specs and *_spots_test.go files." }];

function sourceFiles(args: readonly string[], tool: string): readonly string[] {
  if (!args.length || !args.every(isGoFile)) throw new UsageError(`Name the Go files to check: pdd-kit tool gobra ${tool} <file.go>…`);
  return args;
}

const checkHelp: ToolHelp = {
  summary: "Checks Go packages with the pinned Gobra and prints its output.",
  usage: "pdd-kit tool gobra check <file.go>…",
  details: [
    "Runs Gobra with --overflow and --noassumeInjectivityOnInhale. Ordinary *_test.go and *_refute_*.go inputs run only when named explicitly. Use trust for the final proof, including build parity and refuted SPOTs.",
  ],
  arguments: inputs,
  options: [],
  exitCodes: [
    { term: "0", description: "Gobra checked every package successfully." },
    { term: "1", description: "Gobra reported errors or the command could not run." },
    { term: "2", description: "An argument or option was missing or invalid." },
    { term: "125", description: "A soundness hazard or incomplete verifier run prevented checking the package." },
  ],
  example: "pdd-kit tool gobra check pkg/arith/arith.go",
  expectedOutput: "Gobra found 0 errors.",
};

const reportHelp: ToolHelp = {
  summary: "Runs Gobra and reports diagnostics, stats.json members and trust markers.",
  usage: "pdd-kit tool gobra report <file.go>…",
  details: [
    "Runs the pinned Gobra with --overflow, --noassumeInjectivityOnInhale and --checkConsistency. Prints diagnostics, member status and assumption markers. Reports soundness hazards without running Gobra on those packages. This is not a proof verdict.",
  ],
  arguments: inputs,
  options: [],
  exitCodes: [
    { term: "0", description: "Printed the report, including any PROBLEM or UNSOUND findings." },
    { term: "1", description: "A file could not be read or the verifier could not start." },
    { term: "2", description: "An argument or option was missing or invalid." },
  ],
  example: "pdd-kit tool gobra report pkg/arith/arith.go",
  expectedOutput: "$ java ... -jar gobra.jar ...\nexit 0\nGobra reported 0 errors.\nGobra stats.json members:\n  VERIFIED   arith.SafeMidpoint(int, int) (FunctionDeclaration)\nNo JVM or solver override is set.",
};

const trustHelp: ToolHelp = {
  summary: "Verifies Go packages, their trust account, build parity and SPOTs.",
  usage: "pdd-kit tool gobra trust [--root <dir>] <file.go>…",
  details: [
    "Runs the pinned Gobra with --overflow, --noassumeInjectivityOnInhale and --checkConsistency and checks its stats.json. Refuses soundness hazards and requires // TRUSTED: <why> above each trusted item, bodyless declaration and domain axiom. Checks stock Go build parity and positive SPOTs, and verifies that Gobra rejects each sibling *_refute_*.go separately.",
  ],
  arguments: inputs,
  options: [
    { term: "--root <dir>", description: "Repository root. Default: Git top level, else the current directory. File arguments are relative to the working directory." },
  ],
  exitCodes: [
    { term: "0", description: "Trust gate passed (`trust account: justified`)." },
    { term: "1", description: "One or more trust checks failed." },
    { term: "2", description: "An argument or option was missing or invalid." },
  ],
  example: "pdd-kit tool gobra trust pkg/arith/arith.go pkg/arith/arith_spots_test.go",
  expectedOutput: `verified   arith.SafeMidpoint(int, int)  (FunctionDeclaration)\n${justifiedLine}`,
};

export const gobraTools = {
  report: {
    describe: reportHelp.summary,
    help: reportHelp,
    run: (args, signal) => gobraReport(sourceFiles(args, "report"), process.cwd(), signal),
  },
  check: {
    describe: checkHelp.summary,
    help: checkHelp,
    async run(args, signal) {
      const files = sourceFiles(args, "check");
      const mutant = Boolean(process.env.PDD_KIT_MUTANT);
      try {
        return await gobraCheck(files, process.cwd(), signal, mutant);
      } catch (error) {
        if (!mutant || signal.aborted) throw error;
        return { text: `Could not check mutant: ${printedText(String(error))}`, exitCode: 125 };
      }
    },
  },
  // Gobra and Go run on a copy of the packages' files that goInputs lists, and the gate refuses an import in any of them.
  trust: trustTool("gobra", trustHelp, async (args, root) => ({ read: [...(await goInputs(fileWords(args, ["--root"]).map(file => resolve(file)), root)).dependencies], sought: [] })),
  "trust-gate": trustGateTool("gobra"),
} as const satisfies Readonly<Record<string, BackendTool | BackendGate>>;
