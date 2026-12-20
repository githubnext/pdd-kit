import { pathFrom } from "../../workflows/lib/repository-paths.ts";
import { ensureGobra, gobraPin, gobraZ3Pin, javaRuntimePin } from "../gobra-kit/pins.ts";
import { unitSource } from "../layout.ts";
import { sourceTool } from "../source.ts";
import { specQualityTools } from "../spec-quality-tools.ts";
import { trustGateFile, trustGateFolder } from "../trust-kit/file.ts";
import type { ProjectLayout, ProofBackend, ToolPin, Unit } from "../types.ts";
import { verifierHost, verifierInstall, verifierInstallCommand } from "../verifier-archives.ts";
import { gobraCi, gobraCommand, gobraReady } from "./gobra-run.ts";
import { gobraSources } from "./sources.ts";
import { gobraSupports } from "./support.ts";
import { gobraTerms } from "./terms.ts";
import { gobraTools } from "./tools.ts";
import { gobraUnitFiles, goPackages, isGoRefuteFile, isGoSpotFile } from "./unit.ts";

export const gobraLayout = {
  root: "<package>",
  spec: unitSource,
  specModule: "<package>/gobra_specs.gobra",
  spots: "<package>'s // pdd_spot functions in *_spots_test.go, and refuted SPOTs in *_refute_*.go behind //go:build pdd_refute_<name>",
  clients: "<package>'s own *_test.go tests, calling the SPOTs",
  trust: "<package>'s // TRUSTED: <why> comments directly above each trusted item, bodyless declaration, or axiom",
  crosscheck: "<package>'s own *_test.go tests",
} as const satisfies ProjectLayout;

const install = verifierInstallCommand("gobra");
const ensureTool = async (_cwd: string, signal: AbortSignal) => {
  await ensureGobra(signal);
};

const pins: readonly ToolPin[] = [
  { tool: gobraPin.tool, version: gobraPin.version, source: verifierHost },
  { tool: gobraZ3Pin.tool, version: gobraZ3Pin.version, source: verifierHost },
  { tool: javaRuntimePin.tool, version: javaRuntimePin.version, source: verifierHost },
];

const unitFilesFor = (unit: Unit) => {
  const spots = unit.spots?.filter(file => isGoSpotFile(file) && !isGoRefuteFile(file));
  const files = gobraUnitFiles({ ...unit, spots });
  return files.length ? files : [unit.source.split("::")[0]!];
};

export const gobra = {
  id: "gobra",
  title: "Go verified in place with Gobra (Viper + Z3)",
  languages: ["go"],
  supports: gobraSupports,
  ensureTool,
  setup: {
    pins,
    layout: gobraLayout,
    install: [install],
    ready: gobraReady,
  },
  translators: [],
  commands: {
    check: (unit: Unit) => gobraCommand(unitFilesFor(unit), false),
    prove: (unit: Unit) => gobraCommand(unitFilesFor(unit), true),
    checksTogether: true,
    async sources(unit: Unit, project: string) {
      const packages = await goPackages(unit.files, project);
      return { files: packages.flat().map(file => pathFrom(project, file)), how: "Go package sources, Gobra specifications and *_spots_test.go files" };
    },
  },
  ci: {
    install: [
      {
        name: `Install Gobra ${gobraPin.version.slice(0, 12)}, Z3 ${gobraZ3Pin.version}, and Temurin JRE ${javaRuntimePin.version}`,
        run: install,
        cacheKey: [gobraPin.version, gobraZ3Pin.version, javaRuntimePin.version],
      },
    ],
    files: [
      {
        path: `${trustGateFolder}/${trustGateFile}`,
        write: { argv: ["pdd-kit", "tool", "gobra", "trust-gate"] },
        describe: "the same gate as `pdd-kit tool gobra trust`, run with Node.js 18 or later, Go and the installed Gobra tools. It verifies each package, checks the trust comments, Gobra's stats.json and stock Go build parity, and checks positive and refuted SPOTs. Write it again whenever pdd-kit changes",
      },
    ],
    steps: [
      {
        name: `Run ${trustGateFolder}/${trustGateFile} on every Go package opted in by a tracked annotation, .gobra file, *_spots_test.go or *_refute_*.go. Verify the whole package with --overflow, --noassumeInjectivityOnInhale and --checkConsistency; fail if no package opts in`,
        run: gobraCi,
      },
    ],
  },
  skills: ["gobra"],
  tools: {
    ...gobraTools,
    ...specQualityTools("in-place", pins),
    install: verifierInstall("gobra", ensureTool),
    source: sourceTool("gobra", gobraSources),
  },
  terms: gobraTerms,
} satisfies ProofBackend;
