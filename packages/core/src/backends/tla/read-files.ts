import { existsSync } from "node:fs";
import { basename, dirname, join } from "node:path";

import { readTlcModules } from "../../readers/tlc-modules.ts";
import type { TlcRun } from "./tlc.ts";

/**
 * The files TLC read in `run`, for the receipt of a run that passed: the configuration, and each module it says it
 * parsed but the standard ones, which it copies out of its jar into the run's own folder. TLC names a module it reached
 * through a link by where the link leads, so what has that module's name beside the spec, where TLC looks first, is
 * listed too.
 */
export function modulesRead(run: TlcRun, spec: string, config: string): string[] {
  if (run.cut) throw new Error("the modules the spec extends can't be told: TLC printed more than pdd-kit keeps");
  const modules = readTlcModules(run.output).filter(file => dirname(file) !== run.scratch);
  return [spec, config, ...modules, ...modules.map(file => join(dirname(spec), basename(file))).filter(file => existsSync(file))];
}
