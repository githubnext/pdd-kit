import { dirname, join } from "node:path";

import { readTlcModules } from "../../readers/tlc-modules.ts";
import type { FilesRead } from "../types.ts";
import type { TlcRun } from "./tlc.ts";

/**
 * The files TLC read in `run`, for the receipt of a run that passed: the configuration, and each module it says it
 * parsed but the standard ones, which it copies out of its jar into the run's own folder. TLC looks for each module, a
 * standard one too, beside the spec first, and names a file it reached through a link by where the link leads, so the
 * place there of each module it processed is one it sought, and so is that of a Java class of the module's name, which
 * overrides its operators.
 */
export function modulesRead(run: TlcRun, spec: string, config: string): FilesRead {
  if (run.cut) throw new Error("the modules the spec extends can't be told: TLC printed more than pdd-kit keeps");
  const { files, modules } = readTlcModules(run.output);
  return { read: [spec, config, ...files.filter(file => dirname(file) !== run.scratch)], sought: modules.flatMap(name => ["tla", "class"].map(kind => join(dirname(spec), `${name}.${kind}`))) };
}
