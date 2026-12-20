import { createHash } from "node:crypto";
import { mkdir, mkdtemp, rm, writeFile } from "node:fs/promises";
import { tmpdir } from "node:os";
import { dirname, join } from "node:path";

import { printedPath } from "../../workflows/lib/printed-path.ts";
import { pathFrom, realPathAsStored, repositoryPath } from "../../workflows/lib/repository-paths.ts";
import { readGobraBytes } from "./runner.ts";
import { goInputs } from "./unit.ts";

export interface GoSnapshot {
  root: string;
  packages: string[][];
  dependencies: Set<string>;
}

export async function withGoSnapshot(root: string, files: readonly string[], signal: AbortSignal | undefined, check: (snapshot: GoSnapshot) => Promise<void>): Promise<void> {
  signal?.throwIfAborted();
  const original = await goInputs(files, root);
  const scratch = await mkdtemp(join(tmpdir(), "pdd-kit-gobra-source-"));
  try {
    const copy = realPathAsStored(scratch);
    const target = (file: string) => {
      const name: string = pathFrom(root, file);
      if (repositoryPath(root, file) !== name) throw new Error(`Go input is outside the project or reached through a link: ${printedPath(name)}`);
      return join(copy, name);
    };
    const digests = new Map<string, string>();
    for (const file of original.dependencies) {
      const dest = target(file);
      const bytes = await readGobraBytes(file, signal);
      digests.set(file, createHash("sha256").update(bytes).digest("hex"));
      await mkdir(dirname(dest), { recursive: true });
      await writeFile(dest, bytes, { flag: "wx", mode: 0o600, signal });
    }
    await check({ root: copy, packages: original.packages.map(group => group.map(target)), dependencies: new Set([...digests.keys()].map(target)) });
    signal?.throwIfAborted();
    const current = await goInputs(files, root);
    if (current.dependencies.size !== digests.size) throw new Error("The Go package file list changed during verification. Run the check again.");
    for (const file of current.dependencies) {
      const expected = digests.get(file);
      if (!expected) throw new Error("The Go package file list changed during verification. Run the check again.");
      for (const path of [target(file), file]) {
        const bytes = await readGobraBytes(path, signal);
        if (createHash("sha256").update(bytes).digest("hex") !== expected) {
          throw new Error(`${printedPath(pathFrom(root, file))} changed during verification. Run the check again.`);
        }
      }
    }
  } finally {
    await rm(scratch, { recursive: true, force: true, maxRetries: 5 });
  }
}
