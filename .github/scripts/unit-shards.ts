import { execFileSync } from "node:child_process";
import { readFileSync } from "node:fs";

import { dependencies, graph, type Repository } from "./test-plan.ts";

/**
 * Committed units, each by its TypeScript source, grouped so that a unit and every unit it imports, directly or through
 * other modules, share a group: a trust gate run over one group finds every proof the group's units import.
 */
export function unitGroups(repository: Repository, units: readonly string[]): string[][] {
  const edges = graph(repository);
  const group = new Map(units.map(unit => [unit, unit]));
  const find = (unit: string): string => {
    const parent = group.get(unit)!;
    if (parent === unit) return unit;
    const root = find(parent);
    group.set(unit, root);
    return root;
  };
  for (const unit of units) {
    for (const reached of dependencies(edges, unit)) if (group.has(reached)) group.set(find(reached), find(unit));
  }
  const groups = new Map<string, string[]>();
  for (const unit of units) groups.set(find(unit), [...(groups.get(find(unit)) ?? []), unit]);
  return [...groups.values()];
}

/** Groups spread over `total` runners, the largest first, each to the runner with the fewest units so far. */
export function runnerParts(groups: readonly (readonly string[])[], total: number): string[][] {
  const parts: string[][] = Array.from({ length: total }, () => []);
  for (const group of [...groups].sort((left, right) => right.length - left.length || left[0]!.localeCompare(right[0]!))) {
    parts.reduce((fewest, part) => (part.length < fewest.length ? part : fewest)).push(...group);
  }
  return parts;
}

function main(argv: readonly string[]): number {
  const [shard, total] = (argv[0] ?? "").split("/").map(Number);
  if (!shard || !total || shard > total) {
    console.error("usage: unit-shards.ts SHARD/TOTAL");
    return 2;
  }
  const files = execFileSync("git", ["ls-files", "-z"], { encoding: "utf8", maxBuffer: 64 * 1024 * 1024 }).split("\0").filter(Boolean);
  const tracked = new Set(files);
  const generated = files.filter(file => file.endsWith(".def.lean"));
  const units = generated.map(file => `${file.slice(0, -".def.lean".length)}.ts`).filter(unit => tracked.has(unit));
  const repository: Repository = { files, read: path => readFileSync(path, "utf8") };
  const mine = new Set(runnerParts(unitGroups(repository, units), total)[shard - 1]);
  console.log(`Runner ${shard} of ${total} proves ${mine.size} of ${units.length} units:`);
  for (const unit of mine) console.log(`  ${unit}`);
  const others = generated.filter(file => !mine.has(`${file.slice(0, -".def.lean".length)}.ts`));
  if (others.length > 0) execFileSync("git", ["rm", "--cached", "--quiet", "--", ...others]);
  return 0;
}

if (import.meta.main) process.exitCode = main(process.argv.slice(2));
