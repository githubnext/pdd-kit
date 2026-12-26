/**
 * The files TLC says it parsed, in its order, from what it printed: a `Parsing file <path>` line for each module, a
 * standard one too, which TLC copies out of its jar. It throws when TLC names none, since TLC parses at least its spec.
 */
export function readTlcModules(output: string): string[] {
  const files = [...new Set(output.split(/\r?\n/).flatMap(line => /^Parsing file (.+)$/.exec(line)?.[1] ?? []))];
  if (files.length === 0) throw new Error("TLC named no file it parsed");
  return files;
}
