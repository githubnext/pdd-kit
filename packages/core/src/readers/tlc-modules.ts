/**
 * What TLC says it read, from what it printed: each file it parsed, a standard module's too, which TLC copies out of its
 * jar, from its `Parsing file <path>` lines; and each module it processed, by name, from its `Semantic processing of
 * module <name>` lines. It throws when TLC names no file or no module, since it reads at least its spec.
 */
export function readTlcModules(output: string): { files: string[]; modules: string[] } {
  const lines = output.split(/\r?\n/);
  const named = (line: RegExp) => [...new Set(lines.flatMap(text => line.exec(text)?.[1] ?? []))];
  const read = { files: named(/^Parsing file (.+)$/), modules: named(/^Semantic processing of module (\S+)$/) };
  if (read.files.length === 0 || read.modules.length === 0) throw new Error(`TLC named no ${read.files.length === 0 ? "file it parsed" : "module it processed"}`);
  return read;
}
