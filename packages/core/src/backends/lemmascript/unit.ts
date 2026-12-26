import { extname } from "node:path";

import type { Unit } from "../types.ts";
import { leanBase, leanFile } from "./lean-modules.ts";

export const typeScriptExtensions = [".ts", ".mts", ".cts"];
export const sourcePath = (unit: Pick<Unit, "source">) => unit.source.split("::")[0] ?? unit.source;
export const isTypeScript = (file: string) => typeScriptExtensions.includes(extname(file));

/** The TypeScript files a unit covers: its source file and each of its files that is TypeScript. */
export const unitFiles = (unit: Pick<Unit, "source" | "files">) => [...new Set([sourcePath(unit), ...unit.files].filter(isTypeScript))];

/**
 * The files of the unit the TypeScript `files` make that the trust gate and the report read, whether or not each is
 * there: each file, the code file beside a SPOT file, and the `.types`, `.def`, `.spec` and `.proof` Lean files of each,
 * named as lsc names them from the text `read` gives of a file, or undefined for one that can't be read.
 */
export async function unitInputs(files: readonly string[], read: (file: string) => Promise<string | undefined>): Promise<string[]> {
  const sources = [...new Set(files.flatMap(file => {
    const code = file.replace(/\.test(\.[cm]?[jt]sx?)$/, "$1");
    return code === file ? [file] : [file, code];
  }))];
  const lean = await Promise.all(sources.map(async file => {
    const base = leanBase(file, await read(file) ?? "");
    return (["types", "def", "spec", "proof"] as const).map(part => leanFile(base, part));
  }));
  return [...new Set([...sources, ...lean.flat()])];
}
