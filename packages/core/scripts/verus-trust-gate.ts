import { execFile } from "node:child_process";
import { createRequire } from "node:module";
import { mkdtemp, readdir, readFile, rm, writeFile } from "node:fs/promises";
import { tmpdir } from "node:os";
import { dirname, join, posix, relative, sep } from "node:path";
import { fileURLToPath } from "node:url";
import { promisify } from "node:util";

import { verusGateBody } from "../src/backends/trust-kit/file.ts";

/**
 * Writes src/backends/verus/trust-gate-body.mjs, the Verus part of the trust-gate.mjs a project commits, from the code
 * `pdd-kit tool verus trust` runs: TypeScript's own compiler emits account.ts and the modules it imports as JavaScript,
 * and this joins them, in the order they import each other, into one module with one import per Node module.
 *
 *   node scripts/verus-trust-gate.ts   after a change to src/backends/verus/{account,vir,trust,ascii,rusttext,derives,justify,expand,unzip,system,platform-rules}.ts
 */

const repository = fileURLToPath(new URL("..", import.meta.url));
/** The modules in the order each one's imports come before it, each by its path from src/backends/verus. */
export const verusGateModules = ["platform-rules", "system", "unzip", "rusttext", "derives", "ascii", "vir", "trust", "justify", "expand", "account"];

/**
 * One module from the JavaScript the compiler emitted, keyed by its path from src/backends/verus, such as `account.js`
 * or `../../shell-words.js`: it stops unless the files are exactly `<module>.js` for each of `modules`, so a module one of
 * them starts to import can't be left out, and reads `\r\n` as `\n`, as a compiler on Windows writes it.
 */
export function joinEmitted(emitted: ReadonlyMap<string, string>, modules: readonly string[] = verusGateModules): string {
  const expected = modules.map(name => `${name}.js`);
  const extra = [...emitted.keys()].filter(name => !expected.includes(name));
  const missing = expected.filter(name => !emitted.has(name));
  if (extra.length || missing.length) throw new Error(`the compiler emitted ${[...emitted.keys()].sort().join(", ")}, and the Verus gate is made of ${expected.join(", ")}${extra.length ? `: add ${extra.join(", ")} to verusGateModules in the order of its imports` : ""}${missing.length ? `: ${missing.join(", ")} wasn't emitted` : ""}`);
  // The gate joins the modules into one scope, so each top-level name may be declared by one module only.
  const declaredBy = new Map<string, string>();
  for (const name of modules) {
    for (const found of emitted.get(`${name}.js`)!.matchAll(/^(?:export )?(?:async )?(?:function\*?|const|let|var|class) ([A-Za-z_$][\w$]*)/gm)) {
      const other = declaredBy.get(found[1]!);
      if (other !== undefined) throw new Error(`${other} and ${name}.js both declare ${found[1]}, which the gate's one scope can't hold`);
      declaredBy.set(found[1]!, `${name}.js`);
    }
  }
  /**
   * Whether `line`, in `file`, imports another of the modules in a form the one scope carries exactly: by a relative path
   * to one of them, and only names that module declares, each by its own name. A renamed, default or namespace import
   * would leave its name bound to nothing, or to another module's declaration of it.
   */
  const local = (line: string, file: string) => {
    const found = /^import \{ ([^}]*) \} from "(\.\.?\/[^"]+)";$/.exec(line);
    if (!found) return false;
    const from = posix.normalize(posix.join(posix.dirname(file), found[2]!));
    return expected.includes(from) && found[1]!.split(", ").every(binding => /^[A-Za-z_$][\w$]*$/.test(binding) && declaredBy.get(binding) === from);
  };
  const imports = new Map<string, Set<string>>();
  const bodies: string[] = [];
  for (const name of modules) {
    const lines: string[] = [];
    for (const line of emitted.get(`${name}.js`)!.replace(/\r\n/g, "\n").split("\n")) {
      const found = /^import \{ (.+) \} from "(node:[a-z_/]+)";$/.exec(line);
      if (found) for (const binding of found[1]!.split(", ")) imports.set(found[2]!, (imports.get(found[2]!) ?? new Set()).add(binding));
      else if (/^import /.test(line) && !local(line, `${name}.js`)) throw new Error(`${name}.js imports something trust-gate.mjs can't carry: ${line}`);
      else if (!/^import /.test(line)) lines.push(line.replace(/^export /, ""));
    }
    bodies.push(`// ${posix.basename(name)}.ts\n${lines.join("\n").trim()}\n`);
  }
  const head = [...imports].map(([module, bindings]) => `import { ${[...bindings].sort().join(", ")} } from "${module}";`).join("\n");
  return `${head}\n\n${bodies.join("\n")}`;
}

/** The Verus body of trust-gate.mjs, as the compiler emits it from the sources today. */
export async function emittedVerusGateBody(): Promise<string> {
  const out = await mkdtemp(join(tmpdir(), "pdd-kit-verus-gate-"));
  try {
    await promisify(execFile)(process.execPath, [join(dirname(createRequire(import.meta.url).resolve("typescript/package.json")), "bin", "tsc"),
      "--ignoreConfig", "--noEmit", "false", "--outDir", out, "--module", "nodenext", "--target", "es2022", "--types", "node", "--newLine", "lf",
      "--allowImportingTsExtensions", "--rewriteRelativeImportExtensions", "--verbatimModuleSyntax", "--strict", "--noUncheckedIndexedAccess", "--skipLibCheck",
      "--rootDir", join(repository, "src"), join(repository, "src/backends/verus/account.ts"),
    ], { cwd: repository });
    // With src/ as the root, a module outside src/backends/verus, such as src/shell-words.ts, is emitted in its own
    // folder, so each file is keyed by its path from the Verus modules' folder.
    const files = (await readdir(out, { recursive: true, withFileTypes: true })).filter(entry => entry.isFile()).map(entry => join(entry.parentPath, entry.name));
    const key = (file: string) => posix.relative("backends/verus", relative(out, file).split(sep).join("/"));
    return joinEmitted(new Map(await Promise.all(files.map(async file => [key(file), await readFile(file, "utf8")] as const))));
  } finally {
    await rm(out, { recursive: true, force: true });
  }
}

if (process.argv[1] === fileURLToPath(import.meta.url)) {
  await writeFile(verusGateBody, await emittedVerusGateBody());
  console.log(`Wrote ${fileURLToPath(verusGateBody)}.`);
}
