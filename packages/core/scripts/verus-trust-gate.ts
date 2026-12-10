import { execFile } from "node:child_process";
import { createRequire } from "node:module";
import { mkdtemp, readdir, readFile, rm, writeFile } from "node:fs/promises";
import { tmpdir } from "node:os";
import { dirname, join, posix } from "node:path";
import { fileURLToPath } from "node:url";
import { promisify } from "node:util";

import { ts } from "ts-morph";

import { verusGateBody } from "../src/backends/trust-kit/file.ts";
import { pathFrom } from "../src/workflows/lib/repository-paths.ts";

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
 *
 * The modules are joined into one scope, so each is read with TypeScript's parser and joined only in the forms that scope
 * carries exactly: imports of Node's own modules by name, which become the gate's imports; plain named imports of
 * another module listed before it, which are dropped; and declarations, from which only the `export` keyword is cut.
 * Anything else stops the join, as does a name two modules bind, or a declaration named like one of Node's globals
 * that another module names.
 */
export function joinEmitted(emitted: ReadonlyMap<string, string>, modules: readonly string[] = verusGateModules): string {
  const expected = modules.map(name => `${name}.js`);
  const extra = [...emitted.keys()].filter(name => !expected.includes(name));
  const missing = expected.filter(name => !emitted.has(name));
  if (extra.length || missing.length) throw new Error(`the compiler emitted ${[...emitted.keys()].sort().join(", ")}, and the Verus gate is made of ${expected.join(", ")}${extra.length ? `: add ${extra.join(", ")} to verusGateModules in the order of its imports` : ""}${missing.length ? `: ${missing.join(", ")} wasn't emitted` : ""}`);
  const sources = new Map(expected.map(file => [file, ts.createSourceFile(file, emitted.get(file)!.replace(/\r\n/g, "\n"), ts.ScriptTarget.ES2022, true, ts.ScriptKind.JS)]));
  const refuse = (file: string, node: ts.Node, why: string): never => {
    throw new Error(`${file} ${why}, which trust-gate.mjs can't carry: ${node.getText().split("\n")[0]}`);
  };
  const refuseImport = (file: string, node: ts.Node, why: string): never => {
    throw new Error(`${file} imports something trust-gate.mjs can't carry: ${node.getText().split("\n")[0]} (${why})`);
  };

  // Every name a module's scope binds, by a top-level declaration (destructuring included) or by an import of a Node
  // module, is bound once in the whole gate. A `var` outside a function binds in the module's scope from wherever it
  // is written, so one inside top-level control flow is refused rather than counted.
  const declaredBy = new Map<string, string>();
  const nodeImports = new Map<string, string>();
  const bound = (binding: string, file: string, what: string) => {
    const other = declaredBy.get(binding) ?? nodeImports.get(binding);
    if (other !== undefined && other !== what) throw new Error(`${file} binds ${binding}, which ${other} binds too, and the gate's one scope can't hold both`);
  };
  for (const [file, source] of sources) {
    const declare = (binding: ts.BindingName): void => {
      if (ts.isIdentifier(binding)) {
        bound(binding.text, file, file);
        if (declaredBy.has(binding.text)) throw new Error(`${file} declares ${binding.text} twice`);
        declaredBy.set(binding.text, file);
      } else for (const element of binding.elements) if (!ts.isOmittedExpression(element)) declare(element.name);
    };
    const nestedVar = (node: ts.Node): void => {
      if (ts.isFunctionLike(node) || ts.isClassStaticBlockDeclaration(node)) return;
      if (ts.isVariableDeclarationList(node) && !(node.flags & ts.NodeFlags.BlockScoped)) refuse(file, node, "declares a var inside top-level control flow");
      ts.forEachChild(node, nestedVar);
    };
    for (const statement of source.statements) {
      if (ts.isVariableStatement(statement)) {
        for (const declaration of statement.declarationList.declarations) declare(declaration.name);
        for (const declaration of statement.declarationList.declarations) ts.forEachChild(declaration, nestedVar);
      } else if ((ts.isFunctionDeclaration(statement) || ts.isClassDeclaration(statement)) && statement.name) declare(statement.name);
      else if (ts.isImportDeclaration(statement)) {
        const from = (statement.moduleSpecifier as ts.StringLiteral).text;
        const named = statement.importClause?.namedBindings;
        if (!statement.importClause || statement.importClause.name || !named || !ts.isNamedImports(named)) refuseImport(file, statement, "only imports by name can join the gate's one scope");
        if (from.startsWith("node:")) {
          for (const element of (named as ts.NamedImports).elements) {
            const what = `${from}'s ${(element.propertyName ?? element.name).text}`;
            bound(element.name.text, file, what);
            nodeImports.set(element.name.text, what);
          }
        }
      } else if (ts.isExportDeclaration(statement) || ts.isExportAssignment(statement)) refuse(file, statement, "exports by a list, a default or a re-export");
      else nestedVar(statement);
    }
  }

  // Each module was compiled with Node's globals in reach. A declaration named like one of them, such as escape, would
  // hide that global from every other module in the one scope, so no other module may name it, unless it imports that
  // declaration by name.
  const names = (source: ts.SourceFile, name: string): boolean => {
    let found = false;
    const visit = (node: ts.Node): void => {
      if (found) return;
      if (ts.isIdentifier(node) && node.text === name) {
        const parent = node.parent;
        const key = (ts.isPropertyAccessExpression(parent) || ts.isPropertyAssignment(parent) || ts.isMethodDeclaration(parent) || ts.isPropertyDeclaration(parent)
          || ts.isGetAccessorDeclaration(parent) || ts.isSetAccessorDeclaration(parent)) && parent.name === node;
        const imported = ts.isImportSpecifier(parent);
        if (!key && !imported) found = true;
      }
      ts.forEachChild(node, visit);
    };
    visit(source);
    return found;
  };
  const importsFrom = (source: ts.SourceFile, file: string, name: string, supplier: string) => source.statements.some(statement =>
    ts.isImportDeclaration(statement) && /^\.\.?\//.test((statement.moduleSpecifier as ts.StringLiteral).text)
    && posix.normalize(posix.join(posix.dirname(file), (statement.moduleSpecifier as ts.StringLiteral).text)) === supplier
    && !!statement.importClause?.namedBindings && ts.isNamedImports(statement.importClause.namedBindings)
    && statement.importClause.namedBindings.elements.some(element => element.name.text === name));
  for (const [name, supplier] of declaredBy) {
    if (!(name in globalThis)) continue;
    for (const [file, source] of sources) {
      if (file !== supplier && names(source, name) && !importsFrom(source, file, name, supplier)) {
        throw new Error(`${supplier} declares ${name}, one of Node's globals, and ${file} names ${name} too: in the gate's one scope, the declaration would hide the global from it`);
      }
    }
  }

  const imports = new Map<string, Set<string>>();
  const bodies: string[] = [];
  for (const name of modules) {
    const file = `${name}.js`;
    const source = sources.get(file)!;
    const cuts: [number, number][] = [];
    for (const statement of source.statements) {
      if (ts.isImportDeclaration(statement)) {
        const from = (statement.moduleSpecifier as ts.StringLiteral).text;
        const elements = (statement.importClause!.namedBindings as ts.NamedImports).elements;
        if (/^node:[a-z_/]+$/.test(from)) for (const element of elements) imports.set(from, (imports.get(from) ?? new Set()).add(element.getText()));
        else {
          // A plain named import of names a module listed before this one declares, each by its own name: dropped, since
          // the gate's one scope already binds them. A renamed import would leave its name bound to nothing, or to another
          // module's declaration of it.
          const supplier = /^\.\.?\//.test(from) ? posix.normalize(posix.join(posix.dirname(file), from)) : undefined;
          const listed = supplier !== undefined && expected.indexOf(supplier) >= 0 && expected.indexOf(supplier) < expected.indexOf(file);
          if (!listed || elements.some(element => element.propertyName || declaredBy.get(element.name.text) !== supplier)) refuseImport(file, statement, "only names a module listed before it declares, each by its own name, can be dropped");
        }
        cuts.push([statement.getStart(), source.text[statement.getEnd()] === "\n" ? statement.getEnd() + 1 : statement.getEnd()]);
      } else if (ts.canHaveModifiers(statement)) {
        const modifiers = ts.getModifiers(statement) ?? [];
        if (modifiers.some(modifier => modifier.kind === ts.SyntaxKind.DefaultKeyword)) refuse(file, statement, "exports a default");
        const exported = modifiers.find(modifier => modifier.kind === ts.SyntaxKind.ExportKeyword);
        if (exported) cuts.push([exported.getStart(), exported.getEnd() + /^ */.exec(source.text.slice(exported.getEnd()))![0].length]);
      }
    }
    let text = source.text;
    for (const [start, end] of cuts.sort((a, b) => b[0] - a[0])) text = text.slice(0, start) + text.slice(end);
    bodies.push(`// ${posix.basename(name)}.ts\n${text.trim()}\n`);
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
    const key = (file: string) => posix.relative("backends/verus", pathFrom(out, file));
    return joinEmitted(new Map(await Promise.all(files.map(async file => [key(file), await readFile(file, "utf8")] as const))));
  } finally {
    await rm(out, { recursive: true, force: true });
  }
}

if (process.argv[1] === fileURLToPath(import.meta.url)) {
  await writeFile(verusGateBody, await emittedVerusGateBody());
  console.log(`Wrote ${fileURLToPath(verusGateBody)}.`);
}
