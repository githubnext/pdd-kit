/**
 * The shared helper for class guards: tests that keep a whole class of bug out of pdd-kit's shipped code by making one
 * module the only way to do a risky thing, and failing CI on any other call site. Each class keeps one guard file,
 * `<class>.test.ts`, and its allowlist, `<class>.allow.json`, in this folder. This file is the same in
 * msr-central/pdd-kit (tests/class-guards/support) and githubnext/pdd-kit (packages/core/test/class-guards/support).
 *
 * A rule finds hits in the shipped sources with ts-morph, whose type checker it may use. A hit the allowlist doesn't hold
 * fails, and so does an allowlist entry that allows more hits than remain, so the allowlist can only shrink.
 */
import assert from "node:assert/strict";
import { existsSync, readFileSync } from "node:fs";
import { dirname, join, relative, resolve, sep } from "node:path";
import { test } from "node:test";
import { fileURLToPath } from "node:url";

import { Node, Project, ts, type CompilerOptions, type SourceFile } from "ts-morph";

/** One place a rule found: its file from the repository's root with `/`, the declaration it sits in, its line, its code. */
export type Hit = { file: string; symbol: string; line: number; text: string; detail?: string };

/** A class rule: its id (such as `PL-1`), why the class matters, how to fix a hit, and how to find hits. */
export type GuardRule = { id: string; why: string; fix: string; find: (project: Project) => Hit[] };

/** An allowlist entry: `count` hits of `rule` that `symbol` in `file` may keep for now, and why. */
export type AllowEntry = { rule: string; file: string; symbol: string; count: number; reason: string };

/** The repository's root: the nearest folder above this file that holds `.git`, a folder or, in a worktree, a file. */
export const repositoryRoot = (() => {
  for (let folder = dirname(fileURLToPath(import.meta.url)); ; folder = dirname(folder)) {
    if (existsSync(join(folder, ".git"))) return folder;
    if (dirname(folder) === folder) throw new Error("class guards run inside a git checkout of pdd-kit");
  }
})();

/** githubnext/pdd-kit keeps its packages under packages/; msr-central/pdd-kit is one package at its root. */
const monorepo = existsSync(join(repositoryRoot, "packages", "core", "src"));

/** The shipped sources each repository's guards read. Tests, declarations and generated files are left out below. */
const shippedPatterns = monorepo
  ? ["packages/*/src/**/*.{ts,mts,mjs}", "packages/*/bin/**/*.{mjs,js}", "packages/*/scripts/**/*.{ts,mjs}", "apps/*/.plugin-root/scripts/**/*.mjs", "scripts/**/*.{ts,mjs}"]
  : ["src/**/*.{ts,mts,mjs}", "bin/**/*.mjs", "scripts/**/*.{ts,mjs}"];

/** Files generated from other sources, which their sources' guards already cover. */
const generated = new Set([
  "src/backends/trust-kit/body.mjs",
  "src/backends/verus/trust-gate-body.mjs",
  "packages/core/src/backends/trust-kit/body.mjs",
  "packages/core/src/backends/verus/trust-gate-body.mjs",
]);

const leftOut = (file: string) =>
  generated.has(file) || file.includes("/node_modules/") || file.startsWith(".github/") || /\.test\.ts$/.test(file) || /\.d\.m?ts$/.test(file);

/** The compiler options the guards read with: the repository's tsconfig, with JavaScript read too and nothing emitted. */
const compilerOptions: CompilerOptions = { allowJs: true, checkJs: false, noEmit: true };

/** Where each project's files are named from, so a hit names its file the same way in a real or an in-memory project. */
const roots = new WeakMap<Project, string>();

let shipped: Project | undefined;

/** A ts-morph Project, type checker included, over the shipped sources; built once per test process. */
export function sourceProject(): Project {
  if (shipped) return shipped;
  const project = new Project({ tsConfigFilePath: join(repositoryRoot, "tsconfig.json"), skipAddingFilesFromTsConfig: true, compilerOptions });
  for (const pattern of shippedPatterns) project.addSourceFilesAtPaths(join(repositoryRoot, pattern));
  for (const file of project.getSourceFiles()) if (leftOut(repositoryPath(project, file))) project.removeSourceFile(file);
  roots.set(project, repositoryRoot);
  return (shipped = project);
}

function repositoryPath(project: Project, file: SourceFile): string {
  return relative(roots.get(project) ?? repositoryRoot, file.getFilePath()).split(sep).join("/");
}

/** The declaration `node` sits in, outermost first and joined by `.`, such as `runGit` or `Planner.attach`; `<module>` at top level. */
export function enclosingSymbol(node: Node): string {
  const names: string[] = [];
  for (let at: Node | undefined = node.getParent(); at; at = at.getParent()) {
    const name = declaredName(at);
    if (name) names.unshift(name);
  }
  return names.length ? names.join(".") : "<module>";
}

function declaredName(node: Node): string | undefined {
  if (Node.isFunctionDeclaration(node) || Node.isClassDeclaration(node) || Node.isMethodDeclaration(node) || Node.isGetAccessorDeclaration(node) || Node.isSetAccessorDeclaration(node)) return node.getName();
  if (Node.isConstructorDeclaration(node)) return "constructor";
  if ((Node.isVariableDeclaration(node) || Node.isPropertyAssignment(node) || Node.isPropertyDeclaration(node)) && isFunctionLike(node.getInitializer())) return node.getName();
  return undefined;
}

const isFunctionLike = (node: Node | undefined) => !!node && (Node.isArrowFunction(node) || Node.isFunctionExpression(node) || Node.isClassExpression(node));

/** A hit at `node`, with its code on one line and cut to 160 characters. */
export function hit(node: Node, detail?: string): Hit {
  const text = node.getText().replace(/\s+/g, " ").trim();
  return {
    file: repositoryPath(node.getSourceFile().getProject(), node.getSourceFile()),
    symbol: enclosingSymbol(node),
    line: node.getStartLineNumber(),
    text: text.length > 160 ? `${text.slice(0, 159)}…` : text,
    ...detail === undefined ? {} : { detail },
  };
}

/**
 * The calls in `project` to functions exported by any of `modules` under any of `names`, however they were imported:
 * `import { spawn } from …`, `import { spawn as run } from …`, `import * as cp from …` then `cp.spawn(…)`, a default
 * import then `cp.spawn(…)`, or, in a JavaScript file, `require(…)` bound to a name, destructured, or called on at once.
 */
export function callsTo(project: Project, modules: readonly string[], names: readonly string[]): Node[] {
  const found: Node[] = [];
  const wanted = new Set(names);
  for (const file of project.getSourceFiles()) {
    const direct = new Map<string, string>();
    const namespaces = new Set<string>();
    for (const declaration of file.getImportDeclarations()) {
      if (!modules.includes(declaration.getModuleSpecifierValue())) continue;
      for (const named of declaration.getNamedImports()) direct.set(named.getAliasNode()?.getText() ?? named.getName(), named.getName());
      const namespace = declaration.getNamespaceImport() ?? declaration.getDefaultImport();
      if (namespace) namespaces.add(namespace.getText());
    }
    for (const variable of file.getDescendantsOfKind(ts.SyntaxKind.VariableDeclaration)) {
      const initializer = variable.getInitializer();
      if (!initializer || !isRequireOf(initializer, modules)) continue;
      const name = variable.getNameNode();
      if (Node.isIdentifier(name)) namespaces.add(name.getText());
      else if (Node.isObjectBindingPattern(name)) {
        for (const element of name.getElements()) direct.set(element.getName(), element.getPropertyNameNode()?.getText() ?? element.getName());
      }
    }
    file.forEachDescendant(node => {
      if (!Node.isCallExpression(node)) return;
      const callee = node.getExpression();
      if (Node.isIdentifier(callee) && wanted.has(direct.get(callee.getText()) ?? "")) found.push(node);
      else if (Node.isPropertyAccessExpression(callee) && wanted.has(callee.getName())) {
        const target = callee.getExpression();
        if (Node.isIdentifier(target) && namespaces.has(target.getText())) found.push(node);
        else if (Node.isCallExpression(target) && isRequireOf(target, modules)) found.push(node);
      }
    });
  }
  return found;
}

const isRequireOf = (call: Node, modules: readonly string[]) => {
  if (!Node.isCallExpression(call) || call.getExpression().getText() !== "require") return false;
  const [first] = call.getArguments();
  return !!first && Node.isStringLiteral(first) && modules.includes(first.getLiteralValue());
};

/** The entries for `rule` in the allowlist at `allowlist`, checked for shape: none when the file doesn't exist. */
export function readAllowlist(rule: string, allowlist: URL): AllowEntry[] {
  if (!existsSync(allowlist)) return [];
  const entries: unknown = JSON.parse(readFileSync(allowlist, "utf8"));
  assert.ok(Array.isArray(entries), `${fileURLToPath(allowlist)} holds a JSON array of { rule, file, symbol, count, reason }`);
  for (const entry of entries as AllowEntry[]) {
    const where = `${fileURLToPath(allowlist)}: ${JSON.stringify(entry)}`;
    assert.ok(typeof entry.rule === "string" && typeof entry.file === "string" && typeof entry.symbol === "string", `${where} names its rule, file and symbol`);
    assert.ok(Number.isInteger(entry.count) && entry.count >= 1, `${where} allows a whole number of hits from 1`);
    assert.ok(typeof entry.reason === "string" && entry.reason.trim().length > 0, `${where} says why`);
  }
  return (entries as AllowEntry[]).filter(entry => entry.rule === rule);
}

/**
 * Compares a rule's hits with its allowlist entries. It reports each hit in a file and symbol with no entry, or more hits
 * there than its entry allows (NEW), and each entry that allows more hits than remain (STALE), so the list only shrinks.
 */
export function checkAllowlist(rule: string, hits: readonly Hit[], allowlist: URL): { problems: string[]; allowed: number } {
  const entries = readAllowlist(rule, allowlist);
  const key = (file: string, symbol: string) => `${file}\u0000${symbol}`;
  const allowed = new Map<string, AllowEntry>();
  for (const entry of entries) {
    assert.ok(!allowed.has(key(entry.file, entry.symbol)), `${fileURLToPath(allowlist)} has two entries for ${rule} in ${entry.file} ${entry.symbol}`);
    allowed.set(key(entry.file, entry.symbol), entry);
  }
  const grouped = new Map<string, Hit[]>();
  for (const found of hits) grouped.set(key(found.file, found.symbol), [...grouped.get(key(found.file, found.symbol)) ?? [], found]);
  const problems: string[] = [];
  for (const [at, found] of [...grouped].sort(([a], [b]) => a.localeCompare(b))) {
    const count = allowed.get(at)?.count ?? 0;
    if (found.length > count) {
      for (const one of found.sort((a, b) => a.line - b.line).slice(count)) {
        problems.push(`NEW    ${rule}  ${one.file}:${one.line} in ${one.symbol}: ${one.text}${one.detail ? ` (${one.detail})` : ""}`);
      }
    }
  }
  for (const entry of entries) {
    const remaining = grouped.get(key(entry.file, entry.symbol))?.length ?? 0;
    if (remaining < entry.count) {
      problems.push(remaining === 0
        ? `STALE  ${rule}  ${entry.file} in ${entry.symbol}: no hit remains, so remove its entry`
        : `STALE  ${rule}  ${entry.file} in ${entry.symbol}: ${remaining} hit(s) remain where ${entry.count} are allowed, so lower its count to ${remaining}`);
    }
  }
  return { problems, allowed: entries.reduce((sum, entry) => sum + entry.count, 0) };
}

/** What a failing rule prints: the problems, why the rule exists, how to fix a hit, and how to allow one that truly can't. */
export function guardMessage(rule: Pick<GuardRule, "id" | "why" | "fix">, problems: readonly string[], allowlist: URL): string {
  return [
    `class guard ${rule.id}: ${rule.why}`,
    ...problems,
    `Fix: ${rule.fix}`,
    `Only a hit that truly can't follow the rule may be allowed, in ${relative(repositoryRoot, fileURLToPath(allowlist)).split(sep).join("/")}, as`,
    `{ "rule": "${rule.id}", "file": "<file>", "symbol": "<symbol>", "count": <hits>, "reason": "<why>" }. The list only shrinks.`,
  ].join("\n");
}

/** Registers a test that fails on any hit of `rule` in the shipped sources that `allowlist` doesn't hold, or on a stale entry. */
export function guardRule(rule: GuardRule, allowlist: URL): void {
  test(`class guard ${rule.id}: ${rule.why}`, t => {
    const hits = rule.find(sourceProject());
    const { problems, allowed } = checkAllowlist(rule.id, hits, allowlist);
    t.diagnostic(`${rule.id}: ${hits.length} hit(s) in the shipped sources, ${allowed} allowed`);
    assert.equal(problems.length, 0, guardMessage(rule, problems, allowlist));
  });
}

/** An in-memory project with the guards' compiler options, holding `files` (paths from the repository's root) and nothing else. */
export function plantedProject(files: Record<string, string>): Project {
  const root = resolve("/repository");
  const project = new Project({
    useInMemoryFileSystem: true,
    compilerOptions: {
      ...compilerOptions,
      strict: true,
      target: ts.ScriptTarget.ESNext,
      module: ts.ModuleKind.NodeNext,
      moduleResolution: ts.ModuleResolutionKind.NodeNext,
      allowImportingTsExtensions: true,
    },
  });
  for (const [file, text] of Object.entries(files)) project.createSourceFile(join(root, file), text);
  roots.set(project, root);
  return project;
}

/** Runs `rule` on `files` planted in an in-memory project and asserts it finds `expected` hits; returns them. */
export function plantedViolation(rule: GuardRule, files: Record<string, string>, expected: number): Hit[] {
  const hits = rule.find(plantedProject(files));
  assert.equal(hits.length, expected, `${rule.id} on the planted files found ${hits.length} hit(s), not ${expected}:\n${hits.map(found => `${found.file}:${found.line} ${found.text}`).join("\n")}`);
  return hits;
}
