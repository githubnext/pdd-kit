import assert from "node:assert/strict";
import { existsSync } from "node:fs";
import { join } from "node:path";
import { test } from "node:test";

import { Node, ts, type Project } from "ts-morph";

import { guardRule, hit, plantedProject, plantedViolation, repositoryRoot, type GuardRule, type Hit } from "./support/guard.ts";

/** The one module that starts programs, in this repository's layout: everything else starts one through its functions. */
const door = existsSync(join(repositoryRoot, "packages", "core", "src")) ? "packages/core/src/program-launch.ts" : "src/program-launch.ts";
const childProcess = ["child_process", "node:child_process"];
/** A file in the door's folder, as a planted file that imports the door's types sits. */
const beside = (name: string) => door.replace(/[^/]+$/, name);
const starters = new Set(["spawn", "spawnSync", "execFile", "execFileSync", "exec", "execSync", "fork"]);
const shellAlways = new Set(["exec", "execSync"]);

/** A use of one of child_process's functions that start a program, and the call it makes when it is one. */
type Start = { node: Node; name: string; call?: Node };

const isChildProcess = (specifier: string) => childProcess.includes(specifier);
const isRequireOfChildProcess = (node: Node) => Node.isCallExpression(node) && node.getExpression().getText() === "require"
  && Node.isStringLiteral(node.getArguments()[0]) && isChildProcess((node.getArguments()[0] as Node & { getLiteralValue(): string }).getLiteralValue());
const calledBy = (node: Node) => {
  const parent = node.getParent();
  return parent && Node.isCallExpression(parent) && parent.getExpression() === node ? parent : undefined;
};

/**
 * Every use outside the door of a child_process function that starts a program, however it was reached: a named or
 * aliased import, a namespace or default import, `require` bound, destructured or called on at once, or a dynamic
 * `import()` of the module, which counts as a use wherever it is. Calls count, and so does handing the function on,
 * as `promisify(execFile)` does. Atomic's `exec` counts too, unless it is given a ResolvedProgram: given a name, it
 * looks the program up as a bare-name start does.
 */
function starts(project: Project): Start[] {
  const found: Start[] = [];
  for (const file of project.getSourceFiles()) {
    const inFile = found.length;
    const direct = new Map<ts.Symbol, string>();
    const namespaces = new Set<ts.Symbol>();
    const symbolOf = (node: Node) => node.getSymbol()?.compilerSymbol;
    for (const declaration of file.getImportDeclarations()) {
      if (!isChildProcess(declaration.getModuleSpecifierValue()) || declaration.isTypeOnly()) continue;
      for (const named of declaration.getNamedImports()) {
        const symbol = symbolOf(named.getAliasNode() ?? named.getNameNode());
        if (!named.isTypeOnly() && starters.has(named.getName()) && symbol) direct.set(symbol, named.getName());
      }
      for (const whole of [declaration.getNamespaceImport(), declaration.getDefaultImport()]) {
        const symbol = whole && symbolOf(whole);
        if (symbol) namespaces.add(symbol);
      }
    }
    file.forEachDescendant(node => {
      const callee = Node.isCallExpression(node) ? node.getExpression() : undefined;
      if (callee && Node.isPropertyAccessExpression(callee) && callee.getName() === "exec" && callee.getExpression().getType().getSymbol()?.getName() === "ExtensionAPI"
        && (node as Node & { getArguments(): Node[] }).getArguments()[0]?.getType().getAliasSymbol()?.getName() !== "ResolvedProgram") {
        found.push({ node, name: "ExtensionAPI.exec", call: node });
      }
      if (Node.isCallExpression(node) && node.getExpression().getKind() === ts.SyntaxKind.ImportKeyword) {
        const [first] = node.getArguments();
        if (first && Node.isStringLiteral(first) && isChildProcess(first.getLiteralValue())) found.push({ node, name: "import()" });
      }
      if (!isRequireOfChildProcess(node)) return;
      const parent = node.getParent();
      if (parent && Node.isVariableDeclaration(parent)) {
        const name = parent.getNameNode();
        if (Node.isIdentifier(name)) {
          const symbol = symbolOf(name);
          if (symbol) namespaces.add(symbol);
        } else if (Node.isObjectBindingPattern(name)) {
          for (const element of name.getElements()) {
            const imported = element.getPropertyNameNode()?.getText() ?? element.getName();
            const symbol = symbolOf(element.getNameNode());
            if (starters.has(imported) && symbol) direct.set(symbol, imported);
          }
        }
      } else if (parent && Node.isPropertyAccessExpression(parent) && starters.has(parent.getName())) {
        found.push({ node: parent, name: parent.getName(), call: calledBy(parent) });
      }
    });
    for (const identifier of file.getDescendantsOfKind(ts.SyntaxKind.Identifier)) {
      const parent = identifier.getParent();
      if (!parent || Node.isImportSpecifier(parent) || Node.isNamespaceImport(parent) || Node.isImportClause(parent) || Node.isBindingElement(parent) || Node.isVariableDeclaration(parent)) continue;
      if (Node.isPropertyAccessExpression(parent) && parent.getNameNode() === identifier) continue;
      const symbol = symbolOf(identifier);
      if (!symbol) continue;
      const name = direct.get(symbol);
      if (name !== undefined) found.push({ node: identifier, name, call: calledBy(identifier) });
      else if (namespaces.has(symbol) && Node.isPropertyAccessExpression(parent) && parent.getExpression() === identifier) {
        if (starters.has(parent.getName())) found.push({ node: parent, name: parent.getName(), call: calledBy(parent) });
      } else if (namespaces.has(symbol) && !Node.isQualifiedName(parent) && !Node.isTypeQuery(parent)) {
        found.push({ node: identifier, name: "child_process" });
      }
    }
    found.splice(inFile, found.length - inFile, ...found.slice(inFile).sort((a, b) => a.node.getStart() - b.node.getStart()));
  }
  return found.filter(start => hit(start.node).file !== door);
}

/** PL-1: only the door starts programs, so every program is named by an absolute path from PATH's absolute folders or an install. */
const doorOnly: GuardRule = {
  id: "PL-1",
  why: `only ${door} starts a program, so none is ever found by name in the folder pdd-kit works in`,
  fix: `start it through ${door}: resolveProgram(name, env) for a program on PATH (absolute folders only), programAt(path) for an installed one, thisNode for Node, then spawnProgram, spawnProgramSync, execProgram or execProgramSync; Atomic's exec only with a program resolveProgram gave`,
  find: project => starts(project).map(start => hit(start.call ?? start.node, start.name)),
};

/** The `shell` options in `file` that aren't `false`, written in an object anywhere in it, as one handed to a start may be built first. */
const shellOptions = (file: Node) => file.getDescendants().filter(property => (Node.isPropertyAssignment(property) || Node.isShorthandPropertyAssignment(property))
  && property.getName() === "shell" && !(Node.isPropertyAssignment(property) && property.getInitializer()?.getKind() === ts.SyntaxKind.FalseKeyword));

/** PL-2: no program starts through a shell, which would look every word of its command up again, by name. */
const noShell: GuardRule = {
  id: "PL-2",
  why: "no program pdd-kit starts goes through a shell: exec, execSync and a shell option hand the command to a shell that finds programs by name",
  fix: `start the program itself through ${door}, with its arguments as a list; a .cmd or .bat file runs through cmd.exe there, with every word checked`,
  find: project => {
    const found = starts(project);
    const files = new Set(found.map(start => start.node.getSourceFile()));
    return [
      ...found.filter(start => start.call !== undefined && shellAlways.has(start.name)).map(start => hit(start.call!, `${start.name} always runs a shell`)),
      ...[...files].flatMap(file => shellOptions(file).map(option => hit(option, "a shell option"))),
    ];
  },
};

const allowlist = new URL("./program-lookup.allow.json", import.meta.url);
guardRule(doorOnly, allowlist);
guardRule(noShell, allowlist);

test("PL-1 finds every way of reaching child_process's starters outside the door, and nothing else", () => {
  const hits: Hit[] = plantedViolation(doorOnly, {
    "src/named.ts": 'import { execFile, spawn as start, type ChildProcess } from "node:child_process";\nimport { promisify } from "node:util";\nexport const run = () => start("git", []);\nexport const later = promisify(execFile);\nexport type Kept = ChildProcess;\n',
    "src/namespace.ts": 'import * as cp from "child_process";\nimport other from "node:child_process";\nexport const a = () => cp.execFileSync("git");\nexport const b = () => other.fork("x.js");\nexport type C = cp.ChildProcess;\n',
    "scripts/required.mjs": 'const cp = require("node:child_process");\nconst { spawnSync: run } = require("child_process");\nexport const a = () => cp.spawn("tar");\nexport const b = () => run("git");\nexport const c = () => require("child_process").execSync("ls");\n',
    "src/dynamic.ts": 'export const load = () => import("node:child_process");\n',
    [beside("extension.ts")]: 'import type { ResolvedProgram } from "./program-launch.ts";\ninterface ExtensionAPI { exec(command: string, args: string[]): Promise<number> }\nexport const open = (pi: ExtensionAPI, url: string) => pi.exec("xdg-open", [url]);\nexport const parse = (text: string) => /x/.exec(text);\nexport const resolved = (pi: ExtensionAPI, opener: ResolvedProgram, url: string) => pi.exec(opener, [url]);\n',
    [door]: 'import { spawn } from "node:child_process";\nexport type ResolvedProgram = string & { readonly resolved: true };\nexport const spawnProgram = () => spawn("/bin/true", []);\n',
    "src/clean.ts": 'import type { ChildProcess } from "node:child_process";\nconst spawn = (name: string) => name;\nexport const a = (child: ChildProcess) => [spawn("x"), child.pid, { exec: 1 }.exec];\n',
  }, 9);
  assert.deepEqual(hits.map(found => `${found.file}:${found.line} ${found.detail}`).sort(), [
    "src/named.ts:3 spawn",
    "src/named.ts:4 execFile",
    "src/namespace.ts:3 execFileSync",
    "src/namespace.ts:4 fork",
    "scripts/required.mjs:3 spawn",
    "scripts/required.mjs:4 spawnSync",
    "scripts/required.mjs:5 execSync",
    "src/dynamic.ts:1 import()",
    `${beside("extension.ts")}:3 ExtensionAPI.exec`,
  ].sort());
});

test("PL-2 finds exec, execSync and a shell option that isn't false, outside the door, even one built before the start", () => {
  const hits = plantedViolation(noShell, {
    "scripts/build.mjs": 'import { exec, execSync, spawn, spawnSync } from "node:child_process";\nconst windows = process.platform === "win32";\nexec("npm run build");\nexecSync("ls");\nspawn("npm.cmd", [], { shell: windows });\nconst shell = true;\nspawnSync("npm", [], { shell });\nspawnSync("git", [], { shell: false });\nconst base = { cwd: "." };\nspawn("npm.cmd", { ...base, shell: true });\n',
  }, 5);
  assert.deepEqual(hits.map(found => found.line).sort((a, b) => a - b), [3, 4, 5, 7, 10]);
  assert.deepEqual(noShell.find(plantedProject({ "src/a.ts": "export const options = { shell: true };\n" })), [], "a shell option that starts nothing isn't one");
});
