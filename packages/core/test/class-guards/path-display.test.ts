/**
 * Class guard: a message pdd-kit shows a person prints a path a project chose through printedPath, from its package's
 * printed-path.ts (packages/core/src/workflows/lib/printed-path.ts in core). A file's name may hold an ESC sequence or
 * another control a terminal acts on, and printedPath quotes such a name with each control escaped, so a name can't
 * drive the terminal that shows the message.
 */
import { test } from "node:test";

import { Node, type Project, type SourceFile } from "ts-morph";

import { callsTo, guardRule, hit, plantedViolation, type GuardRule, type Hit } from "./support/guard.ts";

/** node:path's functions that give a path. */
const pathFunctions = ["join", "resolve", "relative", "basename", "dirname", "normalize", "toNamespacedPath"];

/** pdd-kit's own functions that give a path, by the file that declares them. */
const pathDoors: Record<string, string[]> = {
  "workflows/lib/repository-paths.ts": ["repositoryPath", "pathFrom", "realPathAsStored"],
};

/** The functions that print a path for a person, by the file that declares them: each package's printed-path.ts. */
const printers: Record<string, string[]> = {
  "printed-path.ts": ["printedPath"],
  "workflows/lib/repository-paths.ts": ["shownPath"],
};

/** A name that holds a path: `path`, `file`, `folder`, `dir`, `root` or `cwd`, alone or ending a longer name, one or many. */
const pathName = /(?:Path|File|Folder|Dir|Directory|Root|Cwd)s?$|^(?:path|file|folder|dir|directory|root|cwd)s?$/;

/** The names of lists that hold what a person reads: an account's lines and problems, a run's notes and messages. */
const messageList = /^(?:lines|problems|notes|messages|warnings|errors|refusals|reasons|failures|said|shown|unread|stale|changed|missing|refused|why)$/i;

/** The properties that hold what a person reads: an error, a problem, a refusal and why. */
const messageProperty = /^(?:error|problem|refused|refusal|reason|why|message|note|detail|summary|text|warning)$/;

/** The calls that show a person their argument: the console, the process's own output streams. */
const shownCall = /^(?:console\.(?:log|info|warn|error|debug)|process\.(?:stdout|stderr)\.write|(?:stdout|stderr)\.write)$/;

/** The functions and methods whose argument is a message: a warning, a notice, a refusal, a failure. */
const messageFunction = /^(?:warn|notify|say|print|refuse|fail)$/;

/** Whether the declarations of the name `node` calls sit in a file whose path ends with one of `files`' keys, under its names. */
function callsDeclared(node: Node, files: Record<string, string[]>): boolean {
  if (!Node.isCallExpression(node)) return false;
  const callee = node.getExpression();
  const name = Node.isPropertyAccessExpression(callee) ? callee.getNameNode() : callee;
  const symbol = name.getSymbol();
  const target = symbol?.isAlias() ? symbol.getAliasedSymbol() : symbol;
  if (target === undefined) return false;
  return target.getDeclarations().some(declaration => {
    const path = declaration.getSourceFile().getFilePath();
    return Object.entries(files).some(([file, names]) => path.endsWith(`/${file}`) && names.includes(target.getName()));
  });
}

/**
 * Whether the type of `node` is a string a run computes: `string`, or a path branded by its identity (a real, repository
 * or written path), maybe undefined; never only literals pdd-kit wrote, nor a string branded as something else, such as a
 * Rust item's path.
 */
function computedString(node: Node): boolean {
  const type = node.getType();
  const parts = type.isUnion() ? type.getUnionTypes() : [type];
  const string = (part: typeof type) => part.isString() || part.isIntersection() && part.getIntersectionTypes().some(member => member.isString()) && part.getProperty("pathIdentity") !== undefined;
  return parts.some(string) && parts.every(part => string(part) || part.isStringLiteral() || part.isUndefined());
}

/** Whether `node` gives a path: a call that makes one, a path's names joined with `/`, or a string named for a path. */
function pathValue(node: Node, pathCalls: ReadonlySet<Node>): boolean {
  if (Node.isParenthesizedExpression(node) || Node.isNonNullExpression(node) || Node.isAsExpression(node)) return pathValue(node.getExpression(), pathCalls);
  if (Node.isCallExpression(node)) {
    if (pathCalls.has(node) || callsDeclared(node, pathDoors)) return true;
    // `relative(…).split(sep).join("/")`: a path, its names joined with `/`.
    const callee = node.getExpression();
    if (Node.isPropertyAccessExpression(callee) && callee.getName() === "join") {
      const split = callee.getExpression();
      if (Node.isCallExpression(split)) {
        const splitCallee = split.getExpression();
        if (Node.isPropertyAccessExpression(splitCallee) && splitCallee.getName() === "split") return pathValue(splitCallee.getExpression(), pathCalls);
      }
    }
    return false;
  }
  if (Node.isIdentifier(node)) return pathName.test(node.getText()) && computedString(node);
  if (Node.isPropertyAccessExpression(node)) return pathName.test(node.getName()) && computedString(node);
  return false;
}

/** The last name of a list a value is pushed onto: `lines` in `lines.push(…)` and in `account.lines.push(…)`. */
const listName = (node: Node) => Node.isPropertyAccessExpression(node) ? node.getName() : node.getText();

/** An account's line starts with its tag in capitals, such as `UNREAD`, `REFUTE FORM` or `DRIFT`. */
const accountTag = /^[A-Z][A-Z-]{2,}(?: [A-Z][A-Z-]+)*(?: |$)/;

/**
 * Whether a template is a message a person reads: an account's line, by its tag, or by where it ends up, through any
 * parentheses, condition or concatenation.
 */
function message(template: Node): boolean {
  if (Node.isTemplateExpression(template) && accountTag.test(template.getHead().getLiteralText())) return true;
  let at: Node = template;
  let parent = at.getParent();
  while (parent !== undefined && (Node.isParenthesizedExpression(parent) || Node.isConditionalExpression(parent) || Node.isBinaryExpression(parent) && parent.getOperatorToken().getText() === "+" || Node.isTemplateSpan(parent) || Node.isTemplateExpression(parent))) {
    at = parent;
    parent = at.getParent();
  }
  if (parent === undefined) return false;
  if (Node.isThrowStatement(parent)) return true;
  if (Node.isNewExpression(parent)) return /(?:Error|Stop)$/.test(parent.getExpression().getText());
  if (Node.isCallExpression(parent)) {
    const callee = parent.getExpression();
    if (shownCall.test(callee.getText())) return true;
    if (Node.isPropertyAccessExpression(callee) && callee.getName() === "push") return messageList.test(listName(callee.getExpression()));
    if (Node.isPropertyAccessExpression(callee)) return messageFunction.test(callee.getName());
    return Node.isIdentifier(callee) && messageFunction.test(callee.getText());
  }
  return Node.isPropertyAssignment(parent) && messageProperty.test(parent.getName());
}

/** PI-5's hits in `file`: each path a message interpolates, not through printedPath or shownPath. */
function unprinted(file: SourceFile, pathCalls: ReadonlySet<Node>): Hit[] {
  const hits: Hit[] = [];
  for (const template of file.getDescendants().filter(Node.isTemplateExpression)) {
    if (!message(template)) continue;
    for (const span of template.getTemplateSpans()) {
      const value = span.getExpression();
      if (callsDeclared(value, printers)) continue;
      if (pathValue(value, pathCalls)) hits.push(hit(value));
    }
  }
  return hits;
}

const pathDisplay: GuardRule = {
  id: "PI-5",
  why: "a message pdd-kit shows a person prints a path a project chose through printedPath, so a name can't drive the terminal",
  fix: "interpolate printedPath(path) (packages/core/src/workflows/lib/printed-path.ts), or shownPath(root, path) for a path an account names from the repository",
  find: (project: Project) => {
    const pathCalls = new Set<Node>([...callsTo(project, ["path", "node:path"], pathFunctions), ...callsTo(project, ["url", "node:url"], ["fileURLToPath"])]);
    return project.getSourceFiles().flatMap(file => unprinted(file, pathCalls));
  },
};

guardRule(pathDisplay, new URL("./path-display.allow.json", import.meta.url));

test("PI-5 finds a path a message prints raw, and not one printedPath or shownPath prints, a constant, or a path a run builds", () => {
  plantedViolation(pathDisplay, {
    "src/workflows/lib/printed-path.ts": "export function printedPath(path: string): string { return path; }\n",
    "src/workflows/lib/repository-paths.ts": "export function repositoryPath(root: string, path: string): string | undefined { return path; }\nexport const shownPath = (root: string, path: string) => path;\n",
    "src/messages.ts": [
      'import { join, relative, sep } from "node:path";',
      'import * as path from "node:path";',
      'import { printedPath } from "./workflows/lib/printed-path.ts";',
      'import { repositoryPath, shownPath } from "./workflows/lib/repository-paths.ts";',
      "const gateFolder = \".github/pdd-kit\";",
      "export function report(root: string, file: string, lines: string[], problems: string[], source: { path: string }) {",
      // Seven hits: an error, a console line, two lines pushed onto lists a person reads, a refusal's and an error's property, and an account line found by its tag.
      "  if (!file) throw new Error(`can't read ${file}`);",
      "  console.error(`wrote ${join(root, file)}`);",
      "  lines.push(`UNREAD     ${source.path}: no record`);",
      "  problems.push(`DRIFT ${relative(root, file).split(sep).join(\"/\")} changed`);",
      "  const refusal = { why: `outside ${path.resolve(root)}` };",
      "  const repo = { error: `not in ${repositoryPath(root, file)}` };",
      // None: through printedPath or shownPath, a constant, a path built for a tool, a list no person reads.
      "  lines.push(`UNREAD     ${printedPath(source.path)}: no record`);",
      "  lines.push(`PROVED     ${shownPath(root, file)}`);",
      "  lines.push(`see ${gateFolder} for the gate`);",
      "  const target = `${root}/target`;",
      "  const argv: string[] = [];",
      "  argv.push(`--out ${file}`);",
      "  const unsupported = lines.map(line => `REFUTE FORM ${source.path} ${line}`);",
      "  return [refusal, repo, target, unsupported];",
      "}",
    ].join("\n"),
  }, 7);
});
