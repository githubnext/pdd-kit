/**
 * Class guard: a trust account says `trust account: justified` only on positive evidence for every obligation, never
 * because it noticed nothing wrong. Every account records what it had to check and what the tools' output shows in a
 * ledger (packages/core/src/backends/trust-kit/ledger.ts), and the ledger's verdict, proved in ledger-rules.ts, makes
 * the last line. These rules keep that door the only one.
 */
import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
import { test } from "node:test";

import { Node, type CallExpression, type Project, type SourceFile, type Type } from "ts-morph";

import { guardRule, hit, plantedViolation, type GuardRule, type Hit } from "./support/guard.ts";

const allowlist = new URL("./trust-verdict.allow.json", import.meta.url);

const isLedgerDoor = (file: SourceFile) => file.getFilePath().endsWith("/backends/trust-kit/ledger.ts");
const isLedgerRules = (file: SourceFile) => file.getFilePath().endsWith("/backends/trust-kit/ledger-rules.ts");
/** Where trust accounts and the mutation scorer live: the backends, and the workflows' library. */
const inAccounts = (file: SourceFile) => /\/(?:backends|workflows\/lib)\//.test(file.getFilePath());
const isReader = (file: SourceFile) => /\/readers\/[^/]+$/.test(file.getFilePath());

/** The text of a string or template literal, `${…}` standing for each substitution; undefined for any other node. */
function literalText(node: Node): string | undefined {
  if (Node.isStringLiteral(node) || Node.isNoSubstitutionTemplateLiteral(node)) return node.getLiteralText();
  if (Node.isTemplateExpression(node)) return [node.getHead().compilerNode.text, ...node.getTemplateSpans().map(span => `\${…}${span.getLiteral().compilerNode.text}`)].join("");
  return undefined;
}

/** Whether `type` is, or is a union holding, the `Ledger` that ledger-rules.ts declares. */
function isLedgerType(type: Type): boolean {
  return [type, ...type.isUnion() ? type.getUnionTypes() : []].some(each => {
    const symbol = each.getSymbol() ?? each.getAliasSymbol();
    return symbol?.getName() === "Ledger" && symbol.getDeclarations().some(declaration => isLedgerRules(declaration.getSourceFile()));
  });
}

/** The names `file` gives the functions the ledger's door exports as `names`, by named import, aliased or not. */
function doorNames(file: SourceFile, names: readonly string[]): Set<string> {
  const local = new Set<string>();
  for (const declaration of file.getImportDeclarations()) {
    const target = declaration.getModuleSpecifierSourceFile();
    if (target === undefined || !isLedgerDoor(target)) continue;
    for (const named of declaration.getNamedImports()) if (names.includes(named.getName())) local.add(named.getAliasNode()?.getText() ?? named.getName());
  }
  return local;
}

/** The calls in `file` to the door's functions `names`. */
function doorCalls(file: SourceFile, names: readonly string[]): CallExpression[] {
  const local = doorNames(file, names);
  return file.getDescendants().filter((node): node is CallExpression => Node.isCallExpression(node) && Node.isIdentifier(node.getExpression()) && local.has(node.getExpression().getText()));
}

const verdictLine = /(?:^|\n)trust account\b/;

/** TV-1: the last line of an account is made only by the ledger's verdict. */
const verdictText: GuardRule = {
  id: "TV-1",
  why: "a trust account's last line, `trust account: …`, is made only by the ledger's verdict, which says justified only on evidence for every obligation",
  fix: "record the account's obligations, evidence and problems in a ledger (packages/core/src/backends/trust-kit/ledger.ts) and print the lines its verdict gives back",
  find: project => project.getSourceFiles().filter(file => !isLedgerDoor(file)).flatMap(file => file.getDescendants().filter(node => {
    const text = literalText(node);
    return text !== undefined && verdictLine.test(text);
  }).map(node => hit(node))),
};

const ledgerFields = new Set(["sources", "empty", "obligations", "evidence", "refusals", "unread", "incomplete"]);

/** TV-2: no account decides a verdict of its own, and a ledger is built and read only through the door. */
const verdictDoor: GuardRule = {
  id: "TV-2",
  why: "only the ledger's verdict decides an account, and a ledger is built and read only through packages/core/src/backends/trust-kit/ledger.ts, so no account counts its own problems into a verdict",
  fix: "call the door's functions (newLedger, source, obligation, evidence, refusal, unread, incomplete, nothingToCheck, verdict) instead of declaring a verdict or touching a ledger's fields",
  find: project => project.getSourceFiles().flatMap(file => {
    const found: Hit[] = [];
    for (const node of file.getDescendants()) {
      const named = Node.isFunctionDeclaration(node) || Node.isMethodDeclaration(node) || Node.isVariableDeclaration(node) || Node.isPropertyAssignment(node) ? node : undefined;
      const declared = Node.isVariableDeclaration(named) || Node.isPropertyAssignment(named) ? named.getInitializer() : named;
      if (named?.getName() === "verdict" && (Node.isFunctionDeclaration(declared) || Node.isMethodDeclaration(declared) || Node.isArrowFunction(declared) || Node.isFunctionExpression(declared))) {
        const name = named.getNameNode() ?? named;
        if (!isLedgerDoor(file)) {
          if (inAccounts(file)) found.push(hit(name, "a verdict of its own"));
        } else if (declared.getParameters().length !== 1 || !isLedgerType(declared.getParameters()[0]!.getType())) found.push(hit(name, "the door's verdict takes something other than one Ledger"));
      }
      if (isLedgerDoor(file) || isLedgerRules(file)) continue;
      if (Node.isCallExpression(node) && inAccounts(file) && Node.isIdentifier(node.getExpression())) {
        const called = node.getExpression().getSymbol();
        const target = called?.isAlias() ? called.getAliasedSymbol() : called;
        if (target?.getName() === "verdict" && !target.getDeclarations().some(declaration => isLedgerDoor(declaration.getSourceFile()))) found.push(hit(node, "a verdict other than the ledger's"));
      }
      if (Node.isPropertyAccessExpression(node) && ledgerFields.has(node.getName()) && isLedgerType(node.getExpression().getType())) found.push(hit(node, "a ledger's field outside the door"));
      if (Node.isObjectLiteralExpression(node)) {
        const contextual = node.getProject().getTypeChecker().getContextualType(node);
        if (contextual !== undefined && isLedgerType(contextual)) found.push(hit(node, "a ledger built outside the door"));
      }
    }
    return found;
  }),
};

/** Whether the `unread` of a reader's result, `binding` (the variable or the destructured `unread`), is looped over into the door's unread. */
function unreadReachesLedger(binding: Node, viaProperty: boolean, ledgerUnread: Set<string>): boolean {
  const symbol = binding.getSymbol()?.compilerSymbol;
  if (symbol === undefined) return false;
  const scope = binding.getFirstAncestor(node => Node.isFunctionLikeDeclaration(node) || Node.isSourceFile(node)) ?? binding.getSourceFile();
  return scope.getDescendants().some(node => {
    if (!Node.isForOfStatement(node)) return false;
    const loop = node.getExpression();
    const over = viaProperty ? Node.isPropertyAccessExpression(loop) && loop.getName() === "unread" && loop.getExpression().getSymbol()?.compilerSymbol === symbol : Node.isIdentifier(loop) && loop.getSymbol()?.compilerSymbol === symbol;
    return over && node.getStatement().getDescendants().some(inner => Node.isCallExpression(inner) && Node.isIdentifier(inner.getExpression()) && ledgerUnread.has(inner.getExpression().getText()));
  });
}

/** The calls in `file` to functions a readers/ module exports, by named import, that give back records and unread. */
function readerCalls(file: SourceFile): CallExpression[] {
  const local = new Set<string>();
  for (const declaration of file.getImportDeclarations()) {
    const target = declaration.getModuleSpecifierSourceFile();
    if (target === undefined || !isReader(target)) continue;
    for (const named of declaration.getNamedImports()) local.add(named.getAliasNode()?.getText() ?? named.getName());
  }
  return file.getDescendants().filter((node): node is CallExpression => Node.isCallExpression(node) && Node.isIdentifier(node.getExpression()) && local.has(node.getExpression().getText())
    && node.getReturnType().getProperty("unread") !== undefined);
}

/** TV-3: every record a tool-output reader couldn't read reaches the ledger as unread. */
const readerUnread: GuardRule = {
  id: "TV-3",
  why: "every record a tool-output reader (readers/) couldn't read reaches the ledger as unread, one line each, never dropped, counted or folded into another reason",
  fix: "bind the reader's result and loop over its unread into the door's unread: `for (const line of read.unread) lines.push(unread(ledger, line))`",
  find: project => project.getSourceFiles().filter(file => !isReader(file)).flatMap(file => {
    const ledgerUnread = doorNames(file, ["unread"]);
    return readerCalls(file).filter(call => {
      let result: Node = call;
      while (Node.isAwaitExpression(result.getParent()) || Node.isParenthesizedExpression(result.getParent())) result = result.getParentOrThrow();
      const declaration = result.getParent();
      if (!Node.isVariableDeclaration(declaration) || declaration.getInitializer() !== result) return true;
      const name = declaration.getNameNode();
      if (Node.isIdentifier(name)) return !unreadReachesLedger(name, true, ledgerUnread);
      if (Node.isObjectBindingPattern(name)) {
        const element = name.getElements().find(each => (each.getPropertyNameNode()?.getText() ?? each.getName()) === "unread");
        return element === undefined || !unreadReachesLedger(element.getNameNode(), false, ledgerUnread);
      }
      return true;
    }).map(call => hit(call, "its unread doesn't reach the ledger"));
  }),
};

/**
 * The obligation sources: the only functions that say what an account must check, or that it read every input and
 * found nothing to check. Each is a helper of its backend, with tests for each clause. A backend's move to the ledger
 * adds its own, as `{ file, symbol }`, the file from the repository's root.
 */
const obligationSources: readonly { file: string; symbol: string }[] = [];

/** TV-4: obligations are enumerated only by the named obligation sources. */
function obligationSource(sources: readonly { file: string; symbol: string }[]): GuardRule {
  return {
    id: "TV-4",
    why: "an account's obligations, and the word that there are none, come only from its backend's named obligation source, so no account can check less than its sources hold",
    fix: "enumerate the obligations in the backend's obligation source, listed in packages/core/test/class-guards/trust-verdict.test.ts, and call obligation and nothingToCheck only there",
    find: project => project.getSourceFiles().filter(file => !isLedgerDoor(file)).flatMap(file => doorCalls(file, ["obligation", "nothingToCheck"]).map(call => hit(call)))
      .filter(found => !sources.some(source => source.file === found.file && source.symbol === found.symbol)),
  };
}

guardRule(verdictText, allowlist);
guardRule(verdictDoor, allowlist);
guardRule(readerUnread, allowlist);
guardRule(obligationSource(obligationSources), allowlist);

/** The ledger's real door and rules, planted beside each rule's planted violations, where they must add no hit. */
const ledger = {
  "src/backends/trust-kit/ledger.ts": readFileSync(new URL("../../src/backends/trust-kit/ledger.ts", import.meta.url), "utf8"),
  "src/backends/trust-kit/ledger-rules.ts": readFileSync(new URL("../../src/backends/trust-kit/ledger-rules.ts", import.meta.url), "utf8"),
};

test("TV-1 finds every literal that makes a `trust account` line outside the door, and no mention of one inside a sentence", () => {
  plantedViolation(verdictText, {
    ...ledger,
    "src/backends/x/trust.ts": [
      "export const pass = () => \"trust account: justified\";",
      "export const fail = (n: number) => `trust account: ${n} problem(s)`;",
      "export const split = () => \"trust account\" + \": justified\";",
      "export const shown = (n: number) => `checked ${n}\\ntrust account: justified`;",
      "export const told = \"Trust gate passed (`trust account: justified`).\";",
    ].join("\n"),
  }, 4);
});

test("TV-2 finds a verdict of an account's own, a call to one, and a ledger built, written or read outside the door", () => {
  const hits = plantedViolation(verdictDoor, {
    ...ledger,
    "src/backends/x/trust.ts": [
      "import { newLedger, refusal, verdict as decideLedger } from \"../trust-kit/ledger.ts\";",
      "import type { Ledger } from \"../trust-kit/ledger-rules.ts\";",
      "export const verdict = (problems: number) => problems === 0;",
      "export const decide = (problems: number) => verdict(problems);",
      "export function account(): number {",
      "  const ledger = newLedger();",
      "  ledger.empty.push(\"a.ts\");",
      "  ledger.obligations.push({ kind: \"proof\", key: \"f\", source: \"a.ts\", where: \"a.ts:1\" });",
      "  const forged: Ledger = { sources: [\"a.ts\"], empty: [\"a.ts\"], obligations: [], evidence: [], refusals: [], unread: [], incomplete: [] };",
      "  const read = { unread: [\"a line\"] };",
      "  refusal(ledger, read.unread[0]!);",
      "  decideLedger(ledger);",
      "  return forged.evidence.length;",
      "}",
    ].join("\n"),
  }, 6);
  assert.deepEqual(hits.map(found => found.detail), ["a verdict of its own", "a verdict other than the ledger's", "a ledger's field outside the door", "a ledger's field outside the door", "a ledger built outside the door", "a ledger's field outside the door"]);
});

test("TV-3 finds a reader's result whose unread is dropped, counted or folded into a reason, and passes one looped into the ledger or a reader that gives back no unread", () => {
  plantedViolation(readerUnread, {
    ...ledger,
    "src/readers/depfile.ts": "export function readDepfile(text: string): { records: string[]; unread: string[] } {\n  return { records: text.split(\" \"), unread: [] };\n}\nexport const isRule = (line: string): boolean => line.endsWith(\":\");\n",
    "src/backends/x/trust.ts": [
      "import { newLedger, refusal, unread } from \"../trust-kit/ledger.ts\";",
      "import { isRule, readDepfile } from \"../../readers/depfile.ts\";",
      "export function account(text: string): string[] {",
      "  const ledger = newLedger();",
      "  const lines: string[] = [];",
      "  const read = readDepfile(text);",
      "  for (const line of read.unread) lines.push(unread(ledger, line));",
      "  const { unread: missed } = readDepfile(text);",
      "  for (const line of missed) lines.push(unread(ledger, line));",
      "  const { records } = readDepfile(text);",
      "  const folded = readDepfile(text);",
      "  if (folded.unread.length) lines.push(refusal(ledger, `DRIFT ${folded.unread.length} unread`));",
      "  lines.push(...readDepfile(text).records, ...records);",
      "  if (isRule(text)) lines.push(text);",
      "  return lines;",
      "}",
    ].join("\n"),
  }, 3);
});

test("TV-4 finds obligations enumerated, or none declared, outside the named obligation sources", () => {
  const files = {
    ...ledger,
    "src/backends/x/trust.ts": [
      "import { newLedger, nothingToCheck, obligation as owe } from \"../trust-kit/ledger.ts\";",
      "export function functionsToProve(names: string[]) {",
      "  const ledger = newLedger();",
      "  for (const name of names) owe(ledger, \"a.ts\", \"proof\", name, \"a.ts\");",
      "  if (!names.length) nothingToCheck(ledger, \"a.ts\");",
      "  return ledger;",
      "}",
      "export function account() {",
      "  const ledger = functionsToProve([\"f\"]);",
      "  owe(ledger, \"b.ts\", \"proof\", \"g\", \"b.ts\");",
      "  nothingToCheck(ledger, \"c.ts\");",
      "  return ledger;",
      "}",
    ].join("\n"),
  };
  plantedViolation(obligationSource([]), files, 4);
  const hits = plantedViolation(obligationSource([{ file: "src/backends/x/trust.ts", symbol: "functionsToProve" }]), files, 2);
  assert.deepEqual(hits.map(found => found.symbol), ["account", "account"]);
});
