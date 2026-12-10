import { ts } from "ts-morph";

/**
 * Stops when one scope of a joined trust-gate body declares a name twice: its top level, where the Node imports and each
 * module's `module_…` variable are, or the function a module's code runs in, `const module_… = (() => { … })();`, which
 * holds the module's own declarations and the names it imports. A function body takes a second declaration of a function
 * without a word and keeps the last, so a module's function could stand in for another of that name; any other second
 * declaration is an error only when the gate loads. So the generators stop here, naming the scope and the name.
 */
export function refuseRedeclared(body: string): void {
  const source = ts.createSourceFile("trust-gate.mjs", body, ts.ScriptTarget.ES2022, true, ts.ScriptKind.JS);
  const check = (statements: readonly ts.Statement[], scope: string) => {
    const seen = new Set<string>();
    const declare = (name: string) => {
      if (seen.has(name)) throw new Error(`${scope} declares ${name} twice, so one would stand in for the other in trust-gate.mjs: rename one`);
      seen.add(name);
    };
    const bind = (binding: ts.BindingName): void => {
      if (ts.isIdentifier(binding)) declare(binding.text);
      else for (const element of binding.elements) if (!ts.isOmittedExpression(element)) bind(element.name);
    };
    for (const statement of statements) {
      if (ts.isImportDeclaration(statement)) {
        const clause = statement.importClause;
        if (clause?.name) declare(clause.name.text);
        const named = clause?.namedBindings;
        if (named && ts.isNamespaceImport(named)) declare(named.name.text);
        else if (named) for (const element of named.elements) declare(element.name.text);
      } else if (ts.isVariableStatement(statement)) for (const declaration of statement.declarationList.declarations) bind(declaration.name);
      else if ((ts.isFunctionDeclaration(statement) || ts.isClassDeclaration(statement)) && statement.name) declare(statement.name.text);
    }
  };
  check(source.statements, "the gate's top level");
  for (const statement of source.statements) {
    if (!ts.isVariableStatement(statement)) continue;
    for (const declaration of statement.declarationList.declarations) {
      const call = declaration.initializer;
      const callee = call && ts.isCallExpression(call) && ts.isParenthesizedExpression(call.expression) ? call.expression.expression : undefined;
      if (callee && ts.isArrowFunction(callee) && ts.isBlock(callee.body) && ts.isIdentifier(declaration.name)) check(callee.body.statements, `${declaration.name.text}'s scope`);
    }
  }
}
