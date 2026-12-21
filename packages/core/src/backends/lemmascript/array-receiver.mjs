import { allowsArrayDeclaration, allowsArrayIndex } from "./array-index-rules.ts";
import { declaredInTypeScriptLibrary } from "./typescript-library.mjs";

function plainInterface(ts, declaration) {
  if (!ts.isInterfaceDeclaration(declaration) || declaration.modifiers?.length || declaration.typeParameters?.length !== 1) return false;
  const parameter = declaration.typeParameters[0];
  return !parameter.modifiers?.length && !parameter.constraint && !parameter.default;
}

function sameParameter(ts, checker, reference, declaration) {
  const parameter = checker.getSymbolAtLocation(declaration.typeParameters[0].name);
  return !!parameter && ts.isTypeReferenceNode(reference) && !reference.typeArguments && ts.isIdentifier(reference.typeName)
    && checker.getSymbolAtLocation(reference.typeName) === parameter;
}

function onlyAt(ts, checker, base) {
  if (!plainInterface(ts, base) || base.heritageClauses || base.members.length !== 1) return false;
  const method = base.members[0];
  if (!ts.isMethodSignature(method) || !ts.isIdentifier(method.name) || method.name.text !== "at"
    || method.modifiers?.length || method.questionToken || method.typeParameters || method.parameters.length !== 1) return false;
  const index = method.parameters[0];
  if (!ts.isIdentifier(index.name) || index.name.text === "this" || index.modifiers?.length || index.dotDotDotToken || index.questionToken || index.initializer
    || index.type?.kind !== ts.SyntaxKind.NumberKeyword) return false;
  const result = method.type;
  return result !== undefined && ts.isUnionTypeNode(result) && result.types.length === 2
    && sameParameter(ts, checker, result.types[0], base) && result.types[1].kind === ts.SyntaxKind.UndefinedKeyword;
}

function relativeIndexableBase(ts, checker, declaration) {
  if (!plainInterface(ts, declaration) || declaration.members.length || declaration.heritageClauses?.length !== 1) return;
  const clause = declaration.heritageClauses[0];
  if (clause.token !== ts.SyntaxKind.ExtendsKeyword || clause.types.length !== 1) return;
  const parent = clause.types[0];
  if (!ts.isIdentifier(parent.expression) || parent.expression.text !== "RelativeIndexable" || parent.typeArguments?.length !== 1) return;
  if (sameParameter(ts, checker, parent.typeArguments[0], declaration)) return parent.expression;
}

function declarationFacts(ts, program, checker, declaration) {
  const library = declaredInTypeScriptLibrary(declaration);
  const facts = { library, nodeCompatibility: false, emptyExtension: false, onlyAt: false };
  const entry = { facts, blocker: declaration };
  if (library) return entry;
  const file = declaration.getSourceFile();
  if (!file.isDeclarationFile || declaration.parent !== file || ts.isExternalModule(file) || file.parseDiagnostics?.length
    || !program.isSourceFileFromExternalLibrary(file)
    || !file.fileName.endsWith("/node_modules/@types/node/compatibility/indexable.d.ts")) return entry;
  facts.nodeCompatibility = true;
  const baseName = relativeIndexableBase(ts, checker, declaration);
  if (!baseName) return entry;
  facts.emptyExtension = true;
  const bases = checker.getSymbolAtLocation(baseName)?.declarations ?? [];
  const foreign = bases.find(base => base.getSourceFile() !== file);
  if (foreign) return { facts, blocker: foreign };
  if (bases.length === 1 && bases[0].parent === file) facts.onlyAt = onlyAt(ts, checker, bases[0]);
  return entry;
}

export function arrayReceiver(ts, program, checker, type) {
  const symbol = type.getSymbol();
  const name = symbol?.getName();
  if (name !== "Array" && name !== "ReadonlyArray") return { allowed: false };
  const entries = (symbol.declarations ?? []).map(declaration => declarationFacts(ts, program, checker, declaration));
  const index = checker.getIndexInfoOfType(type, ts.IndexKind.Number)?.declaration;
  const libraryIndex = checker.isArrayType(type) && !!index && declaredInTypeScriptLibrary(index);
  const at = checker.getPropertyOfType(type, "at")?.declarations ?? [];
  const libraryAt = at.length > 0 && at.every(declaredInTypeScriptLibrary);
  if (allowsArrayIndex(libraryIndex, libraryAt, entries.map(entry => entry.facts))) return { allowed: true };
  const incompatible = entries.find(entry => !allowsArrayDeclaration(entry.facts, true));
  const declaration = (incompatible ?? entries.find(entry => !allowsArrayDeclaration(entry.facts, libraryAt)))?.blocker;
  if (!declaration) return { allowed: false };
  const file = declaration.getSourceFile();
  const blocker = ts.isInterfaceDeclaration(declaration) ? declaration.name.text : name;
  return { allowed: false, array: { name: blocker, file: file.fileName, line: file.getLineAndCharacterOfPosition(declaration.getStart(file)).line + 1 } };
}
