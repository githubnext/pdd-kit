export interface DeclaredGoFunc {
  pkg: string;
  receiver: string;
  name: string;
  line: number;
  bodyless: boolean;
  trustedLine?: number;
  contractLine?: number;
  predicate?: boolean;
  pure?: boolean;
  checked?: boolean;
  precondition?: boolean;
}

export function goPackageName(lines: readonly string[]): string {
  return /^\s*package\s+([\p{L}_][\p{L}\p{Nd}_]*)/mu.exec(lines.join("\n"))?.[1] ?? "";
}

export function scanGoTopLevelFuncs(codeLines: readonly string[]): DeclaredGoFunc[] {
  const pkg = goPackageName(codeLines);
  const tokens = codeLines.flatMap((code, index) => (code.match(/[\p{L}_][\p{L}\p{Nd}_]*|\S/gu) ?? []).map(word => ({ word, line: index + 1 })));
  const funcs: DeclaredGoFunc[] = [];
  const word = (index: number) => tokens[index]?.word;
  const afterGroup = (index: number, close: string) => {
    const open = word(index);
    let depth = 1;
    while (++index < tokens.length) {
      if (word(index) === open) depth++;
      if (word(index) === close && --depth === 0) return index + 1;
    }
    return index;
  };
  let spec: Pick<DeclaredGoFunc, "trustedLine" | "contractLine" | "checked" | "precondition" | "pure"> = {};
  for (let i = 0; i < tokens.length; i++) {
    const { word: token, line } = tokens[i]!;
    if (token === "trusted") spec.trustedLine = line;
    if (token === "pure") spec.pure = true;
    if (token === "requires" || token === "ensures" || token === "preserves") spec.contractLine ??= line;
    if (token === "requires" || token === "preserves") spec.precondition = true;
    if (token === "ensures") spec.checked = true;
    if (token === "var" || token === "const" || token === "type" || token === "spec") spec = {};
    if (token === "{" || token === "(" || token === "[") {
      i = afterGroup(i, token === "{" ? "}" : token === "(" ? ")" : "]") - 1;
      continue;
    }
    if (token !== "func" && token !== "pred") continue;
    const previous = tokens[i - 1];
    if (previous?.line === line && ![";", "pure", "ghost", "atomic"].includes(previous.word)) continue;
    let next = i + 1;
    let receiver = "";
    if (word(next) === "(") {
      const end = afterGroup(next, ")");
      const parts = tokens.slice(next + 1, end - 1).map(part => part.word);
      if (parts.length > 1 && parts[0] !== "*") parts.shift();
      receiver = parts.join("");
      next = end;
    }
    const name = word(next);
    if (!name || !/^[\p{L}_]/u.test(name)) continue;
    next++;
    if (word(next) === "[") next = afterGroup(next, "]");
    if (word(next) !== "(") continue;
    next = afterGroup(next, ")");
    while (next < tokens.length && tokens[next]!.line === tokens[next - 1]!.line && word(next) !== ";") {
      if (word(next) === "{") {
        if (word(next - 1) !== "struct" && word(next - 1) !== "interface") break;
        next = afterGroup(next, "}");
      } else if (word(next) === "(") next = afterGroup(next, ")");
      else if (word(next) === "[") next = afterGroup(next, "]");
      else next++;
    }
    const bodyless = word(next) !== "{" || tokens[next]!.line !== tokens[next - 1]!.line;
    if (!bodyless) {
      const end = afterGroup(next, "}");
      if (tokens.slice(next, end).some(part => part.word === "assert")) spec.checked = true;
      next = end;
    }
    funcs.push({ pkg, receiver, name, line, bodyless, ...spec, ...token === "pred" ? { predicate: true } : {} });
    spec = {};
    i = next - 1;
  }
  return funcs;
}
