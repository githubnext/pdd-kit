/**
 * What each trait impl of a crate really names, read from rustc's own name resolution: the crate's HIR as
 * `-Zunpretty=hir-tree` prints it, where each path stands beside the item it resolved to. Code can give a trait or a type
 * another name in ways no reading of its text follows (`use crate::A as H`, a re-export of a dependency's), so the trust
 * account takes the trait an impl is of, the type it is for and every other item its head names from here. The tree is
 * rustc's debug output, read by its indentation: one that doesn't read so reads as none, and the account fails.
 */
import { bracketsAfter, closesGeneric, implParts, maskRust } from "./rusttext.ts";
import { isToolchainCrate } from "./trust-list-rules.ts";
import { readVirPath, rustName, type RustName, type VirNode, type VirPathText } from "./vir.ts";

/**
 * A trait impl as rustc resolved it: whether it is `unsafe`, its trait's last segment as the code writes it, and its
 * type's (empty for a type that is no path), the trait's full path, the full path of the type it is for when that is a
 * type by name (its arguments left out), and each path its head writes with the full path of the item it `means`, and
 * whether it names just that trait or type (`exact`), no alias of more or projection. A `vague` one is of a body, whose
 * items rustc prints as it does a module's of the body's name, or of a crate that isn't the only one of its name: another
 * item can print the same. An alias of the crate has the `type` it stands for. `unpinned` says why the head can't be told
 * whole, when it can't.
 */
export type ResolvedHead = { unsafe: boolean; written: string; writtenSelf: string; trait: RustName; self?: RustName; paths: { written: string; means: string; exact: boolean; vague?: boolean; type?: HeadType }[]; unpinned?: string };

/** One path of a tree: what it resolved to, its kind (`Struct`, `TyAlias`, `PrimTy`) and full path, and the index of a local item. */
type Path = { written: string; kind: string; means: string; local?: number; hasArguments: boolean; indent: number; at: number };

const indentOf = (line: string) => line.length - line.trimStart().length;

/** An identifier as rustc prints it, without its raw prefix and its syntax context: `fn` for `r#fn#0`. */
const plainIdent = (printed: string) => printed.replace(/#\d+$/, "").replace(/^r#/, "");

/** The paths of `lines`, a part of the tree, in the order they are printed; each a `Path { … }` with its `res` and its `segments`. */
function pathsOf(lines: readonly string[]): Path[] {
  const found: Path[] = [];
  for (const [at, line] of lines.entries()) {
    if (!/(?:^|\s)Path \{$/.test(line)) continue;
    const indent = indentOf(line);
    let kind = "";
    let means = "";
    let local: number | undefined;
    let hasArguments = false;
    const idents: string[] = [];
    for (let read = at + 1; read < lines.length && indentOf(lines[read]!) > indent; read++) {
      const depth = indentOf(lines[read]!) - indent;
      const text = lines[read]!.trimStart();
      if (depth === 4) {
        const head = /^res: (\w+)/.exec(text)?.[1];
        if (head === undefined) continue;
        kind = head === "Def" ? /^\w+/.exec(lines[read + 1]!.trimStart())?.[0] ?? "" : head;
        for (let inner = read + 1; inner < lines.length && indentOf(lines[inner]!) > indent + 4; inner++) {
          const item = /^DefId\((\d+):(\d+) ~ (.+)\),$/.exec(lines[inner]!.trimStart());
          if (head === "Def" && item !== null && indentOf(lines[inner]!) === indent + 8) {
            means = item[3]!.replace(/^([^:[]+)\[[0-9a-f]+\]/, "$1").replace(/::\{constructor#0\}$/, "");
            if (item[1] === "0") local = Number(item[2]);
          }
          // `PrimTy(Bool)`, and the kinds of numbers one level in: `PrimTy(Uint(u8))`.
          if (head === "PrimTy") means = /^(\w+),$/.exec(lines[inner]!.trimStart())?.[1]?.toLowerCase() ?? means;
        }
      } else if (depth === 12) {
        const ident = /^ident: (.+),$/.exec(text)?.[1];
        if (ident !== undefined) idents.push(plainIdent(ident));
        if (text === "args: Some(") hasArguments = true;
      }
    }
    // rustc prints a leading `::` as a segment of its own, `{{root}}`.
    found.push({ written: idents.join("::").replace(/^\{\{root\}\}/, ""), kind, means, ...local === undefined ? {} : { local }, hasArguments, indent, at });
  }
  return found;
}

/** The items and bodies a part of the tree refers to, in order: another item (`owner`), or a body of the item it is part of. */
function referencesOf(text: string): { owner?: number; body?: string }[] {
  return [...text.matchAll(/\b(?:(?:Item|ImplItem|TraitItem|ForeignItem)Id \{\n +owner_id: DefId\(0:(\d+) ~|BodyId \{\n +hir_id: HirId\(DefId\(0:\d+ ~ [^\n]*\)\.(\d+)\),\n)/g)]
    .map(match => match[1] === undefined ? { body: match[2]! } : { owner: Number(match[1]) });
}

/**
 * An item of the tree, as much of it as the reader keeps: the items written in it, in the order the code writes them, a
 * body's where the body is, whether it is a module, the crate's root among them; and for a trait's impl or a type alias, its own text (`node`) and, by number, its bodies'.
 */
type Item = { index: number; holds: number[]; module: boolean; impl: boolean; node?: string; bodies: ReadonlyMap<string, string> };

/** The item whose whole text, up to its closing brace, `text` is, or undefined when it doesn't read as one. */
function itemOf(text: string): Item | undefined {
  const index = /^DefId\(0:(\d+) ~ .*\) => OwnerNodes \{\n/.exec(text)?.[1];
  const bodiesAt = text.search(/^ {4}bodies: \{/m);
  if (index === undefined || bodiesAt < 0) return undefined;
  const node = text.slice(0, bodiesAt);
  const bodies = new Map<string, string>();
  const marks = [...text.slice(bodiesAt).matchAll(/^ {8}(\d+): Body \{$/gm)];
  for (const [at, mark] of marks.entries()) bodies.set(mark[1]!, text.slice(bodiesAt + mark.index, marks[at + 1] === undefined ? text.length : bodiesAt + marks[at + 1]!.index));
  const holds: number[] = [];
  const within = (part: string): void => {
    for (const reference of referencesOf(part)) {
      if (reference.owner !== undefined) holds.push(reference.owner);
      else within(bodies.get(reference.body!) ?? "");
    }
  };
  within(node);
  const impl = node.includes(`\n${" ".repeat(16)}kind: Impl(\n`);
  const module = index === "0" || node.includes(`\n${" ".repeat(16)}kind: Mod(\n`);
  if (!impl && !node.includes(`\n${" ".repeat(16)}kind: TyAlias(\n`)) return { index: Number(index), holds, module, impl, bodies: new Map() };
  // Copies, so that the little kept of a tree doesn't hold all of it in memory.
  const kept = (part: string) => Buffer.from(part).toString();
  return { index: Number(index), holds, module, impl, node: kept(node), bodies: new Map([...bodies].map(([number, body]) => [number, kept(body)])) };
}

/** Whether the type a path at `lines[path.at]` is projected from, `<X as Trait>::Item`, names one of the impl's own parameters. */
function projectedFromParameter(lines: readonly string[], path: Path): boolean {
  let open = path.at - 1;
  while (open >= 0 && lines[open] !== `${" ".repeat(path.indent)}Some(`) open--;
  return lines.slice(Math.max(0, open), path.at).some(line => /^\s*(?:TyParam,|res: SelfTy)/.test(line));
}

/**
 * The trait impls of the crate whose HIR `tree` is, given in pieces: in the order the code writes them, wherever each is
 * (a module, a function's body, a const block), as `-Zunpretty=expanded` prints them; or undefined when the tree doesn't
 * read as one.
 * A type alias of the crate is followed to the type it names. One the account can't follow to a type by name, an alias
 * another crate declares, and an associated type of a type that is no parameter leave the head `unpinned`: what they mean
 * can change with no change to the head.
 */
export async function readImplHeads(tree: AsyncIterable<string> | Iterable<string>): Promise<ResolvedHead[] | undefined> {
  // Each item of the crate, by its index; each ends at a brace at the start of a line.
  const items = new Map<number, Item>();
  let rest = "";
  for await (const piece of tree) {
    let from = Math.max(0, rest.length - 2);
    rest += piece;
    let start = 0;
    for (let end = rest.indexOf("\n}\n", from); end >= 0; end = rest.indexOf("\n}\n", from)) {
      const item = itemOf(rest.slice(start, end + 3));
      if (item === undefined || items.has(item.index)) return undefined;
      items.set(item.index, item);
      start = from = end + 3;
    }
    rest = rest.slice(start);
  }
  if (rest !== "") return undefined;

  // The items written directly in a module: any other is in a body.
  const inModules = new Set<number>();
  for (const queue = [0]; queue.length > 0;) for (const held of items.get(queue.pop()!)?.holds ?? []) {
    if (!inModules.has(held) && items.get(held)?.module) queue.push(held);
    inModules.add(held);
  }

  /** The type `path` names through the crate's aliases, or why it can't be told. */
  const follow = (path: Path): { means: string; kind: string; local?: number } | { why: string } => {
    if (path.kind !== "TyAlias" || isToolchainCrate(path.means.split("::")[0]!)) return path;
    if (path.local === undefined) return { why: `it names ${path.means}, a type alias another crate declares: write the type itself` };
    const alias = items.get(path.local)?.node ?? "";
    const lines = alias.slice(Math.max(0, alias.search(/^ {20}Ty \{$/m))).split("\n");
    const named = pathsOf(lines);
    // The alias's type is a type by name when its `kind` is a path, and that path is the only one it holds.
    if (path.hasArguments || lines[0] !== `${" ".repeat(20)}Ty {` || !lines.slice(0, 5).includes(`${" ".repeat(24)}kind: Path(`) || named.length !== 1 || named[0]!.hasArguments || named[0]!.means === "") {
      return { why: `it names the type alias ${path.means}, which is more than another name of one type: write the type itself` };
    }
    return follow(named[0]!);
  };

  /** The type an alias of the crate without parameters stands for. */
  const aliased = (local: number): HeadType => {
    const { node, bodies = new Map<string, string>() } = items.get(local) ?? {};
    const lines = node?.split("\n") ?? [];
    const start = lines.indexOf(`${" ".repeat(20)}Ty {`);
    return start < 0 || !lines.includes(`${" ".repeat(24)}params: [],`) ? { unread: true } : treeType(lines, start, bodies, path => {
      if (path.kind === "TyAlias" && path.local !== undefined && !path.hasArguments) return aliased(path.local);
      if (!["Struct", "Enum", "Union", "PrimTy"].includes(path.kind) || undistinguished.test(path.means)) return { unread: true };
      return { name: path.means, args: [], ...path.local === undefined || inModules.has(path.local) ? {} : { vague: true as const } };
    });
  };

  const heads: ResolvedHead[] = [];
  const read = new Set<number>();
  let unread = false;
  const headOf = ({ node = "", bodies }: Item): ResolvedHead | undefined => {
    const from = node.indexOf(`\n${" ".repeat(16)}kind: Impl(\n`);
    const to = node.indexOf(`\n${" ".repeat(24)}items: [`, from);
    const of = node.indexOf(`\n${" ".repeat(24)}of_trait: Some(\n`, from);
    const self = node.indexOf(`\n${" ".repeat(24)}self_ty: Ty {\n`, from);
    if (of < 0) return undefined;
    if (to < 0 || self < of || to < self) {
      unread = true;
      return undefined;
    }
    // A const argument's expression is a body of the impl's: its paths are the head's too.
    const parts = [node.slice(from + 1, to)];
    for (let at = 0; at < parts.length; at++) for (const { body } of referencesOf(`${parts[at]!}\n`)) if (body !== undefined) parts.push(bodies.get(body) ?? "");
    const head: ResolvedHead = { unsafe: node.slice(of, self).includes(`\n${" ".repeat(32)}safety: Unsafe,\n`), written: "", writtenSelf: "", trait: rustName(""), paths: [] };
    for (const part of parts) {
      const lines = part.split("\n");
      for (const path of pathsOf(lines)) {
        if (path.means === "" || ["TyParam", "ConstParam", "PrimTy"].includes(path.kind)) continue;
        const projected = path.kind === "AssocTy" || path.kind === "AssocConst";
        if (projected && !projectedFromParameter(lines, path)) head.unpinned ??= `it names ${path.means} of a type that is no parameter of the impl, which another impl decides: write the type itself`;
        const followed = follow(path);
        if ("why" in followed) head.unpinned ??= followed.why;
        const means = "why" in followed ? path.means : followed.means;
        const [written, full] = projected ? [path.written, means].map(name => name.split("::").slice(0, -1).join("::")) as [string, string] : [path.written, means];
        const exact = !projected && !("why" in followed) && ["Trait", "Struct", "Enum", "Union", "PrimTy"].includes(followed.kind);
        const vague = !("why" in followed) && followed.local !== undefined && !inModules.has(followed.local);
        if (!head.paths.some(other => other.written === written && other.means === full && other.exact === exact && (other.vague === true) === vague)) {
          const type = "why" in followed && path.local !== undefined && !path.hasArguments ? aliased(path.local) : undefined;
          head.paths.push({ written, means: full, exact, ...vague ? { vague } : {}, ...type === undefined ? {} : { type } });
        }
      }
    }
    const trait = pathsOf(node.slice(of + 1, self).split("\n"))[0];
    const selfLines = node.slice(self + 1, to).split("\n");
    const type = selfLines.slice(0, 5).includes(`${" ".repeat(28)}kind: Path(`) ? pathsOf(selfLines)[0] : undefined;
    if (trait === undefined || trait.kind !== "Trait") {
      unread = true;
      return undefined;
    }
    const followed = type === undefined ? undefined : follow(type);
    return { ...head, written: trait.written.split("::").at(-1)!, writtenSelf: type?.written.split("::").at(-1) ?? "", trait: rustName(trait.means), ...followed === undefined || "why" in followed || !["Struct", "Enum", "Union"].includes(followed.kind) ? {} : { self: rustName(followed.means) } };
  };
  const visit = (index: number): void => {
    const item = items.get(index);
    if (item === undefined || read.has(index)) {
      unread = true;
      return;
    }
    read.add(index);
    const head = item.impl ? headOf(item) : undefined;
    if (head !== undefined) heads.push(head);
    for (const held of item.holds) visit(held);
  };
  visit(0);
  // Every item is one some other holds: an impl the walk didn't reach would be one the account doesn't see.
  return unread || [...items.values()].some(item => item.impl && !read.has(item.index)) ? undefined : heads;
}

/**
 * A type, a const argument or a trait as an impl's head has it, compared with another by what it is: a name with its
 * arguments (a full path, a primitive, a number, or `&`, `[]` or `()` for the types written so), one of the impl's own
 * parameters, or one that can't be read. With `partly`, more of its arguments may be left out, and with `vague`, another
 * item can have the name, so it differs from an item of another name and is surely none of its own. Lifetimes are left
 * out always, since two impls that differ in those alone overlap, and rustc refuses them.
 */
export type HeadType = { name: string; args: HeadType[]; partly?: true; vague?: true } | { parameter: string } | { unread: true };

/** What tells an impl from every other in its crate, as rustc compiles no two that overlap: its trait, and the type it is for followed by the trait's arguments. */
export type ImplIdentity = { trait: HeadType; types: HeadType[] };

const unread: HeadType = { unread: true };
const primitives = new Set(["bool", "char", "str", "f16", "f32", "f64", "f128", ...["8", "16", "32", "64", "128", "size"].flatMap(size => [`i${size}`, `u${size}`])]);

/** Whether a trailing argument is the allocator the standard library's own types take when the code writes none. */
const defaultAllocator = (type: HeadType) => "name" in type && type.name === "alloc::alloc::Global";

/**
 * The type the `Ty {` at `lines[start]` of a tree is, with `bodies` those of its item, by number: a type by name, which
 * `named` tells from its path, its arguments left out, or a reference, slice, array or tuple of such. Any other isn't read.
 */
function treeType(lines: readonly string[], start: number, bodies: ReadonlyMap<string, string>, named: (path: Path) => HeadType): HeadType {
  const indent = indentOf(lines[start]!);
  let end = start + 1;
  while (end < lines.length && indentOf(lines[end]!) > indent) end++;
  /** The lines of the type `depth` further in than it, and what stands there. */
  const at = (depth: number) => Array.from({ length: end - start }, (_, index) => start + index).filter(index => indentOf(lines[index]!) === indent + depth).map(index => ({ index, text: lines[index]!.trimStart() }));
  const typeAt = ({ index }: { index: number }) => treeType(lines, index, bodies, named);
  const kind = /^kind: (\w+)\($/.exec(at(4).find(({ text }) => text.startsWith("kind: "))?.text ?? "")?.[1];
  const inside = at(8);
  if (kind === "Slice" && inside[0]?.text === "Ty {") return { name: "[]", args: [typeAt(inside[0])] };
  if (kind === "Array" && inside[0]?.text === "Ty {") return { name: "[;]", args: [typeAt(inside[0]), treeConst(lines.slice(inside[0].index, end), bodies)] };
  if (kind === "Tup") return { name: "()", args: at(12).filter(({ text }) => text === "Ty {").map(typeAt) };
  if (kind === "Ref") {
    const [type, mutable] = [at(12).find(({ text }) => text === "ty: Ty {"), at(12).find(({ text }) => text.startsWith("mutbl: "))?.text];
    return type === undefined || mutable === undefined ? unread : { name: mutable === "mutbl: Mut," ? "&mut" : "&", args: [typeAt(type)] };
  }
  // `Resolved(None, Path { … })`: with a type in place of the `None`, it is a projection.
  if (kind !== "Path" || inside[0]?.text !== "Resolved(" || at(12)[0]?.text !== "None,") return unread;
  const path = pathsOf(lines.slice(start, end))[0];
  const type = path === undefined ? unread : named(path);
  if (path === undefined || !path.hasArguments || !("name" in type)) return type;
  // A segment's arguments, `args: Some(GenericArgs { args: [ … ] })`: only the last segment of a type's path has any.
  const lists = at(32).filter(({ text }) => text.startsWith("args: ["));
  if (lists.length !== 1 || at(32).some(({ text }) => /^(?:constraints: \[$|parenthesized: (?!No,))/.test(text))) return unread;
  const args = at(36).filter(({ index }) => index > lists[0]!.index);
  return { ...type, args: args.flatMap(({ index, text }): HeadType[] => {
    if (text === "Lifetime(" || !text.endsWith("(")) return [];
    if (text === "Type(" && lines[index + 1]!.trimStart() === "Ty {") return [typeAt({ index: index + 1 })];
    let last = index + 1;
    while (indentOf(lines[last]!) > indent + 36) last++;
    return [text === "Const(" ? treeConst(lines.slice(index, last), bodies) : unread];
  }) };
}

/** The const argument `lines`, a part of a tree, end in, when its body is a whole number and nothing else. */
function treeConst(lines: readonly string[], bodies: ReadonlyMap<string, string>): HeadType {
  const body = referencesOf(`${lines.join("\n")}\n`).at(-1)?.body;
  const value = /^ {12}value: Expr \{\n[^\n]*\n {16}kind: Lit\(\n {20}Spanned \{\n {24}node: Int\(\n {28}Pu128\(\n {32}(\d+),\n/m.exec(bodies.get(body ?? "") ?? "")?.[1];
  return value === undefined ? unread : { name: value, args: [] };
}

/** Whether two types, consts or traits of two heads are the same, differ, or can't be told apart from here. */
export function sameType(one: HeadType, other: HeadType): "same" | "differs" | "unknown" {
  if ("unread" in one || "unread" in other) return "unknown";
  // An impl's parameters have the same names wherever the same impl is read.
  if ("parameter" in one || "parameter" in other) return "parameter" in one && "parameter" in other && one.parameter === other.parameter ? "same" : "differs";
  if (one.name !== other.name) return "differs";
  const args = sameTypes(one.args, other.args, one.partly === true || other.partly === true, one.name.includes("::"), isToolchainCrate(one.name.split("::")[0]!));
  return args === "same" && (one.vague || other.vague) ? "unknown" : args;
}

/** The same of two lists. With `defaults`, those of an item a crate declares, one may leave out what the item has a default for. */
function sameTypes(one: readonly HeadType[], other: readonly HeadType[], partly: boolean, defaults: boolean, toolchain: boolean): "same" | "differs" | "unknown" {
  const shared = Math.min(one.length, other.length);
  const each = one.slice(0, shared).map((type, index) => sameType(type, other[index]!));
  if (each.includes("differs")) return "differs";
  const rest = [...one.slice(shared), ...other.slice(shared)];
  if (rest.length > 0 && !defaults) return "differs";
  return each.includes("unknown") || !partly && rest.length > 0 && !(toolchain && rest.every(defaultAllocator)) ? "unknown" : "same";
}

/** Whether two impls are the same one, differ, or can't be told apart by what their heads name. */
export function sameImpl(one: ImplIdentity | undefined, other: ImplIdentity | undefined): "same" | "differs" | "unknown" {
  if (one === undefined || other === undefined) return "unknown";
  const trait = sameType(one.trait, other.trait);
  const types = sameTypes(one.types, other.types, false, true, false);
  return trait === "differs" || types === "differs" ? "differs" : trait === "unknown" || types === "unknown" ? "unknown" : "same";
}

/** `text` split at each `separator` that no bracket or `<…>` holds. */
function splitOutside(text: string, separator: string): string[] {
  const parts: string[] = [];
  let from = 0;
  let brackets = 0;
  let angles = 0;
  for (let at = 0; at < text.length; at++) {
    const char = text[at]!;
    brackets = bracketsAfter(brackets, char);
    if (brackets > 0) continue;
    if (char === "<") angles++;
    else if (closesGeneric(text, at)) angles = Math.max(0, angles - 1);
    else if (char === separator && angles === 0) {
      parts.push(text.slice(from, at));
      from = at + 1;
    }
  }
  return [...parts, text.slice(from)];
}

const ident = "(?:r#)?[\\p{XID_Start}_]\\p{XID_Continue}*";
/** A path rustc prints that holds a number, which counts what the crate has of one name, or a `const _`: another build of the crate can count otherwise. */
const undistinguished = /[#{]|(?:^|::)_(?:::|$)/;
const lifetime = new RegExp(`^'${ident}$`, "u");
const written = new RegExp(`^((?:(?:::)?${ident}|\\$crate)(?:::${ident})*)(?:<(.*)>)?$`, "su");

/**
 * The identity of the impl whose head, masked Rust with its comments and literals blanked, is `head`: each path in it is
 * the item rustc resolved it to (`paths`). What isn't a name, a reference, a slice, an array, a tuple or a whole number,
 * such as another crate's alias, a projection or an expression, isn't read, and neither is a path that two
 * places of the head write alike and mean differently. Its trait is `resolved`, however the code writes it.
 */
export function writtenIdentity(head: string, paths: ResolvedHead["paths"], resolved: RustName): ImplIdentity | undefined {
  const parts = implParts(head);
  if (parts === undefined) return undefined;
  const plain = (text: string) => text.replace(/(?<![\p{XID_Continue}])r#(?=[\p{XID_Start}_])/gu, "");
  const generics = /^(?:(?:default|unsafe)\s+)*impl\s*</.exec(head)?.[0].length;
  const own = new Set<string>();
  if (generics !== undefined) {
    let angles = 1;
    let brackets = 0;
    let end = generics;
    for (; end < head.length && angles > 0; end++) {
      brackets = bracketsAfter(brackets, head[end]!);
      if (brackets === 0 && head[end] === "<") angles++;
      else if (brackets === 0 && closesGeneric(head, end)) angles--;
    }
    for (const parameter of splitOutside(head.slice(generics, end - 1), ",")) {
      const name = new RegExp(`^\\s*(?:const\\s+)?(${ident})`, "u").exec(parameter)?.[1];
      if (name !== undefined) own.add(plain(name));
    }
  }
  let self: HeadType = unread;
  const typeOf = (spaced: string): HeadType => {
    const text = spaced.trim();
    const reference = new RegExp(`^&\\s*(?:'${ident}\\s*)?(mut(?!\\p{XID_Continue}))?`, "u").exec(text);
    if (reference !== null) return { name: reference[1] === undefined ? "&" : "&mut", args: [typeOf(text.slice(reference[0].length))] };
    const inside = /^[([{]/.test(text) && closes(text) ? text.slice(1, -1) : undefined;
    if (inside !== undefined && text[0] === "(") {
      const items = splitOutside(inside, ",");
      if (items.length === 1 && inside.trim() !== "") return typeOf(inside);
      return { name: "()", args: (items.at(-1)!.trim() === "" ? items.slice(0, -1) : items).map(typeOf) };
    }
    if (inside !== undefined && text[0] === "[") {
      const items = splitOutside(inside, ";");
      return items.length > 2 ? unread : { name: items.length === 2 ? "[;]" : "[]", args: items.map(typeOf) };
    }
    if (inside !== undefined) return typeOf(inside);
    if (/^\d[\d_]*$/.test(text)) return { name: text.replace(/_/g, "").replace(/^0+(?=\d)/, ""), args: [] };
    if (text === "true" || text === "false") return { name: text, args: [] };
    const path = written.exec(plain(text.replace(/\s*(::|[<>,])\s*/g, "$1")));
    if (path === null) return unread;
    const [, name, list] = path as unknown as [string, string, string | undefined];
    const args = list === undefined ? [] : splitOutside(list, ",").filter(item => item !== "" && !lifetime.test(item)).map(typeOf);
    if (list === undefined && own.has(name)) return { parameter: name };
    if (list === undefined && name === "Self") return self;
    const means = paths.filter(entry => entry.written === name);
    if (means.length === 0) return list === undefined && primitives.has(name) ? { name, args } : unread;
    if (means.length === 1 && means[0]!.type !== undefined) return list === undefined ? means[0]!.type : unread;
    if (means.length > 1 || !means[0]!.exact || undistinguished.test(means[0]!.means)) return unread;
    return { name: means[0]!.means, args, ...means[0]!.vague ? { vague: true as const } : {} };
  };
  self = typeOf(parts.self);
  const trait = written.exec(plain(parts.trait.trim().replace(/\s*(::|[<>,])\s*/g, "$1")));
  const args = trait?.[2] === undefined ? [] : splitOutside(trait[2], ",").filter(item => item !== "" && !lifetime.test(item)).map(typeOf);
  const vague = paths.some(entry => entry.means === resolved && entry.vague);
  return { trait: undistinguished.test(resolved) ? unread : { name: resolved, args: [], ...vague ? { vague: true as const } : {} }, types: trait === null ? [self, unread] : [self, ...args] };
}

/** Whether the bracket that opens masked Rust `text` closes at its end. */
function closes(text: string): boolean {
  let brackets = 0;
  for (let at = 0; at < text.length; at++) {
    brackets = bracketsAfter(brackets, text[at]!);
    if (brackets === 0) return at === text.length - 1;
  }
  return false;
}

/** The name of the trait or type `item` of Verus's log, by the modules it is in, or none for one in a body or a `const _`, which its name alone doesn't tell from another. */
function loggedName(item: VirPathText): string | undefined {
  const { krate, segments } = readVirPath(item);
  const names = segments.map(segment => segment.namespace === "type" && segment.disambiguator === 0 && segment.name !== "_" ? segment.name : undefined);
  return names.includes(undefined) ? undefined : [krate, ...names].join("::");
}

/** What Verus's log writes some types as, by the name each has in Rust. */
const loggedWrappers: Record<string, string> = { Ref: "&", Box: "alloc::boxed::Box", Rc: "alloc::rc::Rc", Arc: "alloc::sync::Arc", Ghost: "verus_builtin::Ghost", Tracked: "verus_builtin::Tracked" };
const loggedNumbers: Record<string, string> = { USize: "usize", ISize: "isize", Char: "char", Int: "verus_builtin::int", Nat: "verus_builtin::nat" };
const loggedPrimitives: Record<string, string> = { Array: "[;]", Slice: "[]", StrSlice: "str" };

/** A `(Typ …)` form of Verus's log as a type of an impl's head. */
function loggedType(form: VirNode | undefined): HeadType {
  if (form?.t !== "list" || form.i[0]?.t !== "atom" || form.i[0].s !== "Typ" || form.i[1]?.t !== "atom") return unread;
  const [, kind, ...rest] = form.i as [VirNode, { t: "atom"; s: string }, ...VirNode[]];
  const listOf = (node: VirNode | undefined) => node?.t === "list" ? node.i : undefined;
  const atoms = (node: VirNode | undefined) => listOf(node)?.map(item => item.t === "atom" ? item.s : "") ?? [];
  const named = (name: string | undefined, args: readonly (VirNode | undefined)[] = []): HeadType => name === undefined ? unread : { name, args: args.map(loggedType) };
  const known = (names: Record<string, string>, name: string | undefined) => name !== undefined && Object.hasOwn(names, name) ? names[name] : undefined;
  if (kind.s === "Bool" && rest.length === 0) return named("bool");
  if (kind.s === "TypParam" && rest[0]?.t === "str") return { parameter: rest[0].s };
  if (kind.s === "ConstInt" && rest[0]?.t === "atom" && /^\d+$/.test(rest[0].s)) return named(rest[0].s);
  if (kind.s === "ConstBool" && rest[0]?.t === "atom" && /^(?:true|false)$/.test(rest[0].s)) return named(rest[0].s);
  if (kind.s === "Float" && rest[0]?.t === "atom" && /^\d+$/.test(rest[0].s)) return named(`f${rest[0].s}`);
  if (kind.s === "MutRef") return named("&mut", rest);
  if (kind.s === "Int") {
    const [, range, bits] = atoms(rest[0]);
    return named(range === "U" || range === "I" ? /^\d+$/.test(bits ?? "") ? `${range.toLowerCase()}${bits}` : undefined : known(loggedNumbers, range));
  }
  if (kind.s === "Primitive") return named(known(loggedPrimitives, atoms(rest[0])[1]), listOf(rest[1]) ?? [undefined]);
  if (kind.s === "Decorate") {
    const allocator = listOf(rest[1]);
    return named(known(loggedWrappers, atoms(rest[0])[1]), [rest[2], ...allocator === undefined ? [] : [allocator[2]]]);
  }
  if (kind.s === "Datatype") {
    const [, of, item] = atoms(rest[0]);
    return named(of === "Tuple" ? "()" : of === "Path" && item ? loggedName(item as VirPathText) : undefined, listOf(rest[1]) ?? [undefined]);
  }
  return unread;
}

/** The identity of an impl in Verus's log: its trait's path, and the form that holds its type and the trait's arguments. */
export function loggedIdentity(trait: VirPathText, types: VirNode | undefined): ImplIdentity {
  const name = loggedName(trait);
  return { trait: name === undefined ? unread : { name, args: [] }, types: types?.t === "list" ? types.i.map(loggedType) : [unread] };
}

/** The identity of a `Drop` impl in Verus's log, which says of its type just which it is: a type has one `Drop` impl at most. */
export function loggedDrop(trait: VirPathText, self: VirPathText): ImplIdentity {
  const name = loggedName(self);
  return { ...loggedIdentity(trait, undefined), types: [name === undefined ? unread : { name, args: [], partly: true }] };
}

/** `identity` with each name read back through `back`. */
export function renamedIdentity(identity: ImplIdentity, back: (text: string) => string): ImplIdentity {
  const type = (one: HeadType): HeadType => "unread" in one ? one : "parameter" in one ? { parameter: back(one.parameter) } : { ...one, name: back(one.name), args: one.args.map(type) };
  return { trait: type(identity.trait), types: identity.types.map(type) };
}

/** `identity` with each name `vague` that leads into a crate which isn't the only one of its name, by `several`. */
export function vagueIdentity(identity: ImplIdentity, several: (crate: string) => boolean): ImplIdentity {
  const type = (one: HeadType): HeadType => !("name" in one) ? one : { ...one, args: one.args.map(type), ...one.name.includes("::") && several(one.name.split("::")[0]!) ? { vague: true as const } : {} };
  return { trait: type(identity.trait), types: identity.types.map(type) };
}

/**
 * Which of `impls` impls, by number, are surely one of a log's `paths`: every way to give each path an impl of its own
 * gives this one a path that checks it whole. A path is the impls it could be, each with whether the path, when it is
 * that impl's, checks all of it. An impl is judged by the paths it is linked with, through impls that could be more than
 * one, and none of them is sure when those can't each have one. The order of the impls and the paths never matters.
 */
export function surelyPaths(impls: number, paths: readonly ReadonlyMap<number, boolean>[]): Set<number> {
  const pathOf = new Map<number, number>();
  const implOf = new Map<number, number>();
  /**
   * Gives `path` an impl, moving other paths to another where that frees one, and says whether it can. With `without`, it
   * only tries, as though that impl had no path and could take none that checks it whole.
   */
  const place = (path: number, without?: number): boolean => {
    const from = new Map<number, number>();
    const queue = [path];
    for (const at of queue) {
      for (const [impl, whole] of paths[at]!) {
        if (from.has(impl) || impl === without && whole) continue;
        from.set(impl, at);
        const held = impl === without ? undefined : pathOf.get(impl);
        if (held !== undefined) {
          queue.push(held);
          continue;
        }
        if (without !== undefined) return true;
        // Back along the way here: each path takes the impl it was tried with, and leaves its own to the one before.
        for (let free: number | undefined = impl; free !== undefined;) {
          const taker: number = from.get(free)!;
          const left = implOf.get(taker);
          pathOf.set(free, taker);
          implOf.set(taker, free);
          free = left;
        }
        return true;
      }
    }
    return false;
  };
  const over = paths.flatMap((_, path) => place(path) ? [] : [path]);
  // What is linked with a path that is left over: nothing says which of them the log holds.
  const linked = new Set<number>();
  for (const queue = [...over]; queue.length > 0;) {
    for (const impl of paths[queue.pop()!]!.keys()) {
      if (linked.has(impl)) continue;
      linked.add(impl);
      for (const [path, could] of paths.entries()) if (could.has(impl)) queue.push(path);
    }
  }
  return new Set(Array.from({ length: impls }, (_, impl) => impl).filter(impl => {
    const path = pathOf.get(impl);
    return path !== undefined && !linked.has(impl) && paths[path]!.get(impl) === true && !place(path, impl);
  }));
}

/**
 * How a trust list names the impl whose head `text` writes: its trait, its type and its parameters and bounds as written,
 * each path in it by the full path of the item it means, `core::marker::Send for app::Handle`, so a line approves no
 * other. A path of `paths` that the text doesn't hold whole follows in brackets with its meaning. A raw name is written
 * plainly, and a `#`, which would open a comment in the list, as `\u{23}`.
 */
export function listedName(text: string, paths: ResolvedHead["paths"]): string {
  const opened = text.replace(/^\s*(?:(?:default|unsafe)\s+)*impl(?![\p{XID_Continue}])/u, "");
  const { code, comments } = maskRust(opened);
  const meanings = new Map<string, string | undefined>();
  for (const { written, means } of paths) meanings.set(written, meanings.has(written) ? undefined : means);
  const placed = new Set<string>();
  const edits = comments.map(comment => ({ start: comment.start, end: comment.end, text: " " }));
  const unraw = (name: string) => name.replace(/(?<![\p{XID_Continue}])r#(?=[\p{XID_Start}_])/gu, "");
  for (const match of code.matchAll(/(?<![\p{XID_Continue}'#])(?:::\s*)?(?:\$crate|(?:r#)?[\p{XID_Start}_]\p{XID_Continue}*)(?:\s*::\s*(?:r#)?[\p{XID_Start}_]\p{XID_Continue}*)*/gu)) {
    const written = unraw(match[0].replace(/\s+/g, ""));
    const means = meanings.get(written);
    if (means !== undefined) placed.add(written);
    edits.push({ start: match.index, end: match.index + match[0].length, text: means ?? unraw(match[0]) });
  }
  let words = opened;
  for (const edit of edits.sort((a, b) => b.start - a.start)) words = `${words.slice(0, edit.start)}${edit.text}${words.slice(edit.end)}`;
  const beside = paths.filter(({ written }) => !placed.has(written)).map(({ written, means }) => `${written} = ${means}`);
  return `${words}${beside.length ? ` (${beside.join(", ")})` : ""}`.trim().replace(/\s+/g, " ").replaceAll("#", "\\u{23}");
}
