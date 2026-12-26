/**
 * What each trait impl of a crate really names, read from rustc's own name resolution: the crate's HIR as
 * `-Zunpretty=hir-tree` prints it, where each path stands beside the item it resolved to. Code can give a trait or a type
 * another name in ways no reading of its text follows (`use crate::A as H`, a re-export of a dependency's), so the trust
 * account takes the trait an impl is of, the type it is for and every other item its head names from here. The tree is
 * rustc's debug output, read by its indentation: one that doesn't read so reads as none, and the account fails.
 */
import { useTreePaths } from "./expand-rules.ts";
import { maskRust } from "./rusttext.ts";
import { isToolchainCrate } from "./trust-list-rules.ts";
import { rustName, type RustName } from "./vir.ts";

/**
 * A trait impl as rustc resolved it: whether it is `unsafe`, its trait's last segment as the code writes it, and its
 * type's (empty for a type that is no path), the trait's full path, the full path of the type it is for when that is a type by name (its arguments left out), and each path its
 * head writes with the full path of the item it `means`. `unpinned` says why the head can't be told whole, when it can't.
 */
export type ResolvedHead = { unsafe: boolean; written: string; writtenSelf: string; trait: RustName; self?: RustName; paths: { written: string; means: string }[]; unpinned?: string };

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
 * body's where the body is; and for a trait's impl or a type alias, its own text (`node`) and, by number, its bodies'.
 */
type Item = { index: number; holds: number[]; impl: boolean; node?: string; bodies: ReadonlyMap<string, string> };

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
  if (!impl && !node.includes(`\n${" ".repeat(16)}kind: TyAlias(\n`)) return { index: Number(index), holds, impl, bodies: new Map() };
  // Copies, so that the little kept of a tree doesn't hold all of it in memory.
  const kept = (part: string) => Buffer.from(part).toString();
  return { index: Number(index), holds, impl, node: kept(node), bodies: impl ? new Map([...bodies].map(([number, body]) => [number, kept(body)])) : new Map() };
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

  /** The type `path` names through the crate's aliases, or why it can't be told. */
  const follow = (path: Path): { means: string; kind: string } | { why: string } => {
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
        if (!head.paths.some(other => other.written === written && other.means === full)) head.paths.push({ written, means: full });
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
 * What the `use` items of masked Rust `code`, a build's expansion, say a trait written there may be, read without asking
 * rustc, which takes far longer. `names` gives every last segment a name may stand for: its own, and each a `use … as`
 * anywhere renamed to it, through renames of renames. `leavesCrate` says whether a trait's path may lead into another
 * crate than the standard library's and Verus's: by one of `crates`, the names the crate's dependencies have in it, by an
 * import that leads there, or by a glob import of one, which can bring in any name. A re-export there can give a trait a
 * name nothing here shows, so only rustc can say what that trait is.
 */
export function traitNames(code: string, crates: ReadonlySet<string>): { names: (name: string) => Set<string>; leavesCrate: (path: string) => boolean } {
  const outside = new Set(crates);
  for (const found of code.matchAll(/\bextern\s+crate\s+(?:r#)?([\p{XID_Start}_]\p{XID_Continue}*)(?:\s+as\s+(?:r#)?([\p{XID_Start}_]\p{XID_Continue}*))?/gu)) if (!isToolchainCrate(found[1]!)) outside.add(found[2] ?? found[1]!);
  const renamed = new Map<string, Set<string>>();
  const imported = new Map<string, string[]>();
  const globs: string[] = [];
  for (const use of code.matchAll(/(?<![\p{XID_Continue}'])use\s([^;]*);/gu)) {
    for (const tree of useTreePaths(use[1]!.replace(/\s+as\s+/g, " as ").replace(/\s*(::|[{},])\s*/g, "$1").trim())) {
      const [path, alias] = tree.replace(/(?<![\p{XID_Continue}])r#/gu, "").split(" as ") as [string, string | undefined];
      const last = path.split("::").at(-1)!;
      if (last === "*") {
        globs.push(path.slice(0, -3));
        continue;
      }
      const name = alias ?? last;
      imported.set(name, [...imported.get(name) ?? [], path]);
      if (alias !== undefined) renamed.set(alias, (renamed.get(alias) ?? new Set()).add(last));
    }
  }
  const follow = (path: string, seen: Set<string>): boolean => {
    const segments = path.split("::").filter(segment => !["", "crate", "self", "super"].includes(segment));
    if (segments[0] === "$crate" || outside.has(segments[0] ?? "")) return true;
    return segments.some(segment => {
      if (seen.has(segment)) return false;
      seen.add(segment);
      return (imported.get(segment) ?? []).some(other => follow(other, seen));
    });
  };
  const anyName = globs.some(glob => follow(glob, new Set()));
  const names = (name: string, seen = new Set<string>()): Set<string> => {
    if (seen.has(name)) return seen;
    seen.add(name);
    for (const original of renamed.get(name) ?? []) names(original, seen);
    return seen;
  };
  return {
    names: name => names(name),
    leavesCrate: path => {
      const plain = path.replace(/\s+/g, "").replace(/(?<![\p{XID_Continue}])r#/gu, "").replace(/^::/, "");
      const first = plain.split("::")[0]!;
      if (plain.includes("::") && isToolchainCrate(first) && !outside.has(first) && !imported.has(first) && !new RegExp(`\\bmod\\s+${first}\\b`).test(code)) return false;
      return anyName || follow(plain, new Set());
    },
  };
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
