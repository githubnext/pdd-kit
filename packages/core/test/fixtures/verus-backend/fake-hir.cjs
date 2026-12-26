/**
 * What `rustc -Zunpretty=hir-tree` prints of the crate `crate` whose one file is `source`, as much of it as the trust
 * account reads: its root module, and each `impl <trait> for <type>` written at the start of a line, both of the crate
 * itself. The real shape is fixtures/verus-backend/hir/named.hir, from the pinned Rust.
 */
exports.fakeHir = (source, crate) => {
  const impls = [...source.matchAll(/^(?:#\[doc = "[^"]*"\] )?impl (\w+) for (\w+)/gm)];
  const id = (index, path = "") => `DefId(0:${index} ~ ${crate}[0000]${path})`;
  const owner = (index, node) => `${id(index)} => OwnerNodes {
    node: ParentedNode {
${node}
    },
    bodies: {},
}
`;
  const path = (indent, kind, name) => [
    "Path {",
    "    span: src/lib.rs:1:1: 1:2 (#0),",
    "    res: Def(",
    `        ${kind},`,
    `        ${id(99, `::${name}`)},`,
    "    ),",
    "    segments: [",
    "        PathSegment {",
    `            ident: ${name}#0,`,
    "            args: None,",
    "        },",
    "    ],",
    "},",
  ].join(`\n${" ".repeat(indent)}`);
  const held = impls.map((_, at) => `        ItemId {\n            owner_id: ${id(at + 1, `::{impl#${at}}`)},\n        },`).join("\n");
  return owner(0, held) + impls.map(([, trait, type], at) => owner(at + 1, `                kind: Impl(
                    Impl {
                        of_trait: Some(
                            TraitImplHeader {
                                safety: Safe,
                                trait_ref: TraitRef {
                                    path: ${path(36, "Trait", trait)}
                                },
                            },
                        ),
                        self_ty: Ty {
                            hir_id: HirId(${id(at + 1)}.1),
                            span: src/lib.rs:1:1: 1:2 (#0),
                            kind: Path(
                                Resolved(
                                    None,
                                    ${path(36, "Struct", type)}
                                ),
                            ),
                        },
                        items: [],
                    },
                ),`)).join("");
};
