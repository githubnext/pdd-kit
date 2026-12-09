/**
 * The pinned Lean toolchain: the toolchain LemmaScript pins (`lscPin.lean`, src/backends/lemmascript/lsc.ts), from the
 * Lean release's own Linux x86_64 archive, with the SHA-256 checked before it is unpacked, and the same release's Windows
 * x86_64 archive (`windows`), with the digest the GitHub release lists. `commit` is the commit the release's tag names,
 * where `pdd-kit tool lemmascript source` reads Lean's own source.
 */
export const leanToolchainPin = {
  toolchain: "leanprover/lean4:v4.34.0",
  commit: "293d5d0c0c3f3dded4688b3ccd6a33939ac5102b",
  url: "https://github.com/leanprover/lean4/releases/download/v4.34.0/lean-4.34.0-linux.tar.zst",
  sha256: "caaa98356098c85dc0fcbbd28e1ec66f39eb6551829972b752ff20e1286b646b",
  windows: {
    url: "https://github.com/leanprover/lean4/releases/download/v4.34.0/lean-4.34.0-windows.zip",
    sha256: "d382797e1abb1becd1b22593c059c223bf0698f6593bb9cdeddbf7fe23f54ca0",
  },
} as const;

/**
 * The elan that installs and runs that toolchain: elan's release `version`, whose tag names `commit`, and each archive the
 * release publishes, by the target it is built for, with the SHA-256 the GitHub release lists for it. Each archive holds
 * one file, `elan-init` (`elan-init.exe` on Windows), the installer elan's own elan-init.sh downloads and runs.
 */
export const elanPin = {
  version: "4.4.0",
  commit: "3cc76985a1becb3c03cd65c1c5007e6f186ae474",
  archives: {
    "x86_64-unknown-linux-gnu": { file: "elan-x86_64-unknown-linux-gnu.tar.gz", sha256: "0e8250aa2be86c7af929ade68db617af9edc8b9ccf6eaf5ece228250d0d032e2" },
    "aarch64-unknown-linux-gnu": { file: "elan-aarch64-unknown-linux-gnu.tar.gz", sha256: "45cde3006f82f98804c94cf2ca4949d117060a5f3cc8afa62f523759947ee21f" },
    "x86_64-apple-darwin": { file: "elan-x86_64-apple-darwin.tar.gz", sha256: "a5123096d662216ceaf69d68d6bbabb118c024d20d270bf0d639a830dd4ff97e" },
    "aarch64-apple-darwin": { file: "elan-aarch64-apple-darwin.tar.gz", sha256: "27af24edeace839730e8c9119783f12d5f694327d4771605021ca09db1ab0a87" },
    "x86_64-pc-windows-msvc": { file: "elan-x86_64-pc-windows-msvc.zip", sha256: "63f50605424284927799702347e2bdbd99d017b9d80ae083c65ee2189c4caf75" },
  },
} as const;

/**
 * The commands elan is, at the pinned elan: elan runs as the command its file is named, so elan-init installs it as each
 * (its `TOOLS`, src/elan-cli/self_update.rs at v4.4.0), as hard links of one file, with no other way.
 */
export const elanCommands = ["elan", "lean", "leanpkg", "leanchecker", "leanc", "leanmake", "lake", "lean-beam", "lean-beam-mcp"] as const;

/** The folder elan keeps a toolchain in, under its `toolchains`: `leanprover/lean4:v4.34.0` is `leanprover--lean4---v4.34.0`. */
export const elanToolchainFolder = (toolchain: string) => toolchain.replaceAll("/", "--").replaceAll(":", "---");
