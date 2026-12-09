# Tool set build scripts

PDD Kit installs each proof tool from an archive that its `tools` workflow (`.github/workflows/tools.yml`) builds.

## What a run does

1. Builds each archive from pinned upstream inputs, on each platform's own runner.
2. Installs each archive into an empty tools folder and runs a small proof with it.
3. Publishes the archives as one GitHub Release, tagged `tools-YYYY.MM.DD[.n]`.

The core's artifact table (`packages/core/src/backends/install.ts`) points at one such tag.

## The release

Each archive is named `<tool>-<version>-<platform>.zip`. An archive that serves every platform is `<tool>-<version>.zip`.

The release also holds these files, uploaded in this order:
- `SHA256SUMS`
- `tools-manifest.json`, uploaded last. It lists every archive with its SHA-256, its size, its upstream inputs and the other tools it was built or checked with. Since it goes up last, its presence means the set is complete.

To check an archive's build provenance:

```sh
gh attestation verify <archive> --repo githubnext/pdd-kit --signer-workflow githubnext/pdd-kit/.github/workflows/tools.yml
```

## Families

Each folder here builds one family of tools:

| Folder | Tools |
| --- | --- |
| `verus/` | Verus, and the Rust toolchain it runs on |
| `lean/` | Lean and elan, LemmaScript, and LemmaScript's Lake packages |
| `fstar/` | F\* (with Z3 and KaRaMeL), and the F\* that pal-csharp builds from source |
| `tla/` | The TLA+ tools, Apalache, and the Java runtime |
| `palcs/` | pal-csharp, and the .NET runtime it runs on |
| `pal/` | PAL |

`.github/workflows/tools-family.yml` runs each family's two scripts the same way.

### `build.sh`

It takes these environment variables:
- `PLATFORM`: the platform to build for. One runner per family gets `any` and stages the family's platform-independent tools.
- `OUT`: the folder to stage into.
- `ZIPS`: a folder with the archives of the tools the family uses.

The script:
- Downloads each upstream input, and stops unless the input's SHA-256, or its Git commit, is the one in code.
- Builds with no network after that.
- Stages each tool folder as `$OUT/<archive name without .zip>/`. Each folder holds `pdd-kit-build.json` (the tool, version, platform, inputs, and the tools it uses) and `licenses/`.
- Writes `$OUT/<archive name without .zip>.inputs.json` beside each folder.

The workflow packs each folder with `pack-zip.mjs`: entries sorted, fixed times, Unix modes, zstd compression.

### `smoke.sh`

It takes these environment variables:
- `PLATFORM`: the platform of the archives under test.
- `ZIPS`: the folder with the archives.

The script installs the archives with the core's own installer into an empty tools folder under a temporary home. Then it runs each tool's small proof, and checks that the tool refuses a false statement.

## Other files

| File | Does |
| --- | --- |
| `pack-zip.mjs` | Packs a staged folder into an archive the core's installer reads. |
| `manifest.mjs` | Writes `SHA256SUMS` and `tools-manifest.json` from the archives. |
| `unzip.sh` | Installs one archive the way the core does. The build and smoke scripts use it. |
