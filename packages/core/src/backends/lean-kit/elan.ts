import { elanPin, elanToolchainFolder, leanToolchainPin } from "./pins.ts";

type Target = keyof typeof elanPin.archives & keyof typeof leanToolchainPin.archives;

/**
 * Each target elan and Lean publish an archive for, with what `uname -s` and `uname -m` print, joined by a dash, on the
 * machines it runs on, as `case` patterns. On Windows they are Git for Windows' or MSYS2's, whose `uname -s` reads like
 * `MINGW64_NT-10.0-26100`; elan and Lean ship one Windows build, for x86_64, which an ARM64 Windows runs emulated.
 */
const targets: readonly (readonly [Target, string])[] = [
  ["x86_64-unknown-linux-gnu", "Linux-x86_64"],
  ["aarch64-unknown-linux-gnu", "Linux-aarch64 | Linux-arm64"],
  ["aarch64-apple-darwin", "Darwin-arm64"],
  ["x86_64-apple-darwin", "Darwin-x86_64"],
  ["x86_64-pc-windows-msvc", "MINGW* | MSYS*"],
];

/**
 * The lines that download `what`'s release archive for the machine into `$work/$archive` and stop unless its SHA-256 is
 * the pinned one: they pick the archive from `uname` (a machine with none stops before anything is downloaded), fetch it
 * from `release` with the system's own curl (`command -p`, and Windows' own curl under Git for Windows) over https, and
 * compare its SHA-256 with the pin before anything else reads it. They expect `$work`, a folder of the script's own.
 */
function checkedDownload(what: string, release: string, archives: Readonly<Record<Target, { file: string; sha256: string }>>): string[] {
  const rows = targets.map(([target, patterns]) => `${patterns}) archive=${archives[target].file} pinned=${archives[target].sha256} ;;`);
  return [
    `case "$system" in ${rows.join(" ")} *) echo "pdd-kit pins no archive of ${what} for this machine ($system), so nothing was installed" >&2; exit 1 ;; esac`,
    `case "$system" in MINGW* | MSYS*) curl="$(command -p cygpath -u -S)/curl.exe" ;; *) curl="$(command -p -v curl)" || { echo "there is no curl in the system's folders, so nothing was installed" >&2; exit 1; } ;; esac`,
    `"$curl" --proto '=https' --tlsv1.2 -sSfL -o "$work/$archive" "${release}/$archive"`,
    'sum="$(command -p sha256sum "$work/$archive" 2>/dev/null || command -p shasum -a 256 "$work/$archive")"',
    `[ "\${sum%% *}" = "$pinned" ] || { echo "$archive has SHA-256 \${sum%% *}, not the $pinned pdd-kit pins, so nothing was installed" >&2; exit 1; }`,
  ];
}

const system = 'system="$(command -p uname -s)-$(command -p uname -m)"';
const elanHome = '"${ELAN_HOME:-$HOME/.elan}"';

/**
 * The shell script that installs the pinned elan, `elanPin`, the way elan's own elan-init.sh does at that release: it
 * downloads the release's archive for the machine, checked as `checkedDownload` checks it, unpacks the one `elan-init`
 * in it and runs `elan-init -y --default-toolchain none`. It leaves an elan already on PATH as it is. Under GitHub Actions
 * it adds elan's bin folder to `$GITHUB_PATH`, as Windows names it on Windows, so the steps after it find `elan` and
 * `lake`. It is one command a line, so `.join("\n")` is the script.
 */
export function elanInstallLines(): string[] {
  return [
    "set -eu",
    "if command -v elan >/dev/null; then exit 0; fi",
    system,
    'work="$(command -p mktemp -d)"',
    "trap 'command -p rm -rf \"$work\"' EXIT",
    ...checkedDownload(`elan ${elanPin.version}`, `https://github.com/leanprover/elan/releases/download/v${elanPin.version}`, elanPin.archives),
    'command -p mkdir "$work/elan"',
    'case "$archive" in *.zip) command -p unzip -oq "$work/$archive" -d "$work/elan" ;; *) command -p tar -xzf "$work/$archive" -C "$work/elan" ;; esac',
    'init="$work/elan/elan-init"',
    '[ -f "$init" ] || init="$init.exe"',
    '"$init" -y --default-toolchain none',
    `bin=${elanHome}/bin`,
    'case "$system" in MINGW* | MSYS*) bin="$(command -p cygpath -w "$bin")" ;; esac',
    `[ -z "\${GITHUB_PATH:-}" ] || command -p printf '%s\\n' "$bin" >> "$GITHUB_PATH"`,
  ];
}

/**
 * The shell script that installs the pinned Lean toolchain, `leanToolchainPin`, where elan looks for it, so elan never
 * downloads it: elan names the toolchain `leanprover/lean4:v4.34.0` the folder `leanprover--lean4---v4.34.0` under its
 * `toolchains` (`Toolchain::from`, src/elan/toolchain.rs at elan 4.4.0), and runs a toolchain whose folder is there
 * without installing it (`exists`, `install_from_dist_if_not_installed`). The script downloads the release's zip for the
 * machine, checked as `checkedDownload` checks it, into a folder it makes beside that one, unzips it there, and moves its
 * one toolchain folder, which must hold `bin/lean`, into place. A toolchain folder already there is left as it is. It
 * runs no elan, so it needs none on PATH. It is one command a line, so `.join("\n")` is the script.
 */
export function leanToolchainInstallLines(): string[] {
  return [
    "set -eu",
    `toolchains=${elanHome}/toolchains`,
    `dest="$toolchains/${elanToolchainFolder(leanToolchainPin.toolchain)}"`,
    'if [ -e "$dest" ]; then exit 0; fi',
    system,
    'command -p mkdir -p "$toolchains"',
    'work="$(command -p mktemp -d "$toolchains/.pdd-kit-lean.XXXXXX")"',
    "trap 'command -p rm -rf \"$work\"' EXIT",
    ...checkedDownload(`Lean ${leanToolchainPin.version}`, `https://github.com/leanprover/lean4/releases/download/v${leanToolchainPin.version}`, leanToolchainPin.archives),
    'command -p unzip -oq "$work/$archive" -d "$work/lean"',
    'set -- "$work/lean"/*',
    '[ "$#" = 1 ] && { [ -f "$1/bin/lean" ] || [ -f "$1/bin/lean.exe" ]; } || { echo "$archive holds no one toolchain folder with bin/lean, so nothing was installed" >&2; exit 1; }',
    '[ -e "$dest" ] || command -p mv "$1" "$dest"',
  ];
}
