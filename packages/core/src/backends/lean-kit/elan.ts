import { elanPin } from "./pins.ts";

/**
 * Each elan archive `elanPin` pins, with what `uname -s` and `uname -m` print, joined by a dash, on the machines it runs
 * on, as `case` patterns. On Windows they are Git for Windows' or MSYS2's, whose `uname -s` reads like
 * `MINGW64_NT-10.0-26100`; elan ships one Windows build, for x86_64, which an ARM64 Windows runs emulated.
 */
const elanTargets: readonly (readonly [keyof typeof elanPin.archives, string])[] = [
  ["x86_64-unknown-linux-gnu", "Linux-x86_64"],
  ["aarch64-unknown-linux-gnu", "Linux-aarch64 | Linux-arm64"],
  ["aarch64-apple-darwin", "Darwin-arm64"],
  ["x86_64-apple-darwin", "Darwin-x86_64"],
  ["x86_64-pc-windows-msvc", "MINGW* | MSYS*"],
];

/**
 * The shell script that installs the pinned elan, `elanPin`, the way elan's own elan-init.sh does at that release: it
 * downloads the release's archive for the machine it runs on, which it reads from `uname`, unpacks the one `elan-init`
 * in it and runs `elan-init -y --default-toolchain none`. It leaves an elan already on PATH as it is. A machine the pin
 * has no archive for stops it before anything is downloaded, and nothing is unpacked unless the archive's SHA-256 is the
 * one pdd-kit pins: it downloads into a folder mktemp makes, and only the checked archive's `elan-init` runs. Every
 * program it runs is the system's own (`command -p`, and Windows' own curl under Git for Windows), never one PATH names.
 * Under GitHub Actions it adds elan's bin folder to `$GITHUB_PATH`, so the steps after it find `elan` and `lake`. It is
 * one command a line, so `.join("\n")` is the script.
 */
export function elanInstallLines(): string[] {
  const rows = elanTargets.map(([target, patterns]) => `${patterns}) archive=${elanPin.archives[target].file} pinned=${elanPin.archives[target].sha256} ;;`);
  return [
    "set -eu",
    "if command -v elan >/dev/null; then exit 0; fi",
    'system="$(command -p uname -s)-$(command -p uname -m)"',
    `case "$system" in ${rows.join(" ")} *) echo "pdd-kit pins no archive of elan ${elanPin.version} for this machine ($system), so nothing was installed" >&2; exit 1 ;; esac`,
    'work="$(command -p mktemp -d)"',
    "trap 'command -p rm -rf \"$work\"' EXIT",
    `case "$system" in MINGW* | MSYS*) curl="$(command -p cygpath -u -S)/curl.exe" ;; *) curl="$(command -p -v curl)" || { echo "there is no curl in the system's folders, so nothing was installed" >&2; exit 1; } ;; esac`,
    `"$curl" --proto '=https' --tlsv1.2 -sSfL -o "$work/$archive" "https://github.com/leanprover/elan/releases/download/v${elanPin.version}/$archive"`,
    'sum="$(command -p sha256sum "$work/$archive" 2>/dev/null || command -p shasum -a 256 "$work/$archive")"',
    `[ "\${sum%% *}" = "$pinned" ] || { echo "$archive has SHA-256 \${sum%% *}, not the $pinned pdd-kit pins, so nothing was installed" >&2; exit 1; }`,
    'command -p mkdir "$work/elan"',
    'case "$archive" in *.zip) command -p unzip -oq "$work/$archive" -d "$work/elan" ;; *) command -p tar -xzf "$work/$archive" -C "$work/elan" ;; esac',
    'init="$work/elan/elan-init"',
    '[ -f "$init" ] || init="$init.exe"',
    '"$init" -y --default-toolchain none',
    `[ -z "\${GITHUB_PATH:-}" ] || command -p printf '%s\\n' "\${ELAN_HOME:-$HOME/.elan}/bin" >> "$GITHUB_PATH"`,
  ];
}
