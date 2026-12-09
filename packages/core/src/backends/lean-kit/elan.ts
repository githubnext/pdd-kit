import { readFile, stat } from "node:fs/promises";
import { homedir } from "node:os";
import { isAbsolute, join } from "node:path";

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
 * from `release` with the system's own curl (`command -p`, and Windows' own curl under Git for Windows), reading no
 * curl configuration file (`--disable`, which curl takes only as its first argument), over https, and
 * compare its SHA-256 with the pin before anything else reads it. They expect `$work`, a folder of the script's own.
 */
function checkedDownload(what: string, release: string, archives: Readonly<Record<Target, { file: string; sha256: string }>>): string[] {
  const rows = targets.map(([target, patterns]) => `${patterns}) archive=${archives[target].file} pinned=${archives[target].sha256} ;;`);
  return [
    `case "$system" in ${rows.join(" ")} *) echo "pdd-kit pins no archive of ${what} for this machine ($system), so nothing was installed" >&2; exit 1 ;; esac`,
    `case "$system" in MINGW* | MSYS*) curl="$(command -p cygpath -u -S)/curl.exe" ;; *) curl="$(command -p -v curl)" || { echo "there is no curl in the system's folders, so nothing was installed" >&2; exit 1; } ;; esac`,
    `"$curl" --disable --proto '=https' --tlsv1.2 -sSfL -o "$work/$archive" "${release}/$archive"`,
    'sum="$(command -p sha256sum "$work/$archive" 2>/dev/null || command -p shasum -a 256 "$work/$archive")"',
    `[ "\${sum%% *}" = "$pinned" ] || { echo "$archive has SHA-256 \${sum%% *}, not the $pinned pdd-kit pins, so nothing was installed" >&2; exit 1; }`,
  ];
}

const system = 'system="$(command -p uname -s)-$(command -p uname -m)"';

/** A `case` pattern for an absolute path, as elan on Linux, macOS or Windows reads one. */
const absolutePath = "/* | [A-Za-z]:[/\\\\]*";

/**
 * The lines that settle the elan home and export it as ELAN_HOME, so every later line and every elan and lake they run
 * use the one folder these lines checked. elan 4.4.0 joins a present ELAN_HOME, an empty one included, to the folder each
 * of its commands runs in (`elan_home`, src/elan-utils/src/utils.rs), so a relative or empty one names a different folder
 * in each Lake package. With no ELAN_HOME the home is `$HOME/.elan`. They stop on an ELAN_HOME that is set but empty or
 * isn't absolute, on a HOME that isn't absolute when ELAN_HOME isn't set, and on a home with a control character, which a
 * GITHUB_PATH line can't carry.
 */
function elanHomeLines(): string[] {
  const refuse = (what: string) => `{ command -p printf '%s\\n' "${what}, so elan didn't run and downloaded nothing: set ELAN_HOME to an absolute path" >&2; exit 1; }`;
  return [
    `if [ -z "\${ELAN_HOME+set}" ]; then case "\${HOME:-}" in ${absolutePath}) ELAN_HOME="$HOME/.elan" ;; *) ${refuse("ELAN_HOME isn't set and HOME isn't an absolute path")} ;; esac; fi`,
    `case "$ELAN_HOME" in *[[:cntrl:]]*) ${refuse("ELAN_HOME holds a control character")} ;; "") ${refuse("ELAN_HOME is set but empty, which elan reads as the folder each command runs in")} ;; ${absolutePath}) ;; *) ${refuse("ELAN_HOME isn't an absolute path, and elan reads a relative one from the folder each command runs in")} ;; esac`,
    "export ELAN_HOME",
  ];
}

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
    ...elanHomeLines(),
    system,
    'work="$(command -p mktemp -d)"',
    "trap 'command -p rm -rf \"$work\"' EXIT",
    ...checkedDownload(`elan ${elanPin.version}`, `https://github.com/leanprover/elan/releases/download/v${elanPin.version}`, elanPin.archives),
    'command -p mkdir "$work/elan"',
    'case "$archive" in *.zip) command -p unzip -oq "$work/$archive" -d "$work/elan" ;; *) command -p tar -xzf "$work/$archive" -C "$work/elan" ;; esac',
    'init="$work/elan/elan-init"',
    '[ -f "$init" ] || init="$init.exe"',
    '"$init" -y --default-toolchain none',
    'bin="$ELAN_HOME/bin"',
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
 * one toolchain folder, which must hold `bin/lean`, into place. A toolchain folder already there is left as it is, and so
 * is everything in it. When another process makes it in the moment between the run's look and its `mv`, the run's folder
 * lands inside it, and the run takes out only that folder: the one whose device and inode it recorded before the `mv`.
 * It runs no elan, so it needs none on PATH. It is one command a line, so `.join("\n")` is the script.
 */
export function leanToolchainInstallLines(): string[] {
  return [
    "set -eu",
    ...elanHomeLines(),
    'toolchains="$ELAN_HOME/toolchains"',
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
    'identity() { command -p stat -c %d:%i "$1" 2>/dev/null || command -p stat -f %d:%i "$1" 2>/dev/null || :; }',
    'unpacked="$(identity "$1")"',
    `[ -n "$unpacked" ] || { command -p printf '%s\\n' "the unpacked toolchain folder's device and inode can't be read, so nothing was installed" >&2; exit 1; }`,
    '[ -e "$dest" ] || command -p mv "$1" "$dest"',
    '[ "$(identity "$dest/${1##*/}")" != "$unpacked" ] || command -p rm -rf "$dest/${1##*/}"',
  ];
}


/**
 * The shell lines that let elan run only the pinned Lean toolchain, never one it would download. elan 4.4.0 downloads
 * any toolchain it selects that isn't installed, with no checksum and no setting that turns that off
 * (`Cfg::find_override_toolchain_or_default`, src/elan/config.rs, and `Toolchain::install_from_dist_if_not_installed`,
 * src/elan/toolchain.rs). So these lines settle the elan home as `elanHomeLines` does and export it, stop unless the
 * pinned toolchain is installed there, then export `ELAN_TOOLCHAIN` naming it, which elan takes before any directory
 * override or lean-toolchain file (`Cfg::find_override`). The commands after them run lean and lake only through that
 * toolchain, in that home.
 */
export function pinnedLeanLines(): string[] {
  return [
    ...elanHomeLines(),
    `lean_home="$ELAN_HOME/toolchains/${elanToolchainFolder(leanToolchainPin.toolchain)}"`,
    `[ -f "$lean_home/bin/lean" ] || [ -f "$lean_home/bin/lean.exe" ] || { command -p printf '%s\\n' "Lean ${leanToolchainPin.version} isn't where elan finds it ($lean_home), so elan didn't run and downloaded nothing: install it with PDD Kit's pinned Lean install first" >&2; exit 1; }`,
    `ELAN_TOOLCHAIN=${leanToolchainPin.toolchain}`,
    "export ELAN_TOOLCHAIN",
  ];
}

/** The toolchain names a refusal prints as they are: any other text a lean-toolchain holds is the repository's, never printed. */
const toolchainName = /^leanprover\/lean4:v[0-9]+\.[0-9]+\.[0-9]+(-rc[0-9]+)?$/;

/**
 * The shell lines that stop unless the Lake package in the current folder names the pinned toolchain in its
 * lean-toolchain, so a package that asks for another toolchain is never built with the pinned one in its place, nor
 * handed to elan to download. The refusal prints what the file names only when it is a toolchain name
 * (`toolchainName`), and the folder with its control characters taken out, so a repository's text can't start a line of
 * its own in a CI log.
 */
export function pinnedLeanPackageLines(): string[] {
  const refusal = (says: string) => `command -p printf '%s\\n' "$here/lean-toolchain ${says}, the toolchain PDD Kit pins and checks, so elan didn't run and downloaded nothing: name ${leanToolchainPin.toolchain} there" >&2`;
  return [
    `named="$(command -p sed -n '1s/[[:space:]]*$//p' lean-toolchain 2>/dev/null || :)"`,
    `[ "$named" = ${leanToolchainPin.toolchain} ] || { here="$(pwd | command -p tr -d '[:cntrl:]')"; if command -p printf '%s\\n' "$named" | command -p grep -Eqx '${toolchainName.source.slice(1, -1).replaceAll("\\/", "/")}'; then ${refusal(`names $named, not ${leanToolchainPin.toolchain}`)}; else ${refusal(`doesn't name ${leanToolchainPin.toolchain}`)}; fi; exit 1; }`,
  ];
}

/**
 * The elan home, as `elanHomeLines` settles it from `env`, with the pinned toolchain installed there: `env` with
 * ELAN_HOME the absolute home checked and ELAN_TOOLCHAIN naming the pinned toolchain, for every lake or lean run, so elan
 * and the check can't name two folders. Or why elan mustn't run.
 */
export async function pinnedLeanInstalled(env: NodeJS.ProcessEnv = process.env): Promise<PinnedLean> {
  const home = env.ELAN_HOME ?? (env.HOME ? join(env.HOME, ".elan") : join(homedir(), ".elan"));
  const refuse = (what: string) => ({ problem: `${what}, so elan didn't run and downloaded nothing: set ELAN_HOME to an absolute path` });
  if (env.ELAN_HOME === undefined && !isAbsolute(home)) return refuse("ELAN_HOME isn't set and HOME isn't an absolute path");
  if (/[\x00-\x1f\x7f]/.test(home)) return refuse("ELAN_HOME holds a control character");
  if (home === "") return refuse("ELAN_HOME is set but empty, which elan reads as the folder each command runs in");
  if (!isAbsolute(home)) return refuse("ELAN_HOME isn't an absolute path, and elan reads a relative one from the folder each command runs in");
  const folder = join(home, "toolchains", elanToolchainFolder(leanToolchainPin.toolchain));
  const installed = async (name: string) => (await stat(join(folder, "bin", name)).catch(() => undefined))?.isFile() === true;
  if (!await installed("lean") && !await installed("lean.exe")) {
    return { problem: `Lean ${leanToolchainPin.version} isn't where elan finds it (${folder}), so elan didn't run and downloaded nothing: install it with PDD Kit's pinned Lean install first` };
  }
  return { env: { ...env, ELAN_HOME: home, ELAN_TOOLCHAIN: leanToolchainPin.toolchain } };
}

/** How lake or lean may run, as `pinnedLeanInstalled` and `pinnedLeanEnvironment` say: the environment to run them with, or why not. */
export type PinnedLean = { env: NodeJS.ProcessEnv & { ELAN_HOME: string; ELAN_TOOLCHAIN: string } } | { problem: string };

/**
 * The environment to run lake or lean with in the Lake package at `dir`, as `pinnedLeanLines` and
 * `pinnedLeanPackageLines` allow it: `pinnedLeanInstalled`'s, once the package's lean-toolchain names the pinned
 * toolchain. Or why elan mustn't run there. Like the shell lines, it prints what the file names only when it is a
 * toolchain name, and the path with its control characters taken out.
 */
export async function pinnedLeanEnvironment(dir: string, env: NodeJS.ProcessEnv = process.env): Promise<PinnedLean> {
  const file = join(dir, "lean-toolchain");
  const named = (await readFile(file, "utf8").catch(() => "")).split("\n")[0]!.trimEnd();
  if (named !== leanToolchainPin.toolchain) {
    const shown = file.replace(/[\x00-\x1f\x7f]/g, "");
    const says = toolchainName.test(named) ? `names ${named}, not ${leanToolchainPin.toolchain}` : `doesn't name ${leanToolchainPin.toolchain}`;
    return { problem: `${shown} ${says}, the toolchain PDD Kit pins and checks, so elan didn't run and downloaded nothing: name ${leanToolchainPin.toolchain} there` };
  }
  return pinnedLeanInstalled(env);
}
