#!/usr/bin/env bash
# Builds PAL's archive for PLATFORM into OUT (see scripts/tools/README.md). PAL's Pulse library is checked with the
# pinned F* release's archive for this platform, taken from ZIPS. On Linux the build runs after the fetch, in a network
# namespace of its own, so it can't download anything.
set -euo pipefail
here="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
: "${PLATFORM:?}" "${OUT:?}" "${ZIPS:?}"
# Under Git Bash the workflow's folders arrive as Windows paths (D:\a\_temp/out), which tar reads as a remote host.
if command -v cygpath >/dev/null; then
  OUT="$(cygpath -u "$OUT")"; ZIPS="$(cygpath -u "$ZIPS")"
  [ -z "${BUILD_CACHE:-}" ] || BUILD_CACHE="$(cygpath -u "$BUILD_CACHE")"
  export OUT ZIPS BUILD_CACHE
fi
[ "$PLATFORM" != any ] || exit 0
eval "$(node "$here/pins.mjs" "$(cd "$here/../../.." && pwd)" "$PLATFORM")"
zip="$ZIPS/fstar-$FSTAR_VERSION-$PLATFORM.zip"
[ -e "$zip" ] || { echo "PAL's build needs $zip, the F* it checks its library with" >&2; exit 1; }
FSTAR_HOME="$(mktemp -d)/fstar"
bash "$here/../unzip.sh" "$zip" "$FSTAR_HOME"
export FSTAR_HOME
case "$PLATFORM" in
  win32-x64) exec bash "$here/build-win32.sh" ;;
  darwin-*)
    echo "build.sh: macOS has no network namespace; the build itself downloads nothing (cargo --offline)"
    exec bash "$here/build-unix.sh" ;;
  linux-*)
    WORK="$(mktemp -d)"; export WORK
    PHASE=fetch bash "$here/build-unix.sh"
    if sudo -n true 2>/dev/null && command -v unshare >/dev/null; then
      echo "build.sh: building in a network namespace with no network"
      exec sudo -E unshare -n -- sudo -E -u "$(id -un)" env "PATH=$PATH" "HOME=$HOME" PHASE=build bash "$here/build-unix.sh"
    fi
    echo "build.sh: no sudo for a network namespace here; the build itself downloads nothing (cargo --offline)"
    PHASE=build exec bash "$here/build-unix.sh" ;;
  *) echo "build.sh: no PAL build for $PLATFORM" >&2; exit 1 ;;
esac
