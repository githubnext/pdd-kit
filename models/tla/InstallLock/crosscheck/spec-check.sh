#!/bin/sh
# The InstallLock spec's check, for spec mutation testing and for reviewers: TLC passes every configuration in
# models/tla/InstallLock, and gives a counterexample for every refuted claim in InstallLockSpots.tla, on POSIX and on
# Windows: Refuted* are stories the model must allow; RefutedNoDrain* are the guarantees, which the lock without its
# drains breaks; RefutedNoKillOnClose* is OneInstallWrites on Windows when a job's processes may still write after its
# last handle closed. Exits 0 only when all hold. Needs java on PATH and the network for the first TLC run: TLC runs
# through pdd-kit's own wrapper, which installs the pinned TLA+ tools into this check's own scratch home, never the
# caller's. At most 8 TLC runs go at once, each with a 2 GB heap and its own Java temporary folder.
set -u
here=$(cd "$(dirname "$0")/.." && pwd)
root=$(cd "$here/../../.." && pwd)
work=$(mktemp -d) || exit 1
trap 'rm -rf "$work"' EXIT
mkdir -p "$work/home" "$work/tools" "$work/config" "$work/cache"
HOME="$work/home" PDD_KIT_TOOLS_HOME="$work/tools" XDG_CONFIG_HOME="$work/config" XDG_CACHE_HOME="$work/cache"
export HOME PDD_KIT_TOOLS_HOME XDG_CONFIG_HOME XDG_CACHE_HOME
cp "$here"/*.tla "$work"/
run() {
  expected=$1 cfg=$2 spec=$3 name=$4
  mkdir -p "$work/tmp-$name"
  verdict=$(JAVA_TOOL_OPTIONS="-Xmx2g -Djava.io.tmpdir=$work/tmp-$name" node "$root/bin/pdd-kit.mjs" tool tla tlc --config "$cfg" "$work/$spec" -workers 2 2>&1 | head -n 1 | cut -d: -f1)
  if [ "$verdict" = "$expected" ]; then echo "ok $name: $verdict" > "$work/result-$name"
  else echo "FAIL $name: expected $expected, got $verdict" > "$work/result-$name"; fi
}
running=0
throttle() {
  running=$((running + 1))
  if [ "$running" -ge 8 ]; then wait; running=0; fi
}
: > "$work/expected"
# The committed configurations one at a time, so the first installs the TLA+ tools before any other TLC run starts.
for cfg in "$here"/*.cfg; do
  base=$(basename "$cfg" .cfg)
  echo "$base" >> "$work/expected"
  cp "$cfg" "$work/"
  run PASS "$work/$base.cfg" "$base.tla" "$base"
done
for windows in FALSE TRUE; do
  for name in $(grep -o '^Refuted[A-Za-z]*' "$here/InstallLockSpots.tla"); do
    kill=TRUE
    case "$name" in
      RefutedNoKillOnClose*) [ "$windows" = TRUE ] || continue; kill=FALSE; spec=Spec ;;
      RefutedNoDrain*) spec=NoDrainSpec ;;
      *) spec=Spec ;;
    esac
    run_name="$name-windows-$windows"
    echo "$run_name" >> "$work/expected"
    printf 'CONSTANTS\n    Procs = {p1, p2, p3}\n    Windows = %s\n    KillOnClose = %s\nSPECIFICATION %s\nINVARIANT %s\nCHECK_DEADLOCK FALSE\n' "$windows" "$kill" "$spec" "$name" > "$work/$run_name.cfg"
    run COUNTEREXAMPLE "$work/$run_name.cfg" InstallLockSpots.tla "$run_name" &
    throttle
  done
done
wait
status=0
while read -r name; do
  if [ -f "$work/result-$name" ]; then cat "$work/result-$name"; else echo "FAIL $name: no result"; fi
  grep -q '^ok' "$work/result-$name" 2>/dev/null || status=1
done < "$work/expected"
exit "$status"
