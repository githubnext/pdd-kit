#!/usr/bin/env bash
# Stages the Gobra family's tool folders, laid out as scripts/tools/README.md says, for pack-zip.mjs to pack:
#
#   PLATFORM=<platform key> OUT=<folder> scripts/tools/gobra/build.sh
#     gobra-z3 for that platform: $OUT/gobra-z3-<version>-<platform>/ and its .inputs.json. win32-arm64 has no row of
#     its own because temurin-jre ships no Windows on Arm JRE, so win32-arm64 is served the win32-x64 archives.
#   PLATFORM=any OUT=<folder> scripts/tools/gobra/build.sh
#     gobra fat jar (`gobra.jar`), built from the pinned viperproject/gobra commit with pinned ANTLR and sbt:
#     $OUT/gobra-<commit>/ and its .inputs.json.
set -euo pipefail

root=$(cd "$(dirname "${BASH_SOURCE[0]}")/../../.." && pwd)
: "${PLATFORM:?set PLATFORM to a platform key or any}" "${OUT:?set OUT to the folder to stage into}"
if command -v cygpath >/dev/null; then OUT="$(cygpath -u "$OUT")"; fi
mkdir -p "$OUT"
OUT=$(cd "$OUT" && pwd)

native() { if command -v cygpath >/dev/null; then cygpath -w "$1"; else printf '%s' "$1"; fi; }

pin() {
  # shellcheck disable=SC2016
  node --input-type=module -e '
    import { pathToFileURL } from "node:url";
    const m = await import(pathToFileURL(process.argv[1]).href);
    const value = process.argv[2].split(".").reduce((data, key) => data[key], m);
    if (typeof value !== "string" || !value) throw new Error("Missing pin: " + process.argv[2]);
    process.stdout.write(value);
  ' "$root/packages/core/src/backends/gobra-kit/pin-data.ts" "$1"
}

# shellcheck disable=SC1003
sha256_of() { (sha256sum "$1" 2>/dev/null || shasum -a 256 "$1") | cut -d' ' -f1 | tr -d '\\'; }

fetch() {
  curl -q -sSfL --retry 3 --proto '=https' --tlsv1.2 -o "$1.part" "$2"
  local found
  found=$(sha256_of "$1.part")
  if [ "$found" != "$3" ]; then
    echo "$2 has SHA-256 $found, not the pinned $3" >&2
    rm -f "$1.part"
    exit 1
  fi
  mv "$1.part" "$1"
}

describe() {
  # shellcheck disable=SC2016
  node -e '
    const [folder, tool, version, platform, inputs] = process.argv.slice(1);
    const fs = require("node:fs");
    const build = { tool, version, platform: JSON.parse(platform), inputs: JSON.parse(inputs), uses: [] };
    fs.writeFileSync(`${folder}/pdd-kit-build.json`, `${JSON.stringify(build, null, 2)}\n`);
    fs.writeFileSync(`${folder}.inputs.json`, `${JSON.stringify({ inputs: build.inputs, uses: build.uses }, null, 2)}\n`);
  ' "$1" "$2" "$3" "$4" "$5"
}

z3_url() { pin "gobraZ3Pin.archives.$PLATFORM.url"; }

fetch_z3() {
  local url
  url=$(z3_url)
  fetch "$1/${url##*/}" "$url" "$(pin "gobraZ3Pin.archives.$PLATFORM.sha256")"
}

stage_z3() {
  local version url sha file work unpacked bin stage exe
  version=$(pin gobraZ3Pin.version)
  url=$(z3_url)
  sha=$(pin "gobraZ3Pin.archives.$PLATFORM.sha256")
  file="$1/${url##*/}"
  work=$(mktemp -d)
  node "$root/packages/core/scripts/image-unpack.mjs" unzip "$(native "$file")" "$(native "$work")"
  unpacked=$(find "$work" -mindepth 1 -maxdepth 1 -type d | head -n 1)
  [ -n "$unpacked" ] || { echo "$url unpacked no top-level folder" >&2; exit 1; }
  case "$PLATFORM" in win32-*) exe="z3.exe" ;; *) exe="z3" ;; esac
  bin="$unpacked/bin/$exe"
  [ -f "$bin" ] || { echo "$url holds no bin/$exe" >&2; exit 1; }
  stage="$OUT/gobra-z3-$version-$PLATFORM"
  rm -rf "$stage" "$stage.inputs.json"
  mkdir -p "$stage/bin" "$stage/licenses/gobra-z3"
  cp "$bin" "$stage/bin/$exe"
  chmod 0755 "$stage/bin/$exe"
  for lib in "$unpacked"/bin/*.dll "$unpacked"/bin/*.so* "$unpacked"/bin/*.dylib; do
    [ -e "$lib" ] || continue
    cp "$lib" "$stage/bin/"
  done
  cp "$unpacked/LICENSE.txt" "$stage/licenses/gobra-z3/LICENSE.txt"
  local z3_ver
  z3_ver=$("$stage/bin/$exe" --version)
  [[ "$z3_ver" == "Z3 version $version "* ]] || { echo "$stage/bin/$exe does not report Z3 $version" >&2; exit 1; }
  rm -rf "$work"
  describe "$stage" gobra-z3 "$version" "\"$PLATFORM\"" "[{\"name\":\"gobra-z3\",\"url\":\"$url\",\"sha256\":\"$sha\"}]"
  echo "staged $stage"
}

build_gobra() {
  local version commit repo antlr_url antlr_sha sbt_url sbt_sha work src sbt_home antlr_jar jar stage javac_ver
  local z3_java_url z3_java_sha z3_java_jar
  local -a sbt_opts
  version=$(pin gobraPin.version)
  commit=$(pin gobraPin.commit)
  repo=$(pin gobraPin.repository)
  antlr_url=$(pin gobraPin.antlr.url)
  antlr_sha=$(pin gobraPin.antlr.sha256)
  sbt_url=$(pin gobraPin.sbt.url)
  sbt_sha=$(pin gobraPin.sbt.sha256)
  z3_java_url=$(pin gobraPin.z3Java.url)
  z3_java_sha=$(pin gobraPin.z3Java.sha256)

  work=$(mktemp -d)
  trap 'rm -rf "$work"' RETURN
  antlr_jar="$work/antlr-complete.jar"
  z3_java_jar="$work/${z3_java_url##*/}"
  fetch "$z3_java_jar" "$z3_java_url" "$z3_java_sha"
  fetch "$antlr_jar" "$antlr_url" "$antlr_sha"
  fetch "$work/sbt.tgz" "$sbt_url" "$sbt_sha"
  mkdir -p "$work/sbt-dist"
  tar --no-same-owner -xzf "$work/sbt.tgz" -C "$work/sbt-dist"
  sbt_home="$work/sbt-dist/sbt"
  [ -x "$sbt_home/bin/sbt" ] || { echo "$sbt_url holds no sbt/bin/sbt" >&2; exit 1; }

  if [ -n "${JAVA_HOME_21_X64:-}" ] && [ -x "$JAVA_HOME_21_X64/bin/javac" ]; then
    export JAVA_HOME="$JAVA_HOME_21_X64"
    export PATH="$JAVA_HOME/bin:$PATH"
  elif [ -n "${JAVA_HOME_21_ARM64:-}" ] && [ -x "$JAVA_HOME_21_ARM64/bin/javac" ]; then
    export JAVA_HOME="$JAVA_HOME_21_ARM64"
    export PATH="$JAVA_HOME/bin:$PATH"
  fi
  command -v javac >/dev/null || { echo "building gobra.jar requires JDK 21 (javac not found)" >&2; exit 1; }
  javac_ver=$(javac -version 2>&1 || true)
  grep -Eq '^javac 21\.' <<<"$javac_ver" || { echo "building gobra.jar requires JDK 21 (found: $javac_ver)" >&2; exit 1; }

  src="$work/gobra"
  git init -q "$src"
  git -C "$src" remote add origin "$repo"
  git -C "$src" fetch --depth 1 origin "$commit"
  git -C "$src" checkout --detach -q "$commit"
  git -C "$src" submodule update --init --recursive --depth 1

  # Pre-configure genparser.sh with our SHA-256-verified ANTLR jar so sbt compile downloads nothing from antlr.org.
  printf '%s\n' "$antlr_jar" > "$src/genparser.config"
  mkdir -p "$work/sbt-global" "$work/ivy2" "$work/coursier" "$work/sbt-boot"
  sbt_opts=(
    -Dsbt.global.base="$work/sbt-global"
    -Dsbt.ivy.home="$work/ivy2"
    -Dsbt.boot.directory="$work/sbt-boot"
    -Dcoursier.cache="$work/coursier"
    -Dpdd.z3.url="$z3_java_url"
    -Dpdd.z3.jar="$z3_java_jar"
  )
  # Coursier probes `from` URLs with HTTP HEAD even in offline mode. Point Silicon at the verified copy in both phases.
  cat > "$src/pdd-prefetch.sbt" <<'EOF'
LocalProject("silicon") / libraryDependencies ~= { deps =>
  deps.map {
    case dep if dep.organization == "com.microsoft.z3" =>
      val jars = dep.explicitArtifacts
      require(jars.size == 1 && jars.head.url.exists(_.toString == sys.props("pdd.z3.url")), "Unexpected Silicon Z3 dependency")
      dep.withExplicitArtifacts(Vector(jars.head.withUrl(Some(file(sys.props("pdd.z3.jar")).toURI.toURL))))
    case dep => dep
  }
}

lazy val pddPrefetchAll = taskKey[Unit]("Fetch dependencies and Scala compiler bridges for every loaded project")
pddPrefetchAll := {
  val _ = update.all(ScopeFilter(inAnyProject)).value
  val __ = (Compile / scalaCompilerBridgeBinaryJar).all(ScopeFilter(inAnyProject)).value
}
EOF
  (cd "$src" && COURSIER_CACHE="$work/coursier" "$sbt_home/bin/sbt" "${sbt_opts[@]}" -batch pddPrefetchAll)
  (cd "$src" && COURSIER_CACHE="$work/coursier" offline env COURSIER_MODE=offline "$sbt_home/bin/sbt" "${sbt_opts[@]}" -batch "set every offline := true" assembly)

  jar="$src/target/scala-2.13/gobra.jar"
  [ -f "$jar" ] || { echo "sbt assembly did not produce $jar" >&2; exit 1; }

  stage="$OUT/gobra-$version"
  rm -rf "$stage" "$stage.inputs.json"
  mkdir -p "$stage/licenses/gobra"
  cp "$jar" "$stage/gobra.jar"
  cp "$src/LICENSE" "$stage/licenses/gobra/LICENSE"
  cp "$src/viperserver/LICENSE" "$stage/licenses/gobra/ViperServer.txt"
  cp "$src/viperserver/carbon/LICENSE.txt" "$stage/licenses/gobra/Carbon.txt"
  cp "$src/viperserver/silicon/LICENSE.txt" "$stage/licenses/gobra/Silicon.txt"
  cp "$src/viperserver/silicon/silver/LICENSE.txt" "$stage/licenses/gobra/Silver.txt"
  cp -R "$src/viperserver/docs/licenses" "$stage/licenses/gobra/viperserver"
  cp -R "$src/viperserver/silicon/docs/licenses" "$stage/licenses/gobra/silicon"
  printf 'Gobra built from %s at commit %s (MPL-2.0; see LICENSE for Public Domain and Go Authors BSD-3-Clause exceptions).\n' \
    "$repo" "$commit" > "$stage/licenses/gobra/SOURCE.txt"
  git -C "$src" submodule status --recursive >> "$stage/licenses/gobra/SOURCE.txt"
  describe "$stage" gobra "$version" null "[{\"name\":\"gobra\",\"repository\":\"$repo\",\"commit\":\"$commit\"},{\"name\":\"antlr\",\"url\":\"$antlr_url\",\"sha256\":\"$antlr_sha\"},{\"name\":\"sbt\",\"url\":\"$sbt_url\",\"sha256\":\"$sbt_sha\"},{\"name\":\"z3-java\",\"url\":\"$z3_java_url\",\"sha256\":\"$z3_java_sha\"}]"
  echo "staged $stage"
}

offline() {
  case "$(uname -s)" in
    Linux)
      if unshare -rn true 2>/dev/null; then
        echo "staging with no network: unshare -rn"
        unshare -rn "$@"
      elif sudo -n unshare -n -S "$(id -u)" -G "$(id -g)" true 2>/dev/null; then
        echo "staging with no network: sudo unshare -n as $(id -un)"
        sudo -n unshare -n -- setpriv --reuid="$(id -u)" --regid="$(id -g)" --init-groups --no-new-privs -- env "PATH=$PATH" "HOME=$HOME" "PLATFORM=$PLATFORM" "OUT=$OUT" "JAVA_HOME=${JAVA_HOME:-}" "COURSIER_CACHE=${COURSIER_CACHE:-}" "$@"
      else
        echo "neither unshare -rn nor sudo unshare -n works here, so staging cannot run offline" >&2
        exit 1
      fi
      ;;
    *)
      [ "$PLATFORM" != any ] || { echo "build gobra.jar on Linux with a private network namespace" >&2; exit 1; }
      "$@"
      ;;
  esac
}

case "$PLATFORM" in
  any | linux-x64 | linux-arm64 | darwin-arm64 | darwin-x64 | win32-x64) ;;
  *) echo "PLATFORM=$PLATFORM is not supported by gobra build.sh" >&2; exit 2 ;;
esac

if [ "${1:-}" = stage-z3 ]; then
  stage_z3 "$2"
  exit 0
fi

if [ "$PLATFORM" = any ]; then
  build_gobra
  exit 0
fi

inputs=$(mktemp -d)
trap 'rm -rf "$inputs"' EXIT
fetch_z3 "$inputs"
offline bash "${BASH_SOURCE[0]}" stage-z3 "$inputs"
