#!/usr/bin/env bash
# Installs the Rust that .github/rust/rust-toolchain.toml pins and makes it the default, with the runner's own rustup.
# Any arguments go to `rustup toolchain install`, such as `--component clippy`.
set -euo pipefail
pin="$(dirname "${BASH_SOURCE[0]}")/../rust/rust-toolchain.toml"
channel="$(sed -n 's/^channel = "\([0-9][0-9]*\.[0-9][0-9]*\.[0-9][0-9]*\)"[[:space:]]*$/\1/p' "$pin")"
[ -n "$channel" ] || { echo "::error::$pin names no exact Rust version, such as channel = \"1.101.0\""; exit 1; }
rustup toolchain install "$channel" --profile minimal --no-self-update "$@"
rustup default "$channel"
