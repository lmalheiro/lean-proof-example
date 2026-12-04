#!/usr/bin/env bash
# Installs the tools needed to regenerate the Lean model from the Rust code.
#
#  1. Downloads the pinned Aeneas release into .tools/aeneas/ and checks its
#     SHA-256. The release bundles the `aeneas` binary, a matching `charon`,
#     and the Aeneas Lean library.
#  2. Installs the Rust nightly toolchain that this Charon build links against.
#
# Only checking the proofs does not need any of this, just Lean (via elan):
#   cd proofs && lake exe cache get && lake build
set -euo pipefail

# Keep this tag in sync with the `rev` of the aeneas dependency in
# proofs/lakefile.toml, so the generated code and the Lean library match.
AENEAS_TAG="nightly-2026.12.02-c5d8af8"
# The toolchain pinned by the bundled `rust-toolchain` file.
RUST_NIGHTLY="nightly-2026-11-25"

case "$(uname -s)-$(uname -m)" in
  Linux-x86_64)
    ASSET="aeneas-linux-x86_64.tar.gz"
    SHA256="626a14da2fae9a0e6e17a3db8c7b9666cbcb0630bbfbc9cfe55d6042fa9b34d1" ;;
  Linux-aarch64)
    ASSET="aeneas-linux-aarch64.tar.gz"
    SHA256="c8c32636f8aacd99e3bbbe24163b5e6afe852b0c92d26ee5390e5803485e90ee" ;;
  Darwin-arm64)
    ASSET="aeneas-macos-aarch64.tar.gz"
    SHA256="618f2d5919a41efdb3996cd811e4c67c8712002a4d2278ac7e8d818ab9a75140" ;;
  *)
    echo "No prebuilt Aeneas release for $(uname -s)-$(uname -m)." >&2
    echo "Build it from source: https://github.com/AeneasVerif/aeneas" >&2
    exit 1 ;;
esac

ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
DEST="$ROOT/.tools/aeneas"

if [[ -f "$DEST/VERSION" && "$(cat "$DEST/VERSION")" == "$AENEAS_TAG" ]]; then
  echo "Aeneas $AENEAS_TAG is already in $DEST"
else
  TMP="$(mktemp -d)"
  trap 'rm -rf "$TMP"' EXIT
  URL="https://github.com/AeneasVerif/aeneas/releases/download/$AENEAS_TAG/$ASSET"
  echo "Downloading $URL"
  curl -fL --progress-bar -o "$TMP/$ASSET" "$URL"
  if command -v sha256sum >/dev/null; then
    ACTUAL="$(sha256sum "$TMP/$ASSET" | cut -d' ' -f1)"
  else
    ACTUAL="$(shasum -a 256 "$TMP/$ASSET" | cut -d' ' -f1)"
  fi
  if [[ "$ACTUAL" != "$SHA256" ]]; then
    echo "Checksum mismatch for $ASSET: expected $SHA256, got $ACTUAL" >&2
    exit 1
  fi
  rm -rf "$DEST"
  mkdir -p "$DEST"
  tar -xzf "$TMP/$ASSET" -C "$DEST"
  echo "$AENEAS_TAG" > "$DEST/VERSION"
  echo "Installed Aeneas $AENEAS_TAG in $DEST"
fi

echo "Installing Rust $RUST_NIGHTLY (used by Charon)"
rustup toolchain install "$RUST_NIGHTLY" --profile minimal \
  --component rustc-dev,llvm-tools,rust-src,miri
