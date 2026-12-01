#!/bin/sh
set -eu
if [ "$#" -ne 1 ]; then
  printf 'Usage: %s /path/to/built/formal-conjectures\n' "$0" >&2
  exit 2
fi
source_dir=$(cd "$(dirname "$0")" && pwd)
fc=$(cd "$1" && pwd)
if ! command -v lake >/dev/null 2>&1; then
  PATH="$HOME/.elan/bin:$PATH"
  export PATH
fi
fc_pin=9097e2f90e66d2f6244209cb1c07f7120d17ec53
r2_blob=c5f40fc45e3bbb0fe864d5dab587d9088818cec6
r2_file=OMAReductions/R_Erdos1052_erdos_1052_R2.lean
if [ "$(git -C "$fc" rev-parse HEAD)" != "$fc_pin" ]; then
  printf 'Expected Formal Conjectures commit %s\n' "$fc_pin" >&2
  exit 1
fi
if [ "$(git hash-object "$source_dir/$r2_file")" != "$r2_blob" ]; then
  printf 'Expected registered R2 Git blob %s\n' "$r2_blob" >&2
  exit 1
fi
scratch=$(mktemp -d "${TMPDIR:-/tmp}/erdos1052-replay.XXXXXXXX")
trap 'rm -rf "${scratch:?}"' EXIT
mkdir -p "$scratch/OMAReductions"
cp "$source_dir/$r2_file" "$scratch/$r2_file"
cp "$source_dir"/*.lean "$scratch/"
cd "$fc"
lake env sh -eu -c '
  cd "$1"
  export LEAN_PATH="$PWD:$LEAN_PATH"
  lean --version
  lean -o "${2%.lean}.olean" "$2"
  for module in Residual Conflicts Core625 Reconstruction Examples FiniteSlice; do
    lean -DwarningAsError=true -o "$module.olean" "$module.lean"
  done
' replay "$scratch" "$r2_file"
