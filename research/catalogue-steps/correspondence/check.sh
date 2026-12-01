#!/bin/sh
set -eu
if [ "$#" -ne 1 ]; then
  printf 'Usage: %s /path/to/built/formal-conjectures\n' "$0" >&2
  exit 2
fi
here=$(cd "$(dirname "$0")" && pwd)
fc=$(cd "$1" && pwd)
if ! command -v lake >/dev/null 2>&1; then
  PATH="$HOME/.elan/bin:$PATH"
  export PATH
fi
pin=9097e2f90e66d2f6244209cb1c07f7120d17ec53
[ "$(git -C "$fc" rev-parse HEAD)" = "$pin" ] || { printf 'Expected FC revision %s\n' "$pin" >&2; exit 1; }
scratch=$(mktemp -d "${TMPDIR:-/tmp}/erdos723-correspondence.XXXXXXXX")
trap 'rm -rf "${scratch:?}"' EXIT
cp -R "$here/OMAReductions" "$here/Incidence.lean" "$here/Parity.lean" "$scratch/"
cd "$fc"
lake env sh -eu -c '
  cd "$1"
  export LEAN_PATH="$PWD:$LEAN_PATH"
  lean --version
  for module in R_Erdos723_erdos_723_variants_leq_11_R1 \
    R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2; do
    lean -o "OMAReductions/$module.olean" "OMAReductions/$module.lean"
  done
  lean -DwarningAsError=true Incidence.lean
  lean -DwarningAsError=true Parity.lean
' replay "$scratch"
