#!/bin/sh
set -eu
if [ "$#" -ne 1 ]; then
  printf 'Usage: %s /path/to/built/formal-conjectures\n' "$0" >&2
  exit 2
fi
here=$(cd "$(dirname "$0")" && pwd)
fc=$(cd "$1" && pwd)
pin=9097e2f90e66d2f6244209cb1c07f7120d17ec53
parent=OMAReductions/R_ComplexityTheory_P_ne_NP_R4.lean
blob=e224d986923f151d6c19819810fe5b609425941e
[ "$(git -C "$fc" rev-parse HEAD)" = "$pin" ] || {
  printf 'Expected Formal Conjectures revision %s\n' "$pin" >&2
  exit 1
}
[ "$(git hash-object "$here/$parent")" = "$blob" ] || {
  printf 'Expected catalogue parent Git blob %s\n' "$blob" >&2
  exit 1
}
if ! command -v lake >/dev/null 2>&1; then
  PATH="$HOME/.elan/bin:$PATH"
  export PATH
fi
scratch=$(mktemp -d "${TMPDIR:-/tmp}/pnp-collision-replay.XXXXXXXX")
trap 'rm -rf "${scratch:?}"' EXIT
cp -R "$here/OMAReductions" "$here/GuessMachine.lean" "$here/Collision.lean" \
  "$here/LengthBounds.lean" "$scratch/"
cd "$fc"
lake env sh -eu -c '
  cd "$1"
  export LEAN_PATH="$PWD:$LEAN_PATH"
  lean --version
  lean -DwarningAsError=true -o "OMAReductions/R_ComplexityTheory_P_ne_NP_R4.olean" "$2"
  lean -DwarningAsError=true -o GuessMachine.olean GuessMachine.lean
  lean -DwarningAsError=true -o Collision.olean Collision.lean
  lean -DwarningAsError=true LengthBounds.lean
' replay "$scratch" "$parent"
