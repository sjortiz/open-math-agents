#!/bin/sh
set -eu
if [ "$#" -ne 1 ]; then
  printf 'Usage: %s /path/to/built/formal-conjectures\n' "$0" >&2
  exit 2
fi
here=$(cd "$(dirname "$0")" && pwd)
fc=$(cd "$1" && pwd)
pin=9097e2f90e66d2f6244209cb1c07f7120d17ec53
[ "$(git -C "$fc" rev-parse HEAD)" = "$pin" ] || {
  printf 'Expected Formal Conjectures revision %s\n' "$pin" >&2
  exit 1
}
if ! command -v lake >/dev/null 2>&1; then
  PATH="$HOME/.elan/bin:$PATH"
  export PATH
fi
scratch=$(mktemp -d "${TMPDIR:-/tmp}/erdos99-replay.XXXXXXXX")
trap 'rm -rf "${scratch:?}"' EXIT
module=FormalConjectures/ErdosProblems/99
mkdir -p "$scratch/FormalConjectures/ErdosProblems"
git -C "$fc" show "$pin:$module.lean" > "$scratch/$module.lean"
cp "$here/SmallDiameter.lean" "$scratch/"
cd "$fc"
lake env sh -eu -c '
  cd "$1"
  export LEAN_PATH="$PWD:$LEAN_PATH"
  lean --version
  lean -o "$2.olean" "$2.lean"
  lean -DwarningAsError=true SmallDiameter.lean
' replay "$scratch" "$module"
