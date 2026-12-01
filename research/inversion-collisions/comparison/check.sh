#!/bin/sh
set -eu
if [ "$#" -ne 3 ]; then
  printf 'Usage: %s /path/to/built-fc /path/to/collision-package /path/to/predictors-package\n' "$0" >&2
  exit 2
fi
here=$(cd "$(dirname "$0")" && pwd)
fc=$(cd "$1" && pwd)
collision=$(cd "$2" && pwd)
predictor=$(cd "$3" && pwd)
[ "$(git -C "$fc" rev-parse HEAD)" = 9097e2f90e66d2f6244209cb1c07f7120d17ec53 ]
for pkg in "$collision" "$predictor"; do
  [ "$(git hash-object "$pkg/OMAReductions/R_ComplexityTheory_P_ne_NP_R4.lean")" = e224d986923f151d6c19819810fe5b609425941e ]
done
if ! command -v lake >/dev/null 2>&1; then
  PATH="$HOME/.elan/bin:$PATH"
  export PATH
fi
scratch=$(mktemp -d "${TMPDIR:-/tmp}/pnp-independence.XXXXXXXX")
trap 'rm -rf "${scratch:?}"' EXIT
cp -R "$collision/OMAReductions" "$collision/GuessMachine.lean" "$collision/Collision.lean" \
  "$predictor/ImageMachine.lean" "$predictor/TM2Composition.lean" "$predictor/Predictors.lean" \
  "$here/Independence.lean" "$scratch/"
cd "$fc"
lake env sh -eu -c '
  cd "$1"
  export LEAN_PATH="$PWD:$LEAN_PATH"
  lean --version
  parent=OMAReductions/R_ComplexityTheory_P_ne_NP_R4
  lean -DwarningAsError=true -o "$parent.olean" "$parent.lean"
  for module in GuessMachine Collision ImageMachine TM2Composition Predictors; do
    lean -DwarningAsError=true -o "$module.olean" "$module.lean"
  done
  lean -DwarningAsError=true Independence.lean
' replay "$scratch"
