#!/bin/sh
set -eu
src=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
fc=$(CDPATH= cd -- "${1:?pass the built formal-conjectures checkout}" && pwd)
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
if ! command -v lake >/dev/null 2>&1; then PATH="$HOME/.elan/bin:$PATH"; export PATH; fi
cd "$fc"
lake env sh -eu -c '
    export LEAN_PATH="$2:$LEAN_PATH"
    for name in CliqueRamseyTools TwoTriangles CliqueExchange CliqueExtensions RegisteredLone RankBounds RankStability; do
        lean -DwarningAsError=true -R "$1" -o "$2/$name.olean" "$1/$name.lean"
    done
' sh "$src" "$out"
