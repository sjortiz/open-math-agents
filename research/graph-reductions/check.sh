#!/bin/sh
set -eu
pkg=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
fc=$(CDPATH= cd -- "${1:?supply a built Formal Conjectures checkout}" && pwd)
test "$(git -C "$fc" rev-parse HEAD)" = 9097e2f90e66d2f6244209cb1c07f7120d17ec53
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cd "$fc"
export LEAN_PATH="$tmp:$(lake env printenv LEAN_PATH)"
for module in CliqueCoverSubdivision CliqueCoverTriples; do
    cp "$pkg/$module.lean" "$tmp/$module.lean"
    lean -DwarningAsError=true --root="$tmp" -o "$tmp/$module.olean" "$tmp/$module.lean" > "$tmp/$module.log" || { cat "$tmp/$module.log"; exit 1; }
    cat "$tmp/$module.log"
done
for audit in CliqueCoverSubdivision:clique_threshold_iff CliqueCoverTriples:conflict_triangle_free CliqueCoverTriples:exactCover_iff_clique_threshold; do
    grep -Fx "'CliqueCoverSubdivision.${audit#*:}' depends on axioms: [propext, Classical.choice, Quot.sound]" "$tmp/${audit%:*}.log" >/dev/null
done
