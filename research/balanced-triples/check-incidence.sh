#!/bin/sh
set -eu
pkg=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
fc=$(CDPATH= cd -- "${1:?supply the built Formal Conjectures checkout}" && pwd)
test "$(git -C "$fc" rev-parse HEAD)" = 9097e2f90e66d2f6244209cb1c07f7120d17ec53
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cd "$fc"
export LEAN_PATH="$tmp:$(lake env printenv LEAN_PATH)"
for module in BalancedMeans BinaryTripleObjective IncidenceTripleObjective IncidenceCoverRegular IncidenceCoverLayout IncidenceCoverEncoding IncidenceCoverGap IncidenceCoverSharp CliqueCoverSubdivision CliqueCoverTriples CliqueClustering; do
    cp "$pkg/$module.lean" "$tmp/$module.lean"
    lean --root="$tmp" -DwarningAsError=true -o "$tmp/$module.olean" "$tmp/$module.lean" > "$tmp/$module.log" || { cat "$tmp/$module.log"; exit 1; }
done
for audit in IncidenceCoverLayout:exactCover_iff_boundedSSE IncidenceCoverEncoding:exactCover_iff_explicitSSE \
    IncidenceCoverGap:deficit_ne_one IncidenceCoverGap:no_cover_energy_gap \
    IncidenceCoverGap:exactCover_iff_below_gap IncidenceCoverSharp:Sharp.optimum; do
    grep -Fx "'IncidenceCoverGraph.${audit#*:}' depends on axioms: [propext, Classical.choice, Quot.sound]" "$tmp/${audit%:*}.log"
done
for name in sse_iff_clique gap_iff_clique; do
    grep -Fx "'CliqueClustering.$name' depends on axioms: [propext, Classical.choice, Quot.sound]" "$tmp/CliqueClustering.log"
done
