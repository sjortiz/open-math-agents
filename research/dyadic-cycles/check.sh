#!/bin/sh
set -eu
pkg=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
fc=$(CDPATH= cd -- "${1:?usage: check.sh BUILT_FORMAL_CONJECTURES [OPEN_MATH_AGENTS]}" && pwd)
test "$(git -C "$fc" rev-parse HEAD)" = 9097e2f90e66d2f6244209cb1c07f7120d17ec53
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
extract_lemma() {
    sed -n '/^theorem deleteCycleEdge /,/^$/p'
}
extract_lemma < "$pkg/Close.lean" > "$tmp/excerpt"
test "$(git hash-object "$tmp/excerpt")" = 0abaebd38c2a69a6606c3c0182a505975c5380e2
if test "$#" -ge 2; then
    git -C "$2" cat-file blob f78ad272ae0763ced2134b35f2f0d383509c53c8 > "$tmp/source"
    extract_lemma < "$tmp/source" > "$tmp/upstream-excerpt"
    cmp "$tmp/excerpt" "$tmp/upstream-excerpt"
fi
cd "$fc"
lake env sh -eu -c '
    pkg=$1
    tmp=$2
    export LEAN_PATH="$tmp:$LEAN_PATH"
    cd "$pkg"
    for mod in Ear Subdivide Close HamiltonDyadic Flat Boundary Catalogue; do
        lean -DwarningAsError=true -o "$tmp/$mod.olean" "$mod.lean" > "$tmp/$mod.log" 2>&1 ||
            { cat "$tmp/$mod.log"; exit 1; }
        cat "$tmp/$mod.log"
    done
    for spec in Subdivide:sub_cycle_three Close:spectrum HamiltonDyadic:hamilton_iff_dyadic HamiltonDyadic:gadget_size Flat:flat_hamilton_iff_dyadic Boundary:polynomial_size Boundary:fails_minimum_three Catalogue:catalogue_conclusion_iff Catalogue:two_vertex_examples; do
        mod=${spec%:*}
        name=${spec#*:}
        line=$(printf "\047DyadicHamilton.%s\047 depends on axioms: [propext, Classical.choice, Quot.sound]" "$name")
        grep -Fx "$line" "$tmp/$mod.log" >/dev/null
    done
' check "$pkg" "$tmp"
python3 "$pkg/gadget.py"

"$pkg/line-graphs/check.sh" "$fc"
