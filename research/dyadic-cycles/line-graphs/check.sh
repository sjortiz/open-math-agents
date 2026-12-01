#!/bin/sh
set -eu
pkg=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
fc=$(CDPATH= cd -- "${1:?supply the built Formal Conjectures checkout}" && pwd)
repo=
if [ "$#" -ge 2 ]; then repo=$(cd "$2" && pwd); fi
if ! command -v lake >/dev/null 2>&1; then PATH="$HOME/.elan/bin:$PATH"; export PATH; fi
test "$(git -C "$fc" rev-parse HEAD)" = 9097e2f90e66d2f6244209cb1c07f7120d17ec53
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cd "$fc"
export LEAN_PATH="$tmp:$(lake env printenv LEAN_PATH)"
for module in Detours Line Main Blocks Spectrum Truncation Trail Dominating WalkSpectrum Compress Broersma; do
    cp "$pkg/$module.lean" "$tmp/$module.lean"
    lean --root="$tmp" -DwarningAsError=true -o "$tmp/$module.olean" "$tmp/$module.lean" > "$tmp/$module.log" || { cat "$tmp/$module.log"; exit 1; }
done
for audit in Main:erdos64_lineGraph Blocks:block_cycle Spectrum:line_spectrum Truncation:truncation_spectrum Trail:trail_insert Dominating:closed_trail_spectrum Dominating:erdos64_of_closed_trail WalkSpectrum:walk_trail_spectrum Compress:trail_of_line_cycle Broersma:broersma; do
    grep -Fx "'DyadicDetour.${audit#*:}' depends on axioms: [propext, Classical.choice, Quot.sound]" "$tmp/${audit%:*}.log"
done

if [ -n "$repo" ]; then
    spec=OMAStatements/S_opg_hamiltonian_cycles_in_line_graphs
    mkdir -p "$tmp/OMAStatements"
    git -C "$repo" cat-file blob 774da3613003358fc262f08d064a65bac9178499 > "$tmp/$spec.lean"
    lean --root="$tmp" -o "$tmp/$spec.olean" "$tmp/$spec.lean"
    for module in HamiltonLine HamiltonLineSupport; do
        cp "$pkg/$module.lean" "$tmp/$module.lean"
        lean --root="$tmp" -DwarningAsError=true -o "$tmp/$module.olean" "$tmp/$module.lean"
    done
fi
