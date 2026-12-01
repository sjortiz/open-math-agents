#!/bin/sh
set -eu
here=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
fc=$(CDPATH= cd -- "${1:?pass the built formal-conjectures checkout}" && pwd)
repo=$(CDPATH= cd -- "${2:?pass the upstream open-math-agents checkout}" && pwd)
test "$(git -C "$fc" rev-parse HEAD)" = 9097e2f90e66d2f6244209cb1c07f7120d17ec53
command -v lake >/dev/null || PATH="$HOME/.elan/bin:$PATH"
export PATH
scratch=$(mktemp -d)
trap 'rm -rf "$scratch"' EXIT
mkdir "$scratch/OMAReductions"
git -C "$repo" cat-file blob 719ee757854983d59b39a3a7012b27d52cd341ea > "$scratch/OMAReductions/R_Erdos723_erdos_723_variants_leq_11_R1.lean"
git -C "$repo" cat-file blob 91635346b392626dd887da90b602d902365bed93 > "$scratch/OMAReductions/R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2.lean"
git -C "$repo" cat-file blob 4075bbcba964228ac3912962a7e3286a578cac42 > "$scratch/OMAReductions/R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R1.lean"
git -C "$repo" cat-file blob a6e1c2f698f8e5f904311401bbabbff91d6c1192 > "$scratch/OMAReductions/R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R2.lean"
cp "$here"/SecantParity.lean "$here"/A5Graph.lean "$here"/HeavyCount.lean "$here"/ExactGraph.lean "$here"/PureGraph.lean "$scratch/"
cp "$here/../../../reductions/Erdos723.erdos_723.variants.leq_11.R1.H2.R2.H4.R2.H2.R1.lean" "$scratch/OfficialReplay.lean"
echo '#print axioms OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R2_H2_R1.main' >> "$scratch/OfficialReplay.lean"
cd "$fc"
lake env sh -eu -c '
    cd "$1"
    export LEAN_PATH="$PWD:$LEAN_PATH"
    for name in OMAReductions/R_Erdos723_erdos_723_variants_leq_11_R1 OMAReductions/R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2 OMAReductions/R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R1 OMAReductions/R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R2; do
        lean -o "$name.olean" "$name.lean"
    done
    for name in SecantParity A5Graph HeavyCount ExactGraph PureGraph OfficialReplay; do
        lean -DwarningAsError=true -o "$name.olean" "$name.lean"
    done
' sh "$scratch"
