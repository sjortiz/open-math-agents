#!/bin/sh
set -eu
pkg=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
fc=$(CDPATH= cd -- "${1:?supply a built Formal Conjectures checkout}" && pwd)
if ! command -v lake >/dev/null 2>&1; then PATH="$HOME/.elan/bin:$PATH"; export PATH; fi
test "$(git -C "$fc" rev-parse HEAD)" = 9097e2f90e66d2f6244209cb1c07f7120d17ec53
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cd "$fc"
export LEAN_PATH="$tmp:$(lake env printenv LEAN_PATH)"
repo=${OMA_REPO:-$(CDPATH= cd -- "$pkg/../.." && pwd)}
mkdir -p "$tmp/OMAReductions"
sub=PolyTime.isPolyTime_squareRootSumTwoSided.R1
mod=R_PolyTime_isPolyTime_squareRootSumTwoSided_R1
for item in "reductions/$sub.lean:1777ff90b441b01a2736106e142c9adc5d059bd5:$tmp/OMAReductions/$mod" "proofs/$sub.H4.lean:be09d80415ef6c14160c5c12dd32c780dd6a8077:$tmp/UpstreamPolyTime"; do
    path=${item%%:*}
    pair=${item#*:}
    hash=${pair%%:*}
    dest=${pair#*:}
    if test -f "$repo/$path" && test "$(git hash-object "$repo/$path")" = "$hash"; then
        cp "$repo/$path" "$dest.lean"
    elif git -C "$repo" cat-file blob "$hash" > "$dest.lean" 2>/dev/null; then
        :
    else
        curl -fsSL --retry 3 "https://raw.githubusercontent.com/lefttosolve2/open-math-agents/290e9adafbc8c509c3e55be81f5d08f356dc7895/$path" -o "$dest.lean"
    fi
    test "$(git hash-object "$dest.lean")" = "$hash"
    lean --root="$tmp" -o "$dest.olean" "$dest.lean"
done
for module in BalancedMeans BinaryTripleObjective IncidenceTripleObjective IncidenceCoverRegular IncidenceCoverLayout IncidenceCoverEncoding IncidenceCoverGap IncidenceCoverSharp CliqueCoverSubdivision CliqueCoverTriples CliqueClustering DenseClustering DenseClusteringCorrect DenseClusteringOrder DenseClusteringShape DenseClusteringRegular TotalClustering DenseApproximation CompiledClique DenseSharp; do
    cp "$pkg/$module.lean" "$tmp/$module.lean"
    lean -DwarningAsError=true --root="$tmp" -o "$tmp/$module.olean" "$tmp/$module.lean" > "$tmp/$module.log" || { cat "$tmp/$module.log"; exit 1; }
done
for audit in DenseClustering:matrix_time DenseClusteringCorrect:matrix_eq_explicit DenseClusteringCorrect:exactCover_iff_compiled_cut DenseClusteringOrder:exactCover_iff_permuted_cut TotalClustering:totalMatrix_time TotalClustering:totalMatrix_correct TotalClustering:clustering_solver_transfer DenseApproximation:additive_solver_transfer CompiledClique:compiled_clustering_iff_transversal; do
    grep -Fx "'DenseClustering.${audit#*:}' depends on axioms: [propext, Classical.choice, Quot.sound]" "$tmp/${audit%:*}.log"
done
for name in minimum_yes minimum_no common_estimate no_scalar_boundary_classifier strict_total_midpoint; do
    grep -Fx "'DenseClustering.Sharp.$name' depends on axioms: [propext, Classical.choice, Quot.sound]" "$tmp/DenseSharp.log"
done
