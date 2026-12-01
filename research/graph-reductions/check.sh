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
for module in CliqueCoverSubdivision CliqueCoverTriples CliqueCoverEncoding EncodedCoverDecision TripleConflictEncoding TripleConflictCorrect TripleInputValidation TotalTripleReduction RawCliqueDecision SubdivisionCycles SparseCycleRestriction CoverCertificate; do
    cp "$pkg/$module.lean" "$tmp/$module.lean"
    lean -DwarningAsError=true --root="$tmp" -o "$tmp/$module.olean" "$tmp/$module.lean" > "$tmp/$module.log" || { cat "$tmp/$module.log"; exit 1; }
    cat "$tmp/$module.log"
done
for audit in CliqueCoverSubdivision:clique_threshold_iff CliqueCoverTriples:conflict_triangle_free CliqueCoverTriples:exactCover_iff_clique_threshold; do
    grep -Fx "'CliqueCoverSubdivision.${audit#*:}' depends on axioms: [propext, Classical.choice, Quot.sound]" "$tmp/${audit%:*}.log" >/dev/null
done
for name in encode_time listed_iff_adj encoded_threshold_iff; do
    grep -Fx "'CliqueCoverEncoding.$name' depends on axioms: [propext, Classical.choice, Quot.sound]" "$tmp/CliqueCoverEncoding.log" >/dev/null
done
for item in EncodedCoverDecision:CliqueCoverEncoding.accepts_iff_transversal TripleConflictEncoding:TripleConflictEncoding.compile_time TripleConflictCorrect:TripleConflictEncoding.compile_correct \
    TripleInputValidation:TripleConflictEncoding.valid_iff TotalTripleReduction:TripleConflictEncoding.total_time \
    TotalTripleReduction:TripleConflictEncoding.total_correct RawCliqueDecision:CliqueCoverEncoding.total_clique_correct \
    SparseCycleRestriction:CliqueCoverEncoding.total_cycle_restriction SparseCycleRestriction:CliqueCoverEncoding.restricted_solver_transfer CoverCertificate:CliqueCoverEncoding.verify_time CoverCertificate:CliqueCoverEncoding.compiled_certificate CoverCertificate:CliqueCoverEncoding.certificate_bits; do
    grep -Fx "'${item#*:}' depends on axioms: [propext, Classical.choice, Quot.sound]" "$tmp/${item%:*}.log" >/dev/null
done
"$pkg/extremal/check.sh" "$fc"
python3 "$pkg/check_examples.py"
