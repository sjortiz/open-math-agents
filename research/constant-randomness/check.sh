#!/bin/sh
set -eu
pkg=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
repo=$(CDPATH= cd -- "$pkg/../.." && pwd)
fc=$(CDPATH= cd -- "${1:?supply the built Formal Conjectures checkout}" && pwd)
test "$(git -C "$fc" rev-parse HEAD)" = 9097e2f90e66d2f6244209cb1c07f7120d17ec53
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
mkdir -p "$tmp/OMAReductions"
base=ComplexityTheory.P_eq_BPP.R1
child=$base.H1.R1
for pair in "$repo/reductions/$base.lean:R_ComplexityTheory_P_eq_BPP_R1" "$pkg/reductions/$child.lean:R_ComplexityTheory_P_eq_BPP_R1_H1_R1"; do
    cp "${pair%:*}" "$tmp/OMAReductions/${pair##*:}.lean"
done
cd "$fc"
export LEAN_PATH="$tmp:$(lake env printenv LEAN_PATH)"
for module in R_ComplexityTheory_P_eq_BPP_R1 R_ComplexityTheory_P_eq_BPP_R1_H1_R1; do
    lean --root="$tmp" -o "$tmp/OMAReductions/$module.olean" "$tmp/OMAReductions/$module.lean"
done
cp "$pkg/proofs/$child.H1.lean" "$tmp/Check.lean"
printf '\nexample : _root_.OMA.R_ComplexityTheory_P_eq_BPP_R1_H1_R1.H1 := _root_.OMA.solution\n#print axioms OMA.solution\n' >> "$tmp/Check.lean"
lean --root="$tmp" -DwarningAsError=true "$tmp/Check.lean" > "$tmp/proof.log" || { cat "$tmp/proof.log"; exit 1; }
grep -Fx "'OMA.solution' depends on axioms: [propext, Classical.choice, Quot.sound]" "$tmp/proof.log"
lean -DwarningAsError=true "$pkg/SamplerSupport.lean" > "$tmp/finite.log" || { cat "$tmp/finite.log"; exit 1; }
for name in support_error seed_lower_bound subset_error subset_fools_iff; do
    grep -Fx "'SamplerSupport.$name' depends on axioms: [propext, Classical.choice, Quot.sound]" "$tmp/finite.log"
done

# Reuse the merged FinTM2 combinators in their original modules.
sqrt=PolyTime.isPolyTime_squareRootSumTwoSided.R1
sqrt_module=R_PolyTime_isPolyTime_squareRootSumTwoSided_R1
cp "$repo/reductions/$sqrt.lean" "$tmp/OMAReductions/$sqrt_module.lean"
lean --root="$tmp" -o "$tmp/OMAReductions/$sqrt_module.olean" "$tmp/OMAReductions/$sqrt_module.lean"
cp "$repo/proofs/$sqrt.H4.lean" "$tmp/UpstreamPolyTime.lean"
lean --root="$tmp" -o "$tmp/UpstreamPolyTime.olean" "$tmp/UpstreamPolyTime.lean"
for module in Sampler SimultaneousSampling SimultaneousTables SamplerSearch Advice BPPAdvice; do
    cp "$pkg/$module.lean" "$tmp/$module.lean"
    lean --root="$tmp" -DwarningAsError=true -o "$tmp/$module.olean" "$tmp/$module.lean" > "$tmp/$module.log" || { cat "$tmp/$module.log"; exit 1; }
done
for audit in Sampler:sampler_row_tail Sampler:sampler_uniform_row_tail \
    SimultaneousSampling:SimultaneousSampling.total_tail_lt_one \
    SimultaneousSampling:SimultaneousSampling.exists_avoiding_rows \
    SimultaneousTables:SimultaneousSampling.exists_table \
    SamplerSearch:SimultaneousSampling.searchTable_correct \
    SamplerSearch:SimultaneousSampling.exhaustiveRow_spec \
    Advice:SharedAdvice.evaluator_time Advice:SharedAdvice.polynomial_advice_of_tables \
    BPPAdvice:SimultaneousSampling.bpp_polynomial_advice; do
    grep -Fx "'${audit#*:}' depends on axioms: [propext, Classical.choice, Quot.sound]" "$tmp/${audit%:*}.log"
done
grep -Fx "'SimultaneousSampling.search_space_size' depends on axioms: [propext, Quot.sound]" "$tmp/SamplerSearch.log"
