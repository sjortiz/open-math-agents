#!/bin/sh
set -eu
pkg=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
fc=$(CDPATH= cd -- "${1:?supply the built Formal Conjectures checkout}" && pwd)
test "$(git -C "$fc" rev-parse HEAD)" = 9097e2f90e66d2f6244209cb1c07f7120d17ec53
repo=${OMA_REPO:-"$pkg/../.."}
math=${OPENAI_MATH_REPO:-"$repo"}
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
mkdir -p "$tmp/OMAReductions" "$tmp/OAI/Combinatorics/Progressions"
obtain() {
    if ! git -C "$1" cat-file blob "$2" > "$4" 2>/dev/null; then
        curl -fsSL --retry 3 "$3" -o "$4"
    fi
    test "$(git hash-object "$4")" = "$2"
}
cd "$fc"
export LEAN_PATH="$tmp:$(lake env printenv LEAN_PATH)"
base=https://raw.githubusercontent.com/lefttosolve2/open-math-agents/290e9adafbc8c509c3e55be81f5d08f356dc7895/reductions
name=Erdos142.erdos_142.variants.lower
for item in R4:67fd2a362c08bb95c03e9fb9dfdc67868359f716 H1.R7:0aaa76b665a0bc99c0223fa4bfbe9c4e46124d3c H2.R2:0fde37034777f1c756178bb4148d03b020537011 H2.R2:f8c707de639baa49271b13072ffb431f44c8ea70 H2.R1:006eb6409ff10e87b66de01a3bc406d8b217b203; do
    name="$name.${item%:*}"
    mod="R_$(echo "$name" | tr . _)"
    file="$tmp/OMAReductions/$mod.lean"
    obtain "$repo" "${item#*:}" "$base/$name.lean" "$file"
    lean --root="$tmp" -o "${file%.lean}.olean" "$file"
done
model=OAI/Combinatorics/Progressions/Model.lean
obtain "$math" 156947ed5e96871e0d5eb7eba8293971cffc0d16 "https://raw.githubusercontent.com/openai/math/adc7f1241b42e322a6451854ab7e4b4c146bf78a/lean/$model" "$tmp/$model"
lean --root="$tmp" -o "$tmp/${model%.lean}.olean" "$tmp/$model"
cp "$pkg/Transport.lean" "$tmp"
lean -DwarningAsError=true --root="$tmp" "$tmp/Transport.lean" > "$tmp/log" || { cat "$tmp/log"; exit 1; }
for thm in of_original_lean of_paper; do
    grep -Fx "'Erdos142Transport.$thm' depends on axioms: [propext, Classical.choice, Quot.sound]" "$tmp/log"
done
