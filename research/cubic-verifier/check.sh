#!/bin/sh
set -eu
package=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
fc=$(CDPATH= cd -- "${1:?usage: check.sh /path/to/formal-conjectures}" && pwd)
test "$(git -C "$fc" rev-parse HEAD)" = 9097e2f90e66d2f6244209cb1c07f7120d17ec53
build=$(mktemp -d)
trap 'rm -rf "$build"' EXIT
mkdir -p "$build/PNPResearch"
cd "$fc"
lake env sh -eu -c '
    export LEAN_PATH="$1:$LEAN_PATH"
    cd "$2"
    for module in PNPResearch/PolyTimePrimitives VerifierEncodingFacts CubicProofLanguage CubicColorCertificate CubicVerifierMachine CubicVerifierIndex CubicVerifierQuantifiers CubicVerifierRange CubicVerifierScan; do
        echo "Checking $module"
        lean -DwarningAsError=true -o "$1/$module.olean" "$module.lean"
    done
    echo "Checking CubicVerifierTime"
    lean -DwarningAsError=true -o "$1/CubicVerifierTime.olean" CubicVerifierTime.lean > "$1/capstone.log" 2>&1 ||
        { cat "$1/capstone.log"; exit 1; }
    cat "$1/capstone.log"
    for theorem in valid_time color_time verifyComplement_time cubic_language_mem_coNP; do
        expected=$(printf "\047CubicVerifierTime.%s\047 depends on axioms: [propext, Classical.choice, Quot.sound]" "$theorem")
        grep -Fx "$expected" "$1/capstone.log" >/dev/null ||
            { echo "Unexpected axiom report for $theorem" >&2; exit 1; }
    done
    echo "Verified all four capstone axiom reports."
    echo "Checking CubicHardFamilies"
    lean -DwarningAsError=true -o "$1/CubicHardFamilies.olean" CubicHardFamilies.lean > "$1/generators.log" 2>&1 ||
        { cat "$1/generators.log"; exit 1; }
    cat "$1/generators.log"
    for theorem in no_optimal_iff_generators cubic_iff; do
        expected=$(printf "\047CubicHardFamilies.%s\047 depends on axioms: [propext, Classical.choice, Quot.sound]" "$theorem")
        grep -Fx "$expected" "$1/generators.log" >/dev/null ||
            { echo "Unexpected axiom report for $theorem" >&2; exit 1; }
    done
    echo "Verified both generator axiom reports."
' check "$build" "$package"
