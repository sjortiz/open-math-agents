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
    for module in PNPResearch/PolyTimePrimitives PNPResearch/RawDelimiterSemantics PNPResearch/RawDelimiterParser VerifierEncodingFacts CubicProofLanguage CubicColorCertificate CubicVerifierMachine CubicVerifierIndex CubicVerifierQuantifiers CubicVerifierRange CubicVerifierScan; do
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
    for module in CubicWitnessEnumeration CubicBridgeWitness CubicExhaustiveSystem CubicEasyFamily CubicPaddedComparison; do
        echo "Checking $module"
        lean -DwarningAsError=true -o "$1/$module.olean" "$module.lean" > "$1/$module.log" 2>&1 ||
            { cat "$1/$module.log"; exit 1; }
        cat "$1/$module.log"
    done
    for theorem in decode_time decode_code code_lt exists_index; do
        case "$theorem" in
            decode_time) axioms="[propext, Classical.choice, Quot.sound]";;
            *) axioms="[propext, Quot.sound]";;
        esac
        expected=$(printf "\047CubicWitnessEnumeration.%s\047 depends on axioms: %s" "$theorem" "$axioms")
        grep -Fx "$expected" "$1/CubicWitnessEnumeration.log" >/dev/null ||
            { echo "Unexpected axiom report for $theorem" >&2; exit 1; }
    done
    for theorem in cubic not_three_edge_colorable nonempty; do
        expected=$(printf "\047CubicBridgeWitness.%s\047 depends on axioms: [propext, Classical.choice, Quot.sound]" "$theorem")
        grep -Fx "$expected" "$1/CubicBridgeWitness.log" >/dev/null ||
            { echo "Unexpected axiom report for $theorem" >&2; exit 1; }
    done
    for theorem in system_of_enumeration system_of_coNP cubic_has_system cubicSystem_spec cubicSystem_length canonical_proof no_simulation_of_short_seeds; do
        expected=$(printf "\047CubicExhaustiveSystem.%s\047 depends on axioms: [propext, Classical.choice, Quot.sound]" "$theorem")
        grep -Fx "$expected" "$1/CubicExhaustiveSystem.log" >/dev/null ||
            { echo "Unexpected axiom report for $theorem" >&2; exit 1; }
    done
    echo "Verified all seven exhaustive proof-system axiom reports."
    for target in CubicEasyFamily.recognize_time CubicEasyFamily.recognize_sound CubicEasyFamily.unbounded CubicPaddedComparison.competitor_of_easy_family CubicPaddedComparison.cubicSystem_not_length_optimal; do
        module=${target%%.*}
        expected=$(printf "\047%s\047 depends on axioms: [propext, Classical.choice, Quot.sound]" "$target")
        grep -Fx "$expected" "$1/$module.log" >/dev/null ||
            { echo "Unexpected axiom report for $target" >&2; exit 1; }
    done
    echo "Verified all five comparison and graph-family axiom reports."
    for module in PublishedCoNPProofSystems CoNPRoutes ProofSystemCompiler CubicResearchRoute CubicGeneratorAbsorption; do
        echo "Checking $module"
        lean -DwarningAsError=true -o "$1/$module.olean" "$module.lean" > "$1/$module.log" 2>&1 ||
            { cat "$1/$module.log"; exit 1; }
        cat "$1/$module.log"
    done
    for target in CoNPRoutes.p_ne_NP_of_NP_ne_coNP ProofSystemCompiler.compiler ProofSystemCompiler.separations_of_H2 CubicResearchRoute.separations_of_hard_generators; do
        module=${target%%.*}
        expected=$(printf "\047%s\047 depends on axioms: [propext, Classical.choice, Quot.sound]" "$target")
        grep -Fx "$expected" "$1/$module.log" >/dev/null ||
            { echo "Unexpected axiom report for $target" >&2; exit 1; }
    done
    echo "Verified all four catalogue-route axiom reports."
    for theorem in tagged_system no_escape_of_additive_proofs fixed_generator uniform_family; do
        expected=$(printf "\047CubicGeneratorAbsorption.%s\047 depends on axioms: [propext, Classical.choice, Quot.sound]" "$theorem")
        grep -Fx "$expected" "$1/CubicGeneratorAbsorption.log" >/dev/null
    done
    echo "Verified all four generator absorption axiom reports."
' check "$build" "$package"
