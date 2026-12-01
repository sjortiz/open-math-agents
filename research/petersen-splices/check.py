#!/usr/bin/env python3
"""Rebuild the source certificates and check the dependencies of all reported theorems."""
import argparse
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile

FC = "9097e2f90e66d2f6244209cb1c07f7120d17ec53"
OMA = "61824b40638352c07c1842005bdd26a645355db2"
BASE = "BergeFulkersonConjecture.berge_fulkerson_conjecture."
SOURCES = {
    "StrongFive": ("statements/opg-strong-5-cycle-double-cover-conjecture.lean",
                   "d2e35b2574e093a8ff166d5c08b5327f6bf6d380"),
    "OMAStatements/S_arxiv_2504_19201": ("statements/arxiv-2504.19201.lean",
                                        "55b191950f5588f7c70e39e3dbffb18cc4b5cb68"),
    "G52": ("proofs/PetersenColoringConjecture.petersen_coloring_conjecture.lean",
            "2329432e2442e08401f9893f15c080408ed77122"),
    "OMAReductions/R_" + BASE.replace(".", "_") + "R1":
        ("reductions/" + BASE + "R1.lean", "e633a11e4a83d61c874816c202ee092fdb0a3ae0"),
    "OMAReductions/R_" + BASE.replace(".", "_") + "R1_H2_R3":
        ("reductions/" + BASE + "R1.H2.R3.lean", "90e43d590f575f7b6c9ecb1f987fb1b30f935041"),
    "PetBase": ("proofs/" + BASE + "R1.H2.R3.H1.lean", "540e7e7c3868d3e0e2c72ab4c7a42d7049303293"),
}
TARGETS = {
    "PetBase": {"PetersenBaseCertificate.separates"},
    "StarMatching": {"StarMatching.lift_cover"},
    "G52Matching": {"G52Matching.six_cover", "G52Matching.no_petersen"},
    "G52Residual": {"G52Matching.of_g52_coloring", "G52Matching.strictly_adds_graph", "G52Matching.residual_iff"},
    "Splice": {"StarMatching.splice_cover", "StarMatching.splice_profile"},
    "CutParity": {"StarMatching.matching_two_cut", "StarMatching.maps_two_cut", "StarMatching.cover_bridgeless"},
    "CoverDegree": {"StarMatching.cover_degree"},
    "SpliceRestriction": {"StarMatching.restrict_petersen"},
    "SpliceConnected": {"StarMatching.splice_connected"},
    "G52Connected": {"G52Matching.connected"},
    "K4Block": {"StarMatching.block_six", "StarMatching.splice_four_K4"},
    "G52Four": {"G52Four.data"},
    "FourConsequences": {"StarMatching.sum_multiplicity", "StarMatching.multiplicity_bound", "StarMatching.four_mark", "StarMatching.four_fan_raspaud"},
    "FourSixFamily": {"G52Matching.residual_family_four_six"},
    "RightRestriction": {"StarMatching.restrict_right_cover"},
    "PetersenObstruction": {"PetersenSplice.no_four", "PetersenSplice.joined", "PetersenSplice.registered_labels"},
    "PetersenResidual": {"G52Matching.residual_family_no_four"},
    "DefectSplice": {"OneTriangle.splice_one_defect"},
    "DefectFamily": {"PetersenDefect.marked_certificate","PetersenDefect.residual_family_one_defect"},
    "ExactOneFamily": {"G52Matching.residual_family_exact_one"},
    "SimpleEncoding": {"TriangleTransfer.SimpleEncoding.coloring", "TriangleTransfer.SimpleEncoding.bridgeless",
                       "TriangleTransfer.SimpleEncoding.positive_of_no_four", "TriangleTransfer.SimpleEncoding.of_one_defect"},
    "RegisteredFamily": {"PetersenDefect.registered_family_exactly_one"},
    "FiveCycles": {"OneTriangle.five_even", "G52Matching.residual_family_five_cycles"},
    "RegisteredFiveCycles": {"PetersenDefect.FiveCycles.of_parity", "PetersenDefect.FiveCycles.family"},
    "FamilyVariants": {"G52Matching.residual_family_variants"},
}
AXIOMS = {"propext", "Classical.choice", "Quot.sound"}


def read(cwd, *args):
    return subprocess.check_output(args, cwd=cwd, text=True).strip()


def verify(fc, oma, temp):
    if read(fc, "git", "rev-parse", "HEAD") != FC:
        raise ValueError("Unexpected Formal Conjectures revision")
    folder = Path(__file__).resolve().parent
    for name, (path, sha) in SOURCES.items():
        if read(oma, "git", "rev-parse", OMA + ":" + path) != sha:
            raise ValueError("Unexpected upstream source for " + name)
        contents = subprocess.check_output(["git", "cat-file", "blob", sha], cwd=oma)
        if name == "PetBase":
            contents += (folder / "PetSignatures.inc").read_bytes()
        dest = temp / (name + ".lean")
        dest.parent.mkdir(parents=True, exist_ok=True)
        dest.write_bytes(contents)
    lean = read(fc, "lake", "env", "which", "lean")
    env = dict(os.environ, LEAN_PATH=str(temp) + os.pathsep + read(fc, "lake", "env", "printenv", "LEAN_PATH"))
    ordered = list(SOURCES) + [name for name in TARGETS if name not in SOURCES]
    for name in ordered:
        if name not in SOURCES:
            shutil.copyfile(folder / (name + ".lean"), temp / (name + ".lean"))
        command = [lean]
        if name in TARGETS:
            command.append("-DwarningAsError=true")
        command += ["-o", name + ".olean", name + ".lean"]
        result = subprocess.run(command, cwd=temp, env=env, text=True, capture_output=True)
        if result.returncode:
            raise RuntimeError(result.stdout + result.stderr)
        if name in TARGETS:
            reports = re.findall(r"'([^']+)' depends on axioms:\s*\[([^]]*)\]", result.stdout)
            if {decl for decl, _ in reports} != TARGETS[name] or any(
                    {a.strip() for a in axioms.split(",")} != AXIOMS for _, axioms in reports):
                raise ValueError("Unexpected axiom audit for " + name + "\n" + result.stdout)
            print(result.stdout, end="", flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("formal_conjectures", type=Path)
    parser.add_argument("open_math_agents", type=Path)
    args = parser.parse_args()
    with tempfile.TemporaryDirectory(prefix="petersen-residual-") as temp:
        verify(args.formal_conjectures.resolve(), args.open_math_agents.resolve(), Path(temp))
