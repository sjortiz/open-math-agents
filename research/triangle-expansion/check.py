"""Replay the registered reduction and both target graphs on the catalogue's toolchain."""
import argparse
import os
import re
from pathlib import Path
import shutil
import subprocess
import tempfile

parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("formal_conjectures", type=Path)
parser.add_argument("open_math_agents", type=Path, help="Git clone containing the upstream sources")
args = parser.parse_args()
fc = args.formal_conjectures.resolve()
repo = args.open_math_agents.resolve()
here = Path(__file__).resolve().parent
spec = "OMAStatements/S_arxiv_2504_19201"
reduction = "OMAReductions/R_arxiv_2504_19201_R2"
pin = "9097e2f90e66d2f6244209cb1c07f7120d17ec53"
actual = subprocess.check_output(["git", "-C", fc, "rev-parse", "HEAD"], text=True).strip()
if actual != pin:
    raise SystemExit(f"Expected Formal Conjectures {pin}, found {actual}")
lake = shutil.which("lake") or str(Path.home() / ".elan/bin/lake")
env = os.environ.copy()
env["PATH"] = str(Path(lake).parent) + os.pathsep + env["PATH"]
base_path = subprocess.check_output([lake, "env", "printenv", "LEAN_PATH"], cwd=fc, env=env, text=True).strip()

with tempfile.TemporaryDirectory() as directory:
    build = Path(directory)
    env["LEAN_PATH"] = str(build) + os.pathsep + base_path
    externals = {
        spec: "55b191950f5588f7c70e39e3dbffb18cc4b5cb68",
        "G52": "2329432e2442e08401f9893f15c080408ed77122",
    }
    for name, blob in externals.items():
        destination = build / (name + ".lean")
        destination.parent.mkdir(parents=True, exist_ok=True)
        destination.write_bytes(subprocess.check_output(["git", "-C", repo, "cat-file", "blob", blob]))
    parent = build / (reduction + ".lean")
    parent.parent.mkdir(parents=True)
    shutil.copyfile(here.parent.parent / "reductions/arxiv-2504.19201.R2.lean", parent)
    modules = ["Transfer", "Templates", "PetersenTight", "Identification", "PetersenOptimal", "PetersenLeaf", "Joined62"]
    for name in modules:
        shutil.copyfile(here / (name + ".lean"), build / (name + ".lean"))
    expected = [
        "TriangleTransfer.of_templates", "TriangleTransfer.of_four_matchings",
        "TriangleTransfer.petersen_expansion", "TriangleTransfer.g52_four_matchings",
        "TriangleTransfer.exclude_both", "TriangleTransfer.g52_identification",
        "TriangleTransfer.g52_actual_zero", "TriangleTransfer.pet_identification",
        "TriangleTransfer.petersen_all_matchings", "TriangleTransfer.petersen_four_miss",
        "TriangleTransfer.petersen_exactly_one", "OMA.R_arxiv_2504_19201_R2.main", "OMA.solution",
    ]
    expected += ["TriangleTransfer.Joined62." + name for name in (
        "left_edges", "right_edges", "no_loops", "no_parallel", "cubic_count",
        "named_edge_set", "same_adjacency", "pEnds_identification",
        "parity_certificate", "expansion_bound", "petersen_cut_agreement",
        "exactly_one", "bridgeless", "diamond_certificate",
    )]
    audit_source = "import Joined62\nimport PetersenLeaf\n/-! Check every public claim. -/\n"
    for theorem in expected:
        audit_source += "#print axioms " + theorem + "\n"
    (build / "Audit.lean").write_text(audit_source)
    for name in [spec, "G52", reduction, *modules, "Audit"]:
        command = ["lean", "--root=" + str(build)]
        if name not in externals:
            command.append("-DwarningAsError=true")
        command += ["-o", str(build / (name + ".olean")), str(build / (name + ".lean"))]
        result = subprocess.run(command, cwd=fc, env=env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
        if result.returncode:
            raise SystemExit(name + "\n" + result.stdout)
        if name == "Audit":
            reports = dict(re.findall(r"'([^']+)' depends on axioms:\s*\[([^]]*)\]", result.stdout))
            for theorem in re.findall(r"'([^']+)' does not depend on any axioms", result.stdout):
                reports[theorem] = ""
            allowed = {"propext", "Classical.choice", "Quot.sound"}
            for theorem in expected:
                if theorem not in reports or any(
                    axiom.strip() not in allowed for axiom in reports[theorem].split(",") if axiom.strip()
                ):
                    raise SystemExit("Missing or unexpected axiom audit for " + theorem + "\n" + result.stdout)
            print(result.stdout, end="")
