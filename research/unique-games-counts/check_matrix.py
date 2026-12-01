"""Replay the matrix adapter with the catalogue toolchain or with the published witnesses."""

import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import tempfile


PACKAGE = Path(__file__).resolve().parent
REPO = PACKAGE.parents[1]
MATH = "3344da59991ed94f9ba711217b29c1d760badfa6"
FC = "9097e2f90e66d2f6244209cb1c07f7120d17ec53"
PREFIX = "OAI.Computability.UniqueGames."
SOURCE = PREFIX + "Reduction.CanonicalBodyTemplateLemmas"
PARAMETERS = PREFIX + "Decoding.MatrixGapFromInverseLemmas"
MACHINE = PREFIX + "Machines.MachineSingleOrbitBridgeLemmas"


def git(repo, *args):
    return subprocess.check_output(["git", "-C", repo, *args])


def from_math(repo, path):
    return git(repo, "show", f"{MATH}:lean/{path}")


def module_path(module):
    return Path(*module.split(".")).with_suffix(".lean")


def source_definitions(repo):
    sections = [
        ("CloneGap", "", "ActualCanonicalLemmas", "structure Equation", "\ndef clone"),
        ("SourceEncoding", "open OAI.UniqueGamesTheorem.Foundations.Complexity\n\n",
         "CanonicalBodyTemplateLemmas", "structure Input where", "\ndef parseEquation"),
        ("ActualSource", "", "ActualSourceLemmas", "structure Source where", "\nabbrev Alphabet"),
        ("ActualGame", "open OAI.UniqueGamesTheorem.Reduction.ActualSource\n\n",
         "ActualGame", "def names (S", "\ndef rhs"),
    ]
    parts = ["import " + PREFIX + "Model\n"]
    for name, imports, file, start, end in sections:
        text = from_math(repo, module_path(PREFIX + "Reduction." + file)).decode()
        begin = text.index(start)
        body = text[begin:text.index(end, begin)].rstrip()
        ns = "OAI.UniqueGamesTheorem.Reduction." + name
        parts.append(f"namespace {ns}\n\n{imports}{body}\n\nend {ns}\n")
    return "\n".join(parts)


def check_witness_sources(repo, project):
    if (project / "lean-toolchain").read_bytes() != from_math(repo, "lean-toolchain"):
        raise ValueError("OpenAI Lean toolchain differs from the pin")

    def mathlib_rev(manifest):
        return next(p["rev"] for p in json.loads(manifest)["packages"] if p["name"] == "mathlib")

    if mathlib_rev((project / "lake-manifest.json").read_bytes()) != mathlib_rev(from_math(repo, "lake-manifest.json")):
        raise ValueError("Mathlib revision differs from the OpenAI pin")
    objects = {}
    for line in git(repo, "ls-tree", "-r", MATH, "lean/OAI").decode().splitlines():
        meta, path = line.split("\t", 1)
        objects[path.removeprefix("lean/")] = meta.split()[2]
    todo = [SOURCE, PARAMETERS, MACHINE]
    seen = set()
    while todo:
        mod = todo.pop()
        if mod in seen:
            continue
        seen.add(mod)
        relative = module_path(mod)
        data = (project / relative).read_bytes()
        obj = hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()
        if obj != objects[relative.as_posix()]:
            raise ValueError(f"Source differs from the published commit: {relative}")
        todo.extend(re.findall(r"(?m)^(?:public )?import (OAI\.[\w.]+)", data.decode()))
    print(f"Verified {len(seen)} OpenAI source modules against {MATH}.", flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("mode", choices=["catalogue", "upstream"])
    parser.add_argument("math_repo", type=Path, help="Git checkout containing the published OpenAI commit")
    parser.add_argument("lake_project", type=Path, help="built Formal Conjectures or OpenAI Lean project")
    args = parser.parse_args()
    repo, project = args.math_repo.resolve(), args.lake_project.resolve()
    catalogue = args.mode == "catalogue"
    if catalogue:
        if git(project, "rev-parse", "HEAD").decode().strip() != FC:
            raise ValueError("Formal Conjectures checkout differs from the pin")
    else:
        check_witness_sources(repo, project)

    with tempfile.TemporaryDirectory() as directory:
        tmp = Path(directory)
        env = dict(os.environ)
        lean_path = subprocess.check_output(["lake", "env", "printenv", "LEAN_PATH"], cwd=project, text=True).strip()
        env["LEAN_PATH"] = os.pathsep.join([str(tmp), lean_path])
        lean = subprocess.check_output(["lake", "env", "which", "lean"], cwd=project, text=True).strip()

        def compile_file(module, source, *, strict=False):
            target = tmp / module_path(module)
            target.parent.mkdir(parents=True, exist_ok=True)
            target.write_bytes(source)
            cmd = [lean, f"--root={tmp}"]
            if strict:
                cmd.append("-DwarningAsError=true")
            cmd.extend(["-o", target.with_suffix(".olean"), target])
            result = subprocess.run(cmd, cwd=project, env=env, stdout=subprocess.PIPE, text=True)
            print(result.stdout, end="", flush=True)
            result.check_returncode()
            return result.stdout

        problem = "wp-unique-games-conjecture"
        module = "wp_unique_games_conjecture"
        compile_file("OMAStatements.S_" + module, (REPO / "statements" / (problem + ".lean")).read_bytes())
        for suffix in [".R1", ".R1.H2.R1", ".R1.H2.R1.H1.R1", ".R1.H2.R1.H1.R1.H2.R1"]:
            compile_file("OMAReductions.R_" + module + suffix.replace(".", "_"),
                         (REPO / "reductions" / (problem + suffix + ".lean")).read_bytes())
        if catalogue:
            for mod in [PREFIX + "Model", PREFIX + "Soundness.ExpectationComparisonLemmas"]:
                compile_file(mod, from_math(repo, module_path(mod)), strict=True)
        imports = source_definitions(repo) if catalogue else "import " + SOURCE + "\n"
        compile_file("MatrixSourceImports", imports.encode())
        modules = ["MatrixCodec", "MatrixCatalogueAdapter", "MatrixSourceAdapter"]
        if not catalogue:
            modules.append("MatrixWitness")
        logs = "".join(compile_file(mod, (PACKAGE / (mod + ".lean")).read_bytes(), strict=True) for mod in modules)
        targets = ["registered_H1", "of_encoded_machine"]
        if not catalogue:
            targets.append("registered_H1_of_upstream")
        for name in targets:
            report = f"'MatrixCatalogueAdapter.{name}' depends on axioms: [propext, Classical.choice, Quot.sound]"
            if report not in logs.splitlines():
                raise ValueError(f"Missing expected axiom report for {name}")


if __name__ == "__main__":
    main()
