#!/usr/bin/env python3
"""Compile the solvable Hall subgroup graph theorem and its immutable dependencies in a fresh directory."""
import argparse
import concurrent.futures
import graphlib
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile

FC = "9097e2f90e66d2f6244209cb1c07f7120d17ec53"
ODD = "20a6fccbb63c0b138acda9f7fafd798c42f9441b"
OMA = "61824b40638352c07c1842005bdd26a645355db2"
REDUCTIONS = [
    ("R1", "32c6f49de6a66c65190a44a67bd03053991ae5be"),
    ("R1.H1.R1", "e5c90e31dd394d2068a78ad236aa142681a4647f"),
    ("R1.H1.R1.H1.R1", "9a7017875ecbb76a78cec5a2c768a3658b815058"),
    ("R1.H1.R1.H1.R1.H2.R2", "47a6209180f10ca0b2c0e6e46da1199d677ed622"),
    ("R1.H1.R1.H1.R1.H2.R2.H1.R1", "8568200d557b60c11941875c0aecb0225b962c5d"),
    ("R1.H1.R1.H1.R1.H2.R2.H1.R1.H2.R2", "d44a8f51f2186da0df411e96971a48e37e8e8adc"),
]


def read(cwd, *cmd):
    return subprocess.check_output(cmd, cwd=cwd, text=True).strip()


def verify(fc, oma, odd, scratch, jobs):
    if read(fc, "git", "rev-parse", "HEAD") != FC:
        raise ValueError("incorrect Formal Conjectures revision")
    output = scratch / "olean"
    output.mkdir()
    src = scratch / "src"
    (src / "OMAReductions").mkdir(parents=True)
    lean = read(fc, "lake", "env", "which", "lean")
    env = dict(os.environ, LEAN_PATH=str(output) + os.pathsep + read(fc, "lake", "env", "printenv", "LEAN_PATH"))
    dependencies = {}

    def extract(module):
        if module in dependencies:
            return
        path = module.replace(".", "/") + ".lean"
        data = subprocess.check_output(["git", "show", ODD + ":" + path], cwd=odd)
        dest = src / path
        dest.parent.mkdir(parents=True, exist_ok=True)
        dest.write_bytes(data)
        deps = re.findall(r"^(?:public )?import (OddOrder[\w.]*)", data.decode(), re.M)
        dependencies[module] = deps
        for dep in deps:
            extract(dep)

    extract("OddOrder.Isaacs.Ch03_SplitExtensions.Basic")
    if len(dependencies) != 15:
        raise ValueError("unexpected OddOrder dependency closure")
    for suffix, digest in REDUCTIONS:
        name = "Erdos64.erdos_64." + suffix
        path = "reductions/" + name + ".lean"
        if read(oma, "git", "rev-parse", OMA + ":" + path) != digest:
            raise ValueError("unexpected reduction source for " + name)
        module = "OMAReductions.R_" + name.replace(".", "_")
        data = subprocess.check_output(["git", "cat-file", "blob", digest], cwd=oma)
        (src / (module.replace(".", "/") + ".lean")).write_bytes(data)
        dependencies[module] = re.findall(r"^import (OMAReductions[\w.]*)", data.decode(), re.M)
    geometry = "ed8f9ca835359c8f96e8fd1c9c229adf152ac667"
    path = "proofs/Erdos64.erdos_64.R1.H1.R1.H1.R1.H2.R2.H1.R1.H2.R2.H1.lean"
    if read(oma, "git", "rev-parse", OMA + ":" + path) != geometry:
        raise ValueError("unexpected geometry source")
    data = subprocess.check_output(["git", "cat-file", "blob", geometry], cwd=oma)
    (src / "Geometry.lean").write_bytes(data)
    dependencies["Geometry"] = re.findall(r"^import (OMAReductions[\w.]*)", data.decode(), re.M)

    def compile_module(module):
        path = module.replace(".", "/")
        olean = output / (path + ".olean")
        olean.parent.mkdir(parents=True, exist_ok=True)
        result = subprocess.run([lean, "-o", str(olean), path + ".lean"], cwd=src, env=env,
                                stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
        if result.returncode:
            raise RuntimeError(module + "\n" + result.stdout)

    graph = graphlib.TopologicalSorter(dependencies)
    graph.prepare()
    pending = {}
    ready = []
    count = 0
    with concurrent.futures.ThreadPoolExecutor(jobs) as pool:
        while graph.is_active():
            ready.extend(graph.get_ready())
            while ready and len(pending) < jobs:
                module = ready.pop(0)
                pending[pool.submit(compile_module, module)] = module
            complete, _ = concurrent.futures.wait(pending, return_when=concurrent.futures.FIRST_COMPLETED)
            for task in complete:
                task.result()
                graph.done(pending.pop(task))
                count += 1
                if count % 100 == 0:
                    print(f"Compiled {count} of {len(dependencies)} modules", flush=True)
    targets = {
        "SolvableMatching": {"solvableMatching"},
        "OrbitGraph": {"OddOrbits.three_translates"},
        "PrimeFree": {"OddOrbits.pgroup_free"},
        "OddParts": {"OddOrbits.odd_free_bipartite"},
        "TwoStabilizers": {"OddOrbits.two_stabilizers"},
        "SolvableStabilizers": {"OddOrbits.solvable_separates"},
        "EdgeOdd": {"OddOrbits.edge_free_odd"},
        "OddEdgeOrbits": {"OddOrbits.odd_edge_stabilizers"},
        "SolvableRegular": {"OddOrbits.solvable_edge_regular"},
        "SolvableCubic": {"OddOrbits.cubic_solvable_transitive"},
        "SolvableEdges": {"OddOrbits.cubic_solvable_edge_divides",
                          "OddOrbits.cubic_solvable_vertex_or_edge",
                          "OddOrder.Isaacs.Ch03.hall_E_exists"},
    }
    for module, expected in targets.items():
        filename = module + ".lean"
        shutil.copyfile(Path(__file__).with_name(filename), src / filename)
        report = subprocess.check_output([lean, "-DwarningAsError=true", "-o", str(output / (module + ".olean")), filename], cwd=src, env=env, text=True)
        print(report, end="")
        audit = re.findall(r"'([^']+)' depends on axioms:\s*\[([^]]*)\]", report)
        if {name for name, _ in audit} != expected or any(
                {item.strip() for item in ax.split(",")} != {"propext", "Classical.choice", "Quot.sound"}
                for _, ax in audit):
            raise ValueError("unexpected axiom report")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("formal_conjectures", type=Path)
    parser.add_argument("open_math_agents", type=Path)
    parser.add_argument("odd_order", type=Path)
    parser.add_argument("--jobs", type=int, default=4)
    args = parser.parse_args()
    if args.jobs < 1:
        parser.error("--jobs must be positive")
    with tempfile.TemporaryDirectory(prefix="erdos64-hall-") as work:
        verify(args.formal_conjectures.resolve(), args.open_math_agents.resolve(),
               args.odd_order.resolve(), Path(work), args.jobs)
