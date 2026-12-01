#!/usr/bin/env python3
"""Replay independent exact catalogue submissions against immutable prerequisite blobs."""
import argparse
import json
import os
from pathlib import Path
import subprocess
import tempfile

parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument('formal_conjectures', type=Path, help='built pinned Formal Conjectures checkout')
parser.add_argument('--objects', type=Path, help='optional clone containing the prerequisite Git blobs')
args = parser.parse_args()
pkg = Path(__file__).resolve().parent
repo = pkg.parent.parent
fc = args.formal_conjectures.resolve()
record = json.loads((pkg / 'manifest.json').read_text())
snapshot = '290e9adafbc8c509c3e55be81f5d08f356dc7895'
allowed = '[propext, Classical.choice, Quot.sound]'

def output(argv, cwd=None):
    return subprocess.check_output(argv, cwd=cwd).decode().strip()

def materialize(item, target):
    destination = target.joinpath(*item['module'].split('.')).with_suffix('.lean')
    destination.parent.mkdir(parents=True, exist_ok=True)
    obj_repo = args.objects or repo
    proc = subprocess.run(['git','-C',str(obj_repo),'cat-file','blob',item['blob']],
                          stdout=subprocess.PIPE, stderr=subprocess.DEVNULL)
    if proc.returncode == 0:
        destination.write_bytes(proc.stdout)
    else:
        url = f"https://raw.githubusercontent.com/lefttosolve2/open-math-agents/{snapshot}/{item['path']}"
        subprocess.run(['curl','-fsSL','--retry','3',url,'-o',str(destination)],check=True)
    if output(['git','hash-object',str(destination)]) != item['blob']:
        raise SystemExit(f"Unexpected dependency content: {item['path']}")
    return destination

if output(['git','rev-parse','HEAD'],fc) != '9097e2f90e66d2f6244209cb1c07f7120d17ec53':
    raise SystemExit('Expected the catalogue-pinned Formal Conjectures checkout')
with tempfile.TemporaryDirectory() as scratch:
    work = Path(scratch)
    env = dict(os.environ, LEAN_PATH=os.pathsep.join([str(work),output(['lake','env','printenv','LEAN_PATH'],fc)]))
    for item in record:
        for dep in item['dependencies']:
            source = materialize(dep,work)
            subprocess.run(['lean',f'--root={work}','-o',str(source.with_suffix('.olean')),str(source)],
                           cwd=fc,env=env,check=True)
        theorem = item['declaration']
        code = (repo/item['path']).read_text() + f'\n#print axioms {theorem}\n'
        source = work/'Candidate.lean'
        source.write_text(code)
        result = subprocess.run(['lean','-DwarningAsError=true','-DautoImplicit=false','-DrelaxedAutoImplicit=false',
                                f'--root={work}',str(source)],env=env,cwd=fc,
                                capture_output=True,text=True)
        if result.returncode or f"'{theorem}' depends on axioms: {allowed}" not in " ".join(result.stdout.split()):
            raise SystemExit(result.stdout + result.stderr)
        print(item['path'], result.stdout.strip(), sep='\n')
