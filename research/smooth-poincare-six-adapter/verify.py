"""Compile the bundled dependencies and adapter into a fresh directory on the project pin."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile
import time

HERE = Path(__file__).resolve().parent
PINS = json.loads((HERE/'pins.json').read_text())

def output(cmd, cwd, env=None):
    return subprocess.check_output(cmd, cwd=cwd, env=env, text=True).strip()

def verify_hash(path, expected):
    if hashlib.sha256(path.read_bytes()).hexdigest() != expected:
        raise SystemExit(f'Pinned source digest mismatch: {path}')

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('formal_conjectures', type=Path, help='Pinned checkout with the ordinary Mathlib and FormalConjecturesUtil build caches')
    parser.add_argument('--upstream-oleans', type=Path, help='Optional ported 4.33.1 Alexeev implementation library')
    args = parser.parse_args()
    fc = args.formal_conjectures.resolve()
    if output(['git','rev-parse','HEAD'],fc) != PINS['formal_conjectures']['commit']:
        raise SystemExit('Wrong Formal Conjectures revision')
    if output(['git','rev-parse','HEAD'],fc/'.lake/packages/mathlib') != PINS['mathlib']:
        raise SystemExit('Wrong Mathlib revision')
    env = os.environ.copy()
    env.pop('LEAN_PATH', None)
    lean = output(['lake','env','which','lean'],fc,env)
    version = output([lean,'--version'],fc,env)
    if not version.startswith('Lean (version 4.33.1,') or PINS['lean_commit'] not in version:
        raise SystemExit(f'Wrong compiler: {version}')
    print(version,flush=True)
    with tempfile.TemporaryDirectory(prefix='poincare-six-adapter-') as d:
        root = Path(d)
        shutil.copytree(HERE/'src',root,dirs_exist_ok=True)
        libs = [str(root)]
        if args.upstream_oleans:
            libs.append(str(args.upstream_oleans.resolve()))
        libs.append(output(['lake','env','printenv','LEAN_PATH'],fc,env))
        env['LEAN_PATH'] = os.pathsep.join(libs)
        def compile(rel, audit_targets=()):
            start=time.monotonic()
            src=root/rel
            opts=['-DwarningAsError=true'] if audit_targets else []
            result=subprocess.run([lean,'-j1','--root='+str(root),'-DautoImplicit=false','-DrelaxedAutoImplicit=false',*opts,'-o',str(src.with_suffix('.olean')),str(src)],cwd=fc,env=env,text=True,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
            if result.returncode:
                raise SystemExit(result.stdout)
            print(f'{rel} compiled in {time.monotonic()-start:.1f} s',flush=True)
            for thm in audit_targets:
                found=re.search("'"+re.escape(thm)+r"' depends on axioms:\s*\[([^\]]*)\]",result.stdout)
                if not found or set(re.split(r',\s*',found.group(1).strip())) != {'propext','Classical.choice','Quot.sound'}:
                    raise SystemExit('Unexpected axiom audit: '+result.stdout)
                print('Standard axiom audit: '+thm,flush=True)
        for provenance in ['formal_conjectures','oma']:
            for target,rec in PINS[provenance]['files'].items():
                verify_hash(root/target,rec['sha256'])
                compile(target)
        verify_hash(root/'SixBridge.lean',PINS['adapter_sha256'])
        compile('SixBridge.lean',['OMA.PoincareSix.smooth_poincare_six_of_closed_classification'])
        if args.upstream_oleans:
            compile('UpstreamSix.lean',['Wikipedia.SmoothSixDPoincare.diffeomorphic_sixSphere_of_homotopySixSphere','OMA.PoincareSix.smooth_poincare_six'])
if __name__=='__main__':
    main()
