#!/usr/bin/env python3
"""Compile the closed-surface proof against the specified Formal Conjectures installation."""
from concurrent.futures import FIRST_COMPLETED, ThreadPoolExecutor, wait
from pathlib import Path
import argparse
import hashlib
import json
import os
import re
import subprocess

PACKAGE = Path(__file__).resolve().parent
SOURCE = PACKAGE / "src"
OUTPUT = PACKAGE / "build"
LOGS = PACKAGE / "logs"
manifest = json.loads((PACKAGE / "manifest.json").read_text())
parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("--jobs", type=int, default=2)
parser.add_argument("--target", default="SmoothPoincareTwo")
parser.add_argument("--geometry-source", required=True, type=Path, help="qinz1yang/differential-geometry checkout at the pinned commit")
args = parser.parse_args()
geometry_source = args.geometry_source.resolve()
if args.jobs < 1:
    parser.error("--jobs must be positive")
version = subprocess.check_output(["lean", "--version"], text=True)
if not re.search(r"version 4\.33\.1\b", version):
    raise SystemExit("Run this script in the Lean 4.33.1 project environment. Found " + version)
for repo, revision in [(geometry_source, manifest["qinzCommit"]), (Path.cwd(), manifest["formalConjectures"]), (Path(".lake/packages/mathlib"), manifest["mathlib"])]:
    current = subprocess.check_output(["git", "-C", str(repo), "rev-parse", "HEAD"], text=True).strip()
    if current != revision:
        raise SystemExit(f"Expected revision {revision} at {repo}, got {current}")
OUTPUT.mkdir(exist_ok=True)
LOGS.mkdir(exist_ok=True)

def module_file(base, module, suffix):
    if base == SOURCE and module.startswith("DifferentialGeometry."):
        base = geometry_source
    return base / (module.replace(".", "/") + suffix)

all_modules = manifest["modules"]
required = set()
def collect(name):
    if name in required:
        return
    required.add(name)
    for parent in all_modules[name]["imports"]:
        collect(parent)
collect(args.target)

for module in required:
    record = all_modules[module]
    source = module_file(SOURCE, module, ".lean")
    if hashlib.sha256(source.read_bytes()).hexdigest() != record["sha256"]:
        raise SystemExit(f"Unexpected source content: {source}")

env = os.environ.copy()
env["LEAN_PATH"] = str(OUTPUT) + os.pathsep + env.get("LEAN_PATH", "")
def compile_module(name):
    source = module_file(SOURCE, name, ".lean")
    output = module_file(OUTPUT, name, ".olean")
    inputs = [source, PACKAGE / "build.py", PACKAGE / "manifest.json"]
    inputs += [module_file(OUTPUT, parent, ".olean") for parent in all_modules[name]["imports"]]
    log = LOGS / (name + ".log")
    if output.exists() and log.exists() and all(output.stat().st_mtime >= f.stat().st_mtime for f in inputs):
        return
    output.parent.mkdir(parents=True, exist_ok=True)
    opts = manifest["sfOptions"] if name.startswith("ClassificationOfSurfaces.") else []
    if name in manifest["sfDefaultTransparency"]:
        opts = [o for o in opts if not o.startswith("-Dbackward.isDefEq")]
    root = SOURCE
    threads = "2"
    if name.startswith("DifferentialGeometry."):
        root = geometry_source
        opts = manifest["geometryOptions"]
        threads = "1"
    command = ["lean", "-j", threads, *opts, "--root=" + str(root), "-o", str(output), str(source)]
    with log.open("w") as stream:
        code = subprocess.run(command, stdout=stream, stderr=stream, env=env).returncode
    if code:
        output.unlink(missing_ok=True)
        raise RuntimeError(f"{name} failed; see {log}")
left = set(required)
done = set()
with ThreadPoolExecutor(max_workers=args.jobs) as executor:
    active = {}
    while active or left:
        ready = sorted(n for n in left if set(all_modules[n]["imports"]) <= done)
        for name in ready[:args.jobs - len(active)]:
            active[executor.submit(compile_module, name)] = name
            left.remove(name)
        if not active:
            raise RuntimeError(f"Unresolved import cycle: {left}")
        finished, _ = wait(active, return_when=FIRST_COMPLETED)
        for future in finished:
            name = active.pop(future)
            future.result()
            done.add(name)
            print(f"{len(done)}/{len(required)} {name}", flush=True)
for name, target in manifest["axiomAudits"].items():
    if name in required:
        log = (LOGS / (name + ".log")).read_text()
        expected = "'" + target + "' depends on axioms: [propext, Classical.choice, Quot.sound]"
        if expected not in log:
            raise SystemExit(f"Missing expected axiom audit for {target} in {name}.log")
        print(expected)
