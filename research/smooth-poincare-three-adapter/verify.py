#!/usr/bin/env python3
"""Rebuild the Poincaré adapters with pinned proof sources. Requires Python 3.9+, Git, and Lake."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
PINS = json.loads((HERE / "pins.json").read_text())
END_MODULE = "DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Skeleton.PoincareEndgame"
END_THEOREM = "DifferentialGeometry.PDE.RicciFlow.Surgery.Topology.smoothPoincareConjecture_holds"
THEOREM = "OMA.PoincareAssembly.smooth_three_of_compact_recognition"
DIRECT = "OMA.PoincareAssembly.smooth_poincare_three"
STANDARD = {"propext", "Classical.choice", "Quot.sound"}


def output(args, cwd, env=None):
    return subprocess.check_output(args, cwd=cwd, env=env, text=True).strip()


def run(args, cwd):
    subprocess.run(args, cwd=cwd, check=True)


def get_repo(key, supplied, downloads, checkout):
    pin = PINS[key]
    path = supplied.resolve() if supplied else downloads / key
    if not supplied and not (path / ".git").exists():
        path.mkdir(parents=True, exist_ok=True)
        run(["git", "init", "--quiet"], path)
        run(["git", "remote", "add", "origin", pin["repo"]], path)
    if subprocess.run(["git", "cat-file", "-e", pin["commit"] + "^{commit}"], cwd=path,
                      stderr=subprocess.DEVNULL).returncode:
        if supplied:
            raise SystemExit(f"{path} lacks the pinned {key} commit {pin['commit']}")
        run(["git", "fetch", "--quiet", "--depth=1", "--filter=blob:none", "origin", pin["commit"]], path)
    if checkout:
        if not supplied:
            run(["git", "checkout", "--quiet", "--detach", pin["commit"]], path)
        if output(["git", "rev-parse", "HEAD"], path) != pin["commit"]:
            raise SystemExit(f"{path}: checkout must be at {pin['commit']}")
        if output(["git", "status", "--porcelain", "--untracked-files=no"], path):
            raise SystemExit(f"{path}: tracked input files differ from the pinned checkout")
    return path


def pinned_file(repo, key, dest, record):
    pin = PINS[key]
    blob = subprocess.check_output(["git", "show", pin["commit"] + ":" + record["path"]], cwd=repo)
    if hashlib.sha256(blob).hexdigest() != record["sha256"]:
        raise SystemExit(f"Source hash mismatch for {record['path']}")
    if dest:
        dest.parent.mkdir(parents=True, exist_ok=True)
        dest.write_bytes(blob)


def check_platform(repo):
    if (repo / "lean-toolchain").read_text().strip() != PINS["lean"]:
        raise SystemExit(f"Wrong Lean toolchain in {repo}")
    manifest = json.loads((repo / "lake-manifest.json").read_text())
    rev = next(p["rev"] for p in manifest["packages"] if p["name"] == "mathlib")
    if rev != PINS["mathlib"]:
        raise SystemExit(f"Wrong Mathlib revision in {repo}")


def check_geometry(supplied, downloads):
    repo = get_repo("geometry", supplied, downloads, True)
    check_platform(repo)
    pin = PINS["geometry"]
    for record in pin["files"].values():
        pinned_file(repo, "geometry", None, record)

    # This release writes its geometry imports on individual lines.
    imports = re.compile(r"^\s*(?:(?:public|meta|private)\s+)*import\s+(DifferentialGeometry\.[\w.]+)", re.M)
    pending = [END_MODULE]
    sources = set()
    while pending:
        name = pending.pop()
        path = name.replace(".", "/") + ".lean"
        if path not in sources:
            sources.add(path)
            pending.extend(imports.findall((repo / path).read_text()))

    tree = output(["git", "ls-tree", "-r", pin["commit"], "DifferentialGeometry"], repo)
    blobs = {}
    for line in tree.splitlines():
        entry, path = line.split("\t", 1)
        if path in sources:
            blobs[path] = entry.split()[2]
    manifest = "".join(f"{blobs[path]}  {path}\n" for path in sorted(sources))
    digest = hashlib.sha256(manifest.encode()).hexdigest()
    expected = pin["endpoint_closure"]
    if len(sources) != expected["module_count"] or digest != expected["git_blob_manifest_sha256"]:
        raise SystemExit(f"Geometry source manifest mismatch: {len(sources)} modules, {digest}")
    print(f"Geometry {pin['tag']}, {pin['commit']}: {len(sources)} source modules, {digest}", flush=True)
    return repo


def compile_module(src, rel, lean, env, audit_log):
    target = rel.removesuffix(".lean") + ".olean"
    with audit_log.open("a") as log:
        log.write(f"\n=== {rel} ===\n")
        log.flush()
        proc = subprocess.run([lean, "-j1", "-DautoImplicit=false", "-DrelaxedAutoImplicit=false",
                               "-R", ".", "-o", target, rel],
                              cwd=src, env=env, stdout=log, stderr=subprocess.STDOUT)
    if proc.returncode:
        raise SystemExit(f"Compilation failed at {rel}. See {audit_log}")


def audit(src, lean, env, name, module):
    path = src / "Audit.lean"
    path.write_text(f"import {module}\n\n/-! Verify the checked theorem and its kernel axioms. -/\n\n#check @{name}\n#print axioms {name}\n")
    text = subprocess.check_output([lean, "-j1", "-DautoImplicit=false", "-DrelaxedAutoImplicit=false",
                                    "-R", ".", str(path)], cwd=src, env=env, text=True)
    (src / (module + ".audit.txt")).write_text(text)
    match = re.search(re.escape("'" + name + "' depends on axioms:") + r"\s*\[([^\]]*)\]", text)
    if not match or {a.strip() for a in match.group(1).split(",")} != STANDARD:
        raise SystemExit("Unexpected axiom audit:\n" + text)
    print(text, end="", flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--work", type=Path, required=True, help="Working directory for pinned inputs and fresh outputs")
    parser.add_argument("--formal-conjectures", type=Path, help="Use an existing pinned Formal Conjectures checkout")
    parser.add_argument("--oma", type=Path, help="Use an existing Git repository containing the pinned desk commit")
    parser.add_argument("--geometry", type=Path, help="Use an existing pinned DifferentialGeometry checkout")
    direct = parser.add_mutually_exclusive_group()
    direct.add_argument("--check-geometry-pin", action="store_true", help="Verify the release commit, build inputs and source closure without compiling Lean")
    direct.add_argument("--geometry-oleans", type=Path, help="Check the direct adapter with this pinned geometry object tree")
    direct.add_argument("--build-endgame", action="store_true", help="Build the large surgery endpoint before checking the direct theorem")
    args = parser.parse_args()
    work = args.work.resolve()
    work.mkdir(parents=True, exist_ok=True)
    downloads = work / "checkouts"
    if args.check_geometry_pin:
        check_geometry(args.geometry, downloads)
        return
    src = Path(tempfile.mkdtemp(prefix="run-", dir=work))
    print(f"Fresh proof objects and logs: {src}", flush=True)
    fc = get_repo("formal_conjectures", args.formal_conjectures, downloads, True)
    oma = get_repo("oma", args.oma, downloads, False)
    check_platform(fc)
    if not (fc / ".lake/build/lib/lean/FormalConjecturesUtil.olean").is_file():
        run(["lake", "exe", "cache", "get"], fc)
        run(["lake", "build", "+FormalConjecturesUtil:olean"], fc)
    mlpath = fc / ".lake/packages/mathlib"
    if output(["git", "rev-parse", "HEAD"], mlpath) != PINS["mathlib"]:
        raise SystemExit("Local Mathlib checkout differs from the pinned manifest")
    env = os.environ.copy()
    env.pop("LEAN_PATH", None)
    lean = output(["lake", "env", "which", "lean"], fc, env)
    version = output([lean, "--version"], fc, env)
    if not version.startswith("Lean (version 4.33.1,") or PINS["lean_commit"] not in version:
        raise SystemExit("Wrong active compiler: " + version)
    print(version, flush=True)
    env["LEAN_PATH"] = os.pathsep.join([str(src), output(["lake", "env", "printenv", "LEAN_PATH"], fc, env)])
    log = src / "compile.log"
    for key, repo in [("formal_conjectures", fc), ("oma", oma)]:
        for rel, record in PINS[key]["files"].items():
            pinned_file(repo, key, src / rel, record)
            compile_module(src, rel, lean, env, log)
    for rel in ["SurfaceTransfer.lean", "ThreeTransfer.lean"]:
        shutil.copyfile(HERE / rel, src / rel)
        compile_module(src, rel, lean, env, log)
    audit(src, lean, env, THEOREM, "ThreeTransfer")
    if not args.geometry_oleans and not args.build_endgame:
        return
    geom = check_geometry(args.geometry, downloads)
    if args.build_endgame:
        run(["lake", "exe", "cache", "get"], geom)
        run(["lake", "build", "+" + END_MODULE + ":olean"], geom)
    objects = (args.geometry_oleans or (geom / ".lake/build/lib/lean")).resolve()
    if not (objects / (END_MODULE.replace(".", "/") + ".olean")).is_file():
        raise SystemExit(f"The surgery endgame object is missing in {objects}")
    env["LEAN_PATH"] = os.pathsep.join([str(src), str(objects), env["LEAN_PATH"].split(os.pathsep, 1)[1]])
    audit(src, lean, env, END_THEOREM, END_MODULE)
    shutil.copyfile(HERE / "SmoothPoincareThree.lean", src / "SmoothPoincareThree.lean")
    compile_module(src, "SmoothPoincareThree.lean", lean, env, log)
    audit(src, lean, env, DIRECT, "SmoothPoincareThree")


if __name__ == "__main__":
    main()
