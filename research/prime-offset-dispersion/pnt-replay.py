#!/usr/bin/env python3
"""Rebuild the external prime number theorem with the pinned Formal Conjectures libraries.

Python 3.9+, Git, Lake, and the prepared Formal Conjectures checkout are required.
Sources, citations, licenses and commits are recorded in pnt-pins.json. Upstream
compiler warnings remain visible; the final audit checks the axiom dependencies
of the exact declaration used by CertifiedPNT.lean.
"""
import argparse
from graphlib import TopologicalSorter
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
from tempfile import TemporaryDirectory


def output(command, cwd, env=None):
    return subprocess.check_output(command, cwd=cwd, env=env, text=True).strip()


def run(command, cwd, **kwargs):
    subprocess.run(command, cwd=cwd, check=True, **kwargs)


def check_revision(directory, revision, clean=False):
    actual = output(["git", "rev-parse", "HEAD"], directory)
    if actual != revision:
        raise ValueError(f"{directory}: expected Git commit {revision}, found {actual}")
    if clean and output(["git", "status", "--porcelain", "--untracked-files=normal"], directory):
        raise ValueError(f"Upstream checkout has local changes: {directory}")


def owner(module):
    return "architect" if module.split(".")[0] == "Architect" else "pnt"


def lean_path(module):
    return Path(*module.split(".")).with_suffix(".lean")


def fetch_source(directory, repository, modules):
    directory.mkdir()
    url = repository["url"]
    print(f"Fetching {url} at {repository['commit']}", flush=True)
    run(["git", "init", "--quiet"], directory)
    run(["git", "remote", "add", "origin", url], directory)
    run(["git", "config", "remote.origin.promisor", "true"], directory)
    run(["git", "config", "remote.origin.partialclonefilter", "blob:none"], directory)
    run(["git", "fetch", "--quiet", "--depth=1", "--filter=blob:none", "--no-tags",
         "origin", repository["commit"]], directory)
    files = ["/" + str(lean_path(module)) for module in modules]
    files += ["/LICENSE", "/lean-toolchain", "/lake-manifest.json", "/CITATION.cff"]
    run(["git", "sparse-checkout", "set", "--no-cone", "--stdin"], directory,
        input="\n".join(files) + "\n", text=True)
    run(["git", "checkout", "--quiet", "--detach", "FETCH_HEAD"], directory)


def dependency_order(pins, roots):
    """Confirm the pinned bytes and their imports within these two projects."""
    digests = pins["sources_sha256"]
    graph = {}
    imports = re.compile(r"^\s*(?:(?:public|private|meta)\s+)*import\s+([\w.]+)", re.M)

    def visit(module):
        if module in graph:
            return
        if module not in digests:
            raise ValueError(f"Missing source digest for dependency {module}")
        path = roots[owner(module)] / lean_path(module)
        data = path.read_bytes()
        if hashlib.sha256(data).hexdigest() != digests[module]:
            raise ValueError(f"Source SHA-256 mismatch: {path}")
        graph[module] = [name for name in imports.findall(data.decode("utf-8"))
                         if name.split(".")[0] in {"Architect", "PrimeNumberTheoremAnd"}]
        for dependency in graph[module]:
            visit(dependency)

    visit(pins["target"])
    if set(graph) != set(digests):
        raise ValueError("The manifest contains sources outside the target's import closure")
    return list(TopologicalSorter(graph).static_order())


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--fc", required=True, type=Path, help="prepared Formal Conjectures checkout")
    parser.add_argument("--out", required=True, type=Path, help="new or empty object directory")
    parser.add_argument("--pnt", type=Path, help="reuse a clean pinned PrimeNumberTheoremAnd checkout")
    parser.add_argument("--architect", type=Path, help="reuse a clean pinned LeanArchitect checkout")
    args = parser.parse_args()
    pins = json.loads(Path(__file__).with_name("pnt-pins.json").read_text())
    fc, out = args.fc.resolve(), args.out.resolve()
    if out.exists() and (not out.is_dir() or any(out.iterdir())):
        raise ValueError(f"--out must be new or empty: {out}")
    for provided in (args.pnt, args.architect):
        if provided and out.is_relative_to(provided.resolve()):
            raise ValueError("--out must be outside the reused upstream checkouts")

    check_revision(fc, pins["formal_conjectures"])
    check_revision(fc / ".lake/packages/mathlib", pins["mathlib"])
    if (fc / "lean-toolchain").read_text().strip() != pins["toolchain"]:
        raise ValueError("Formal Conjectures lean-toolchain differs from the pin")
    env = os.environ.copy()
    env.pop("LEAN_PATH", None)
    compiler = output(["lake", "env", "which", "lean"], fc, env)
    libraries = output(["lake", "env", "printenv", "LEAN_PATH"], fc, env)
    version = output([compiler, "--version"], fc, env)
    expected = pins["toolchain"].split(":v")[1]
    if not re.search(r"\bversion " + re.escape(expected) + r"\b", version):
        raise ValueError(f"Expected Lean {expected}; found {version}")
    print(version, flush=True)

    out.parent.mkdir(parents=True, exist_ok=True)
    with TemporaryDirectory(prefix="pnt-replay-", dir=out.parent) as temporary:
        work = Path(temporary)
        roots = {}
        for key, repository in pins["repositories"].items():
            provided = getattr(args, key)
            root = provided.resolve() if provided else work / key
            if not provided:
                fetch_source(root, repository, [m for m in pins["sources_sha256"] if owner(m) == key])
            check_revision(root, repository["commit"], clean=True)
            roots[key] = root
        modules = dependency_order(pins, roots)
        objects = work / "objects"
        objects.mkdir()
        env["LEAN_PATH"] = str(objects) + os.pathsep + libraries
        for index, module in enumerate(modules, 1):
            project = owner(module)
            relative = lean_path(module)
            target = (objects / relative).with_suffix(".olean")
            target.parent.mkdir(parents=True, exist_ok=True)
            flags = ["-DautoImplicit=false", "-DrelaxedAutoImplicit=false"] if project == "pnt" else []
            print(f"[{index}/{len(modules)}] {module}", flush=True)
            run([compiler, "-j1", *flags, "--root=" + str(roots[project]), "-o", str(target),
                 str(roots[project] / relative)], fc, env=env)

        audit = work / "CheckUpstreamPNT.lean"
        audit.write_text(f"import {pins['target']}\n#print axioms {pins['declaration']}\n")
        report = output([compiler, "-j1", "-DwarningAsError=true", "--root=" + str(work),
                         str(audit)], fc, env)
        print(report, flush=True)
        reports = re.findall(r"depends on axioms:\s*\[([^\]]*)\]", report, re.S)
        standard = {"propext", "Classical.choice", "Quot.sound"}
        if len(reports) != 1 or {s.strip() for s in reports[0].split(",")} != standard:
            raise ValueError("The upstream prime number theorem failed its standard-axiom audit")
        os.replace(objects, out)
    print(f"Verified {len(modules)} pinned imports and {pins['declaration']}; objects at {out}")


if __name__ == "__main__":
    try:
        main()
    except (OSError, ValueError, subprocess.CalledProcessError) as error:
        sys.exit(str(error))
