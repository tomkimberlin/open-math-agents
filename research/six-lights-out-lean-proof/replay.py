#!/usr/bin/env python3
"""Replay the modular Lights Out proof in a fresh object directory."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parent
SRC = ROOT / "src"
PINS = json.loads((ROOT / "pins.json").read_bytes())
FINAL = "FinalModular"
STATEMENT = "OMAStatements.S_oeis_a353071"
AXIOMS = {"propext", "Classical.choice", "Quot.sound"}


def capture(*args, cwd=None, env=None):
    return subprocess.check_output(args, cwd=cwd, env=env, text=True).strip()


def pinned_checkout(repo, rev):
    actual = capture("git", "-C", str(repo), "rev-parse", "HEAD")
    if actual != rev:
        raise ValueError(f"{repo} requires {rev}, found {actual}")
    subprocess.run(["git", "-C", str(repo), "diff", "--quiet", "HEAD", "--"], check=True)


def file_for(module):
    return Path(*module.split(".")).with_suffix(".lean")


def source_order(target):
    sources = PINS["sources"]
    if target not in sources:
        raise ValueError(f"Unknown module {target!r}")
    expected = {file_for(m) for m in sources}
    actual = {p.relative_to(SRC) for p in SRC.rglob("*") if p.is_file()}
    if actual != expected:
        raise ValueError(f"Source contents differ from manifest: {expected.symmetric_difference(actual)}")
    deps = {}
    for m, digest in sources.items():
        data = (SRC / file_for(m)).read_bytes()
        if hashlib.sha256(data).hexdigest() != digest:
            raise ValueError(f"Source digest mismatch for {m}")
        imports = re.findall(r"^import[ \t]+([^\r\n]+)", data.decode("utf-8"), re.M)
        deps[m] = [name for line in imports for name in line.split() if name != "Mathlib"]
        for name in deps[m]:
            if name not in sources:
                raise ValueError(f"{m} imports unlisted module {name}")
    done, visiting, order = set(), set(), []
    def visit(m):
        if m in visiting:
            raise ValueError(f"Import cycle through {m}")
        if m in done:
            return
        visiting.add(m)
        for name in deps[m]:
            visit(name)
        visiting.remove(m)
        done.add(m)
        order.append(m)
    visit(target)
    if target == FINAL and done != set(sources):
        raise ValueError(f"Unreachable sources: {sorted(set(sources) - done)}")
    return order


def fetch_mathlib(directory, env):
    directory.mkdir(parents=True)
    subprocess.run(["git", "init", "-q", str(directory)], check=True)
    subprocess.run(["git", "-C", str(directory), "remote", "add", "origin",
                    "https://github.com/leanprover-community/mathlib4.git"], check=True)
    subprocess.run(["git", "-C", str(directory), "fetch", "-q", "--depth=1",
                    "origin", PINS["mathlib_commit"]], check=True)
    subprocess.run(["git", "-C", str(directory), "checkout", "-q", "--detach", "FETCH_HEAD"], check=True)
    subprocess.run(["lake", "exe", "cache", "get"], cwd=directory, env=env, check=True)


def compiler_environment(project, objects, env):
    head = capture("git", "-C", str(project), "rev-parse", "HEAD")
    packages = project / ".lake" / "packages"
    mathlib = project if head == PINS["mathlib_commit"] else packages / "mathlib"
    if mathlib != project and head != PINS["formal_conjectures_commit"]:
        raise ValueError("--project must be the pinned Mathlib or Formal Conjectures checkout")
    pinned_checkout(mathlib, PINS["mathlib_commit"])
    if (project / "lean-toolchain").read_text().strip() != PINS["lean_toolchain"]:
        raise ValueError("Project Lean toolchain differs from the pin")
    dependency_roots = [mathlib]
    for name, rev in PINS["mathlib_dependencies"].items():
        package = packages / name
        pinned_checkout(package, rev)
        dependency_roots.append(package)
    libs = [p / ".lake/build/lib/lean" for p in dependency_roots]
    if not (libs[0] / "Mathlib.olean").is_file():
        raise ValueError("Mathlib import cache is missing. Run 'lake exe cache get' in the pinned project.")
    # The toolchain selects core Lean. The only non-core import roots are verified
    # dependency libraries and our freshly created package object directory.
    lean = capture("lake", "env", "which", "lean", cwd=project, env=env)
    version = capture(lean, "--version", cwd=project, env=env)
    if PINS["lean_commit"] not in version:
        raise ValueError(f"Unexpected compiler: {version}")
    env["LEAN_PATH"] = os.pathsep.join(map(str, [objects, *libs]))
    print(version, flush=True)
    return lean


def check_axioms(output):
    if "OMA.solution : OMA.R_oeis_a353071_R1.H3" not in output:
        raise ValueError("Final theorem signature differs from H3")
    matches = re.findall(r"'OMA\.solution' depends on axioms: \[([^\]]*)\]", output)
    if len(matches) != 1 or {v.strip() for v in matches[0].split(",")} != AXIOMS:
        raise ValueError("Unexpected axiom audit for OMA.solution")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--list", action="store_true", help="verify all hashes and print the import order")
    parser.add_argument("--target", default=FINAL, help="build the named module and its complete dependency closure")
    parser.add_argument("--work", type=Path, help="new or empty working directory (default: a new temporary directory)")
    inputs = parser.add_mutually_exclusive_group()
    inputs.add_argument("--project", type=Path, help="existing pinned Mathlib or Formal Conjectures checkout with dependency cache")
    inputs.add_argument("--fetch", action="store_true", help="fetch the pinned Mathlib source and its dependency cache")
    args = parser.parse_args()
    order = source_order(args.target)
    if args.list:
        print("\n".join(order))
        return
    if not args.project and not args.fetch:
        parser.error("use --project CHECKOUT or --fetch")
    if args.work:
        work = args.work.resolve()
        work.mkdir(exist_ok=True, parents=True)
        if any(work.iterdir()):
            raise ValueError(f"--work must be empty: {work}")
    else:
        work = Path(tempfile.mkdtemp(prefix="lights-out-h3-"))
    objects, logs = work / "objects", work / "logs"
    objects.mkdir()
    logs.mkdir()
    env = os.environ.copy()
    for name in ("LEAN_PATH", "LEAN_SRC_PATH", "LEAN_SYSROOT"):
        env.pop(name, None)
    if args.fetch:
        project = work / "mathlib"
        fetch_mathlib(project, env)
    else:
        project = args.project.resolve()
    lean = compiler_environment(project, objects, env)
    print(f"Replaying {len(order)} modules in {work}", flush=True)
    for index, m in enumerate(order, 1):
        print(f"[{index}/{len(order)}] {m}", flush=True)
        relative = file_for(m)
        out = (objects / relative).with_suffix(".olean")
        out.parent.mkdir(parents=True, exist_ok=True)
        log = logs / (m + ".log")
        cmd = [lean, "-j1", "-DautoImplicit=false", "-DrelaxedAutoImplicit=false", "-DwarningAsError=true"]
        if m == STATEMENT:
            # The verbatim problem statement has an upstream admitted main
            # conjecture. The final independent axiom audit excludes its use.
            cmd.append("-Dwarn.sorry=false")
        if m == "OMAReductions.R_oeis_a353071_R1":
            # The verbatim accepted reduction contains six unused push_cast tactics.
            cmd.append("-Dlinter.unusedTactic=false")
        cmd += ["--root=" + str(SRC), "-o", str(out), str(SRC / relative)]
        with log.open("w") as stream:
            result = subprocess.run(cmd, cwd=project, env=env, stdout=stream, stderr=subprocess.STDOUT)
        if result.returncode != 0:
            print(log.read_text(), file=sys.stderr)
            raise ValueError(f"{m} failed ({result.returncode}); log: {log}")
        if m == FINAL:
            output = log.read_text()
            check_axioms(output)
            print(output, end="")
    print(f"Verified {args.target}. Logs: {logs}")


if __name__ == "__main__":
    try:
        main()
    except (ValueError, OSError, subprocess.CalledProcessError) as exc:
        sys.exit(str(exc))
