#!/usr/bin/env bash
set -euo pipefail

# Usage: ./replay.sh /path/to/pinned/formal-conjectures [/path/to/open-math-agents]
bundle=$(cd "$(dirname "$0")" && pwd)
fc=$(cd "${1:?pass the pinned formal-conjectures checkout}" && pwd)
oma=
if [[ -n ${2:-} ]]; then oma=$(cd "$2" && pwd); fi
oma_pin=3e75fae8411eb591585063c34d4fb4ec5b1dbcbe
fc_pin=9097e2f90e66d2f6244209cb1c07f7120d17ec53
mathlib_pin=0df444a360eaa60ab8c11dca51a86af692955474
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT

if [[ $(git -C "$fc" rev-parse HEAD) != "$fc_pin" ]]; then
  echo "Expected Formal Conjectures commit $fc_pin" >&2
  exit 1
fi
cd "$fc"
if [[ ! -f .lake/packages/mathlib/.lake/build/lib/lean/Mathlib.olean ]]; then
  lake exe cache get
fi
if [[ $(git -C .lake/packages/mathlib rev-parse HEAD) != "$mathlib_pin" ]]; then
  echo "Expected Mathlib commit $mathlib_pin" >&2
  exit 1
fi
if [[ ! -f .lake/build/lib/lean/FormalConjecturesUtil.olean ]]; then
  lake build FormalConjecturesUtil
fi

mkdir -p "$work/FormalConjectures/ErdosProblems" "$work/OMAReductions"
fc_source=FormalConjectures/ErdosProblems/23.lean
git -C "$fc" show "$fc_pin:$fc_source" > "$work/$fc_source"
for reduction in R1 R2; do
  source_file="reductions/Erdos23.erdos_23.$reduction.lean"
  destination="$work/OMAReductions/R_Erdos23_erdos_23_$reduction.lean"
  if [[ -n $oma ]]; then
    git -C "$oma" show "$oma_pin:$source_file" > "$destination"
  else
    cp "$bundle/upstream/${source_file##*/}" "$destination"
  fi
  case "$reduction" in
    R1) blob=db35e951b0f6301b9842443f016c0012a8287312 ;;
    R2) blob=8a1d6ed25a6ae176a60c43f0497c8c4ca99e5032 ;;
  esac
  [[ $(git hash-object "$destination") == "$blob" ]]
done

cp "$bundle"/*.lean "$work/"
export LEAN_PATH="$work:$(lake env printenv LEAN_PATH)"
compiler=$(lake env which lean)
"$compiler" --version
echo "Formal Conjectures $fc_pin"
echo "Mathlib $mathlib_pin"
echo "Left to Solve reductions $oma_pin"

compile() {
  local module=$1
  shift
  echo "Checking $module"
  "$compiler" -j1 -DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true "$@" \
    --root="$work" -o "$work/$module.olean" "$work/$module.lean"
}

# Upstream's benchmark file states unrelated open problems with sorry.
compile FormalConjectures/ErdosProblems/23 -Dwarn.sorry=false
compile OMAReductions/R_Erdos23_erdos_23_R1
# The unchanged upstream R2 predates this style linter.
compile OMAReductions/R_Erdos23_erdos_23_R2 -Dlinter.style.haveILetI=false
for module in CutEstimates Petersen Clebsch Parameterized UniformBlowUp; do
  compile "$module" | tee "$work/$module.log"
done
# Every printed theorem must depend only on the three standard axioms.
python3 - "$work" <<'PY'
import pathlib
import sys
directory = pathlib.Path(sys.argv[1])
expected = {"propext", "Classical.choice", "Quot.sound"}
audits = []
for path in directory.glob("*.log"):
    for line in path.read_text().splitlines():
        if "depends on axioms:" in line:
            name, result = line.split(" depends on axioms: ")
            if set(result.strip("[]").split(", ")) != expected:
                raise SystemExit(f"Unexpected axioms for {name}: {result}")
            audits.append(name)
if len(audits) != 11:
    raise SystemExit(f"Expected 11 axiom reports, found {len(audits)}")
print(f"Verified {len(audits)} axiom reports.")
PY
