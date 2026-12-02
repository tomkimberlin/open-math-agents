#!/usr/bin/env bash
set -euo pipefail

bundle=$(cd "$(dirname "$0")" && pwd)
fc=$(cd "${1:?pass the pinned formal-conjectures checkout}" && pwd)
fc_pin=9097e2f90e66d2f6244209cb1c07f7120d17ec53
mathlib_pin=0df444a360eaa60ab8c11dca51a86af692955474
cd "$fc"
[[ $(git rev-parse HEAD) == "$fc_pin" ]]
if [[ ! -f .lake/packages/mathlib/.lake/build/lib/lean/Mathlib.olean ]]; then
  lake exe cache get
fi
[[ $(git -C .lake/packages/mathlib rev-parse HEAD) == "$mathlib_pin" ]]
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
cp "$bundle"/*.lean "$work/"
export LEAN_PATH="$work:$(lake env printenv LEAN_PATH)"
compiler=$(lake env which lean)
"$compiler" --version
echo "Formal Conjectures $fc_pin"
echo "Mathlib $mathlib_pin"
for module in WindowFibers Conventions DensityGauge RegularWidths Draft; do
  echo "Checking $module"
  "$compiler" -j1 -DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true \
    --root="$work" -o "$work/$module.olean" "$work/$module.lean" | tee "$work/$module.log"
done
python3 - "$work" <<'PY'
from pathlib import Path
import sys
reports = {}
for log in Path(sys.argv[1]).glob("*.log"):
    for line in log.read_text().splitlines():
        if " depends on axioms: " in line:
            name, axioms = line.split(" depends on axioms: ")
            if set(axioms.strip("[]").split(", ")) != {"propext", "Classical.choice", "Quot.sound"}:
                raise SystemExit(f"Unexpected axioms for {name}: {axioms}")
            reports[name] = axioms
if len(reports) != 9:
    raise SystemExit(f"Expected 9 axiom reports, found {len(reports)}")
print(f"Verified {len(reports)} Lean axiom reports.")
PY
