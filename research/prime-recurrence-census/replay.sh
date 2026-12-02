#!/usr/bin/env bash
set -euo pipefail

# Usage: ./replay.sh <pinned formal-conjectures checkout> [local OEIS b-file]
bundle=$(cd "$(dirname "$0")" && pwd)
fc=$(cd "${1:?supply the pinned formal-conjectures checkout}" && pwd)
bfile=
if [[ -n ${2:-} ]]; then bfile=$(cd "$(dirname "$2")" && pwd)/$(basename "$2"); fi
fc_pin=9097e2f90e66d2f6244209cb1c07f7120d17ec53
mathlib_pin=0df444a360eaa60ab8c11dca51a86af692955474
oma_pin=3e75fae8411eb591585063c34d4fb4ec5b1dbcbe
[[ $(git -C "$fc" rev-parse HEAD) == "$fc_pin" ]]
cd "$fc"
if [[ ! -f .lake/packages/mathlib/.lake/build/lib/lean/Mathlib.olean ]]; then
  lake exe cache get
fi
[[ $(git -C .lake/packages/mathlib rev-parse HEAD) == "$mathlib_pin" ]]
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
mkdir -p "$work/OMAStatements" "$work/OMAReductions"
statement=S_oeis_a362527
reduction=R_oeis_a362527_R1
[[ $(git hash-object "$bundle/upstream/$statement.lean") == cb271355677bb60893730a98f745d1471f91ae79 ]]
[[ $(git hash-object "$bundle/upstream/$reduction.lean") == ab156762b64622135d295587e1e5f8fd3578ae39 ]]
cp "$bundle/upstream/$statement.lean" "$work/OMAStatements/"
cp "$bundle/upstream/$reduction.lean" "$work/OMAReductions/"
cp "$bundle"/*.lean "$work/"
export LEAN_PATH="$work:$(lake env printenv LEAN_PATH)"
compiler=$(lake env which lean)
"$compiler" --version
echo "Formal Conjectures $fc_pin"
echo "Mathlib $mathlib_pin"
echo "Left to Solve $oma_pin"

compile() {
  local module=$1
  shift
  echo "Checking $module"
  "$compiler" -j1 -DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true "$@" \
    --root="$work" -o "$work/$module.olean" "$work/$module.lean"
}

# The imported benchmark declares the unproved all-stage conjecture.
compile "OMAStatements/$statement" -Dwarn.sorry=false
compile "OMAReductions/$reduction"
for module in BoundedPrime FiniteCensus Parity Anchors CertifiedPrefix ClosedGaps; do
  compile "$module" | tee "$work/$module.log"
done

python3 - "$work" <<'PY'
import pathlib
import sys
expected = {"propext", "Classical.choice", "Quot.sound"}
reports = {}
for path in pathlib.Path(sys.argv[1]).glob("*.log"):
    for line in path.read_text().splitlines():
        if " depends on axioms: " in line:
            name, actual = line.split(" depends on axioms: ")
            if set(actual.strip("[]").split(", ")) != expected:
                raise SystemExit(f"Unexpected axioms for {name}: {actual}")
            reports[name] = actual
if len(reports) != 12:
    raise SystemExit(f"Expected 12 axiom reports, found {len(reports)}")
print(f"Verified {len(reports)} Lean axiom reports.")
PY

if [[ -n $bfile ]]; then
  python3 "$bundle/verify.py" --b-file "$bfile"
else
  python3 "$bundle/verify.py"
fi
