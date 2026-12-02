#!/bin/sh
set -eu
if [ "$#" -ne 1 ]; then
  echo "Usage: sh replay.sh /path/to/formal-conjectures" >&2
  exit 2
fi
sources=$(CDPATH= cd "$(dirname "$0")" && pwd)
cd "$1"
expected=0df444a360eaa60ab8c11dca51a86af692955474
actual=$(git -C .lake/packages/mathlib rev-parse HEAD)
if [ "$actual" != "$expected" ]; then
  echo "Mathlib checkout is $actual; the verified revision is $expected." >&2
  exit 1
fi
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
lean_bin=$(lake env which lean)
"$lean_bin" --version | grep -F 'version 4.33.1,' >&2
export LEAN_PATH="$work:$(lake env printenv LEAN_PATH)"
for module in EvaluationCenters CenterTopology CongruencePoints Functional ExtraPrime MultiSupport BendPrime BendTopology Audit; do
  echo "Checking $module" >&2
  if ! "$lean_bin" -j1 -DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true \
      -R "$sources" -o "$work/$module.olean" "$sources/$module.lean" > "$work/$module.log" 2>&1; then
    cat "$work/$module.log" >&2
    exit 1
  fi
done
python3 - "$sources/Audit.lean" "$work/Audit.log" <<'PY'
import re
import sys
from pathlib import Path

targets = re.findall(r"^#print axioms (\S+)$", Path(sys.argv[1]).read_text(), re.M)
raw = Path(sys.argv[2]).read_text()
matches = re.findall(r"'([^']+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)", raw)
if [name for name, _ in matches] != targets:
    raise SystemExit("Incomplete or unexpected Lean axiom report:\n" + raw)
allowed = {"propext", "Classical.choice", "Quot.sound"}
for name, report in matches:
    used = {value.strip() for value in report.split(",") if value.strip()}
    if used - allowed:
        raise SystemExit(f"Unexpected axioms for {name}: {sorted(used - allowed)}")
    print(f"{name}  [{', '.join(sorted(used))}]")
print(f"Verified {len(targets)} exported declarations.")
PY
