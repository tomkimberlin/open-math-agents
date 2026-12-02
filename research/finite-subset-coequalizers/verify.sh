#!/usr/bin/env bash
set -eu
source_dir=$(cd "$(dirname "$0")" && pwd)
project=$(cd "${1:?Supply the formal-conjectures checkout}" && pwd)
cd "$project"
test "$(git rev-parse HEAD)" = 9097e2f90e66d2f6244209cb1c07f7120d17ec53
test "$(git -C .lake/packages/mathlib rev-parse HEAD)" = 0df444a360eaa60ab8c11dca51a86af692955474
build=$(mktemp -d)
trap 'rm -rf "$build"' EXIT
cp "$source_dir"/*.lean "$build/"
export LEAN_PATH="$build:$(lake env printenv LEAN_PATH)"
lean_bin=$(lake env which lean)
for module in FiniteSubsetStages; do
    "$lean_bin" -j1 -DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true \
        -R "$build" -o "$build/$module.olean" "$build/$module.lean" > "$build/$module.txt"
    cat "$build/$module.txt"
    python3 - "$build/$module.txt" <<'PY'
import pathlib, sys
records = pathlib.Path(sys.argv[1]).read_text().splitlines()
import re
allowed = {"propext", "Classical.choice", "Quot.sound"}
assert len(records) == 12, records
for line in records:
    result = re.fullmatch(r"'[^']+' depends on axioms: \[(.*)\]", line)
    assert result and set(result[1].split(", ")) <= allowed, line
PY
done
