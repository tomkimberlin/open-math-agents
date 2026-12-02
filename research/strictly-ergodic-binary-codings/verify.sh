#!/usr/bin/env bash
set -euo pipefail
src=$(cd "$(dirname "$0")" && pwd)
fc=$(cd "${1:?Give the path to the pinned formal-conjectures checkout.}" && pwd)
cd "$fc"
test "$(git rev-parse HEAD)" = 9097e2f90e66d2f6244209cb1c07f7120d17ec53
build=$(mktemp -d)
trap 'rm -rf "$build"' EXIT
cp "$src"/*.lean "$build/"
export LEAN_PATH="$build:$(lake env printenv LEAN_PATH)"
lean_bin=$(lake env which lean)
for m in JoiningBound Empirical Factor CodingSupport ModelApproximation; do
  "$lean_bin" -j1 -DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true \
    -R "$build" -o "$build/$m.olean" "$build/$m.lean" | tee "$build/$m.log"
done
grep -F "'OMA.MO85984.StrictFactor.approx_from_compact_model' depends on axioms: [propext, Classical.choice, Quot.sound]" "$build/ModelApproximation.log" >/dev/null
