#!/usr/bin/env bash
# Run with the two populated local checkouts. All compilation products are temporary.
set -euo pipefail
src=$(cd "$(dirname "$0")" && pwd)
fc=$(cd "${1:?Give the path to the pinned formal-conjectures checkout.}" && pwd)
oma=$(cd "${2:?Give the path to the open-math-agents checkout.}" && pwd)
build=$(mktemp -d)
trap 'rm -rf "$build"' EXIT
mod=MathlibExt/Geometry/Manifold
prj=FormalConjectures/Millennium/Poincare
red=R_PoincareConjecture_poincare_conjecture_variants_smooth_known_cases_R1
id=PoincareConjecture.poincare_conjecture.variants.smooth_known_cases.R1
mkdir -p "$build/$mod" "$build/FormalConjectures/Millennium" "$build/OMAReductions"
cp "$src"/*.lean "$build/"
cp "$src/$mod"/*.lean "$build/$mod/"
cp "$fc/$prj.lean" "$build/$prj.lean"
cp "$oma/reductions/$id.lean" "$build/OMAReductions/$red.lean"
test "$(git hash-object "$build/OMAReductions/$red.lean")" = 28410592fd25fa8526a71ae8534035024f1c6704
cd "$fc"
test "$(git rev-parse HEAD)" = 9097e2f90e66d2f6244209cb1c07f7120d17ec53
export LEAN_PATH="$build:$(lake env printenv LEAN_PATH)"
lean_bin=$(lake env which lean)
compile() {
    local name=$1
    shift
    "$lean_bin" -DautoImplicit=false -DrelaxedAutoImplicit=false "$@" -R "$build" -o "$build/$name.olean" "$build/$name.lean"
}
# The canonical problem module contains conjectures. The final audits below
# detect any occurrence of sorryAx in the contributions' dependency closures.
compile "$prj"
compile "OMAReductions/$red"
compile "$mod/RiemannianMetricExistence"
compile "$mod/OneDimensional"
compile CircleDescent
compile OrbitPeriods
compile OrbitCircle -DwarningAsError=true
compile CompactCoreClassification -DwarningAsError=true | tee "$build/result.txt"
grep -F "'OMA.PoincareOne.smooth_poincare_one' depends on axioms: [propext, Classical.choice, Quot.sound]" "$build/result.txt" >/dev/null
