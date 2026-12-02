#!/usr/bin/env bash
set -euo pipefail
bundle=$(cd "$(dirname "$0")" && pwd)
fc=$(cd "${1:?pass the pinned Formal Conjectures checkout}" && pwd)
fc_pin=9097e2f90e66d2f6244209cb1c07f7120d17ec53
ml_pin=0df444a360eaa60ab8c11dca51a86af692955474
cd "$fc"
[[ $(git rev-parse HEAD) == "$fc_pin" ]]
if [[ ! -f .lake/packages/mathlib/.lake/build/lib/lean/Mathlib.olean ]]; then lake exe cache get; fi
[[ $(git -C .lake/packages/mathlib rev-parse HEAD) == "$ml_pin" ]]
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
mkdir -p "$work/OMAReductions" "$work/OMAStatements"
s=S_oeis_a281312
r=R_oeis_a281312_R1
[[ $(git hash-object "$bundle/upstream/$s.lean") == 167255389fe399b5607750835fbae7519d8785b5 ]]
[[ $(git hash-object "$bundle/upstream/$r.lean") == 3e46c763c7babd1ef212e5121603571cad414949 ]]
cp "$bundle/upstream/$s.lean" "$work/OMAStatements/"
cp "$bundle/upstream/$r.lean" "$work/OMAReductions/"
cp "$bundle/SourceCriterion.lean" "$work/"
export LEAN_PATH="$work:$(lake env printenv LEAN_PATH)"
lean_bin=$(lake env which lean)
opts=(-j1 -DautoImplicit=false -DrelaxedAutoImplicit=false --root="$work")
"$lean_bin" --version
echo "Formal Conjectures $fc_pin"
echo "Mathlib $ml_pin"
cd "$work"
"$lean_bin" "${opts[@]}" -o "OMAStatements/$s.olean" "OMAStatements/$s.lean"
"$lean_bin" "${opts[@]}" -o "OMAReductions/$r.olean" "OMAReductions/$r.lean"
"$lean_bin" "${opts[@]}" -DwarningAsError=true -o SourceCriterion.olean SourceCriterion.lean | tee audit.log
python3 - <<'PY'
from pathlib import Path
reports=Path('audit.log').read_text().splitlines()
expected={'fermat_mem_iff','sourceInclusion_iff','fourPower_of_pair','accepted_iff','further_common_terms','commonTerms_count'}
actual=set()
for line in reports:
    who, delimiter, axioms = line.partition(' depends on axioms: ')
    if delimiter:
        assert set(axioms.strip('[]').split(', ')) == {'propext','Classical.choice','Quot.sound'}
        actual.add(who.strip("'").split('.')[-1])
assert actual == expected, (actual, expected)
print(f'Verified {len(expected)} axiom reports.')
PY
for mod in PowerIndexSieve ExtendedPowerSieve PowerIndexAudit ExtendedPowerAudit; do
    cp "$bundle/$mod.lean" "$work/"
    "$lean_bin" "${opts[@]}" -DwarningAsError=true -o "$mod.olean" "$mod.lean" | tee "$mod.log"
done
python3 - <<'AUDIT'
import re
from pathlib import Path
for name,count in [('PowerIndexAudit',8),('ExtendedPowerAudit',3)]:
    reports=re.findall(r"depends on axioms: \[([^\]]*)\]",Path(name+'.log').read_text(),re.S)
    assert len(reports)==count
    assert all(set(x.strip() for x in row.split(',')) <= {'propext','Classical.choice','Quot.sound'} for row in reports)
print('Verified the 11 additional sieve axiom reports.')
AUDIT
