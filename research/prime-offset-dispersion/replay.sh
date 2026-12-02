#!/usr/bin/env bash
set -euo pipefail
bundle=$(cd "$(dirname "$0")" && pwd)
fc=$(cd "${1:?pass the pinned Formal Conjectures checkout}" && pwd)
cd "$fc"
[[ $(git rev-parse HEAD) == 9097e2f90e66d2f6244209cb1c07f7120d17ec53 ]]
[[ $(git -C .lake/packages/mathlib rev-parse HEAD) == 0df444a360eaa60ab8c11dca51a86af692955474 ]]
r=R_OeisA234694_conjecture_1_R2
[[ $(git hash-object "$bundle/upstream/$r.lean") == 3d33a8ff498270b2c013a216e1997aef5c6be460 ]]
lake build FormalConjectures.OEIS.«234694»
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
mkdir -p "$tmp/OMAReductions"
cp "$bundle/upstream/$r.lean" "$tmp/OMAReductions/"
cp "$bundle"/*.lean "$tmp/"
export LEAN_PATH="$tmp:$(lake env printenv LEAN_PATH)"
compiler=$(lake env which lean)
opts=(-j1 -DautoImplicit=false -DrelaxedAutoImplicit=false --root="$tmp")
cd "$tmp"
"$compiler" --version
"$compiler" "${opts[@]}" -o "OMAReductions/$r.olean" "OMAReductions/$r.lean"
for module in Aggregate Coverage OriginalTransfer TailSelection TailApplication OffsetCounting ConditionalPNT CyclicEnergy EnergyTarget PrimeTable QuickPrime PrimeLookup Table61 Phase61 Table226 Phase226 ActualShiftAudit OffsetAudit EnergyAudit WeightedOffsets WeightedAudit UniformOffsets UniformAudit LargePrefix SmallPrefix Endpoint EndpointWeights EndpointAudit EndpointTail EndpointTailAudit EndpointFubini EndpointFubiniAudit EndpointDominance DominanceAudit InfinitelyOften UpstreamPNT; do
    "$compiler" "${opts[@]}" -DwarningAsError=true -o "$module.olean" "$module.lean" | tee "$module.log"
done

# Build the two pinned external sources into this replay's fresh object directory.
pnt_args=(--fc "$fc" --out "$tmp/pnt-objects")
if [[ -n ${PNT_SOURCE:-} ]]; then pnt_args+=(--pnt "$PNT_SOURCE"); fi
if [[ -n ${ARCHITECT_SOURCE:-} ]]; then pnt_args+=(--architect "$ARCHITECT_SOURCE"); fi
python3 -I -S "$bundle/pnt-replay.py" "${pnt_args[@]}"
export LEAN_PATH="$tmp/pnt-objects:$LEAN_PATH"
for module in CertifiedPNT CertifiedDispersion; do
    "$compiler" "${opts[@]}" -DwarningAsError=true -o "$module.olean" "$module.lean" | tee "$module.log"
done
python3 - <<'PYTHON'
from pathlib import Path
import re
audits=['ActualShiftAudit','OffsetAudit','EnergyAudit','WeightedAudit','UniformAudit','EndpointAudit','EndpointTailAudit','EndpointFubiniAudit','DominanceAudit','CertifiedPNT','CertifiedDispersion']
total=0
for module in audits:
    reports=re.findall(r"depends on axioms: \[([^\]]*)\]",Path(module+'.log').read_text(),re.S)
    expected=Path(module+'.lean').read_text().count('#print axioms')
    assert expected>0 and len(reports)==expected, (module,len(reports),expected)
    assert all(set(x.strip() for x in report.split(','))<={'propext','Classical.choice','Quot.sound'} for report in reports)
    total+=len(reports)
print(f'Verified {total} axiom reports including both unconditional project-specific conclusions.')
PYTHON
