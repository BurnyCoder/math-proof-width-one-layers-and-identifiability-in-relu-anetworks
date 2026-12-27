#!/usr/bin/env bash
# Run in a checkout with Mathlib available. The optional external phase requires
# lean4export and nanoda_bin. See AUDIT.md for versions and build instructions.
set -euo pipefail
cd "$(dirname "$0")/.."
lakecmd=(lake)
if [[ -n ${LAKE_OVERRIDES:-} ]]; then lakecmd+=("--packages=$LAKE_OVERRIDES"); fi

lean --version
lake --version
"${lakecmd[@]}" --wfail build
"${lakecmd[@]}" env lean -DwarningAsError=true Statements.lean
"${lakecmd[@]}" env lean --run Replay.lean
sha256sum WidthOne.lean Replay.lean Statements.lean ScalarAudit.lean AuditBridge.lean LinearReadout.lean

if [[ $# == 0 ]]; then
  echo 'Lean checks completed. Pass --external to run Nanoda as well.'
  exit 0
fi
[[ $# == 1 && $1 == --external ]] || { echo 'Usage: bash audit/verify.sh [--external]' >&2; exit 2; }
exporter=$(command -v "${LEAN4EXPORT:-lean4export}")
checker=$(command -v "${NANODA:-nanoda_bin}")
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
for phase in original alternative readout; do
  cfg=audit/$phase.json
  module=WidthOne
  if [[ $phase == alternative ]]; then module=AuditBridge; fi
  if [[ $phase == readout ]]; then module=LinearReadout; fi
  echo "Exporting $module and checking the selected theorems with Nanoda"
  python3 -c 'import json,sys; print(*json.load(open(sys.argv[1]))["pp_declars"],sep="\n")' "$cfg" > "$tmp/names"
  mapfile -t roots < "$tmp/names"
  [[ ${#roots[@]} -gt 0 ]]
  "${lakecmd[@]}" env "$exporter" "$module" -- "${roots[@]}" > "$tmp/proofs.ndjson"
  python3 audit/check_export.py "$cfg" "$tmp/proofs.ndjson"
  "$checker" "$cfg" < "$tmp/proofs.ndjson" | tee "$tmp/report"
  grep -Eq '^Checked [0-9]+ declarations with no errors' "$tmp/report"
  if [[ $phase == original ]]; then
    python3 audit/negative_control.py "$checker" "$cfg" "$tmp/proofs.ndjson"
  fi
done
