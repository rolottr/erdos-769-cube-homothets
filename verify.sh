#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export LEAN_NUM_THREADS=1
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
sha256sum --check --quiet SHA256SUMS
pin=384a0d0e79b08027ae992a3feda8fa75c794806a
curl --fail --silent --show-error --location --retry 3 --max-time 60 \
  "https://raw.githubusercontent.com/google-deepmind/formal-conjectures/$pin/FormalConjectures/ErdosProblems/769.lean" \
  -o "$work/upstream"
python3 scripts/check_source.py "$work/upstream"
python3 scripts/gate0.py

if [[ ! -f .lake/packages/mathlib/.lake/build/lib/lean/Mathlib.olean ]]; then
  lake exe cache get
fi
rm -rf .lake/build
modules=()
for source in Camp/*.lean; do
  name=$(basename "$source" .lean)
  modules+=("Camp.$name")
done
lake build "${modules[@]}"
python3 - <<'PY'
import json, subprocess
for package in json.load(open("lake-manifest.json"))["packages"]:
    path = ".lake/packages/" + package["name"]
    rev = subprocess.check_output(["git", "-C", path, "rev-parse", "HEAD"], text=True).strip()
    if rev != package["rev"]:
        raise SystemExit(f"Revision mismatch for {path}")
print("Pinned dependency revisions match")
PY
checker="$(lean --print-prefix)/bin/leanchecker"
for module in "${modules[@]}"; do
  echo "Replaying $module"
  lake env "$checker" "$module"
done
python3 scripts/audit.py
sha256sum --check --quiet SHA256SUMS
echo "Verification passed"
