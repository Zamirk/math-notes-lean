#!/usr/bin/env bash
# Run with Lean and the pinned Mathlib on the search path.
set -euo pipefail
cd "$(dirname "$0")"
mkdir -p .lake
out=$(mktemp -d "$PWD/.lake/check-XXXXXXXX")
mkdir -p "$out/Pandigital"
export LEAN_PATH="$out${LEAN_PATH:+:$LEAN_PATH}"
lean --version
for file in Pandigital/RatioBound Pandigital/Carry Pandigital/Families Pandigital/Small Pandigital/Zero Pandigital/One Pandigital/Two Pandigital; do
  echo "Checking $file"
  lean -j2 -o "$out/$file.olean" "$file.lean"
done
lean -j2 Audit.lean | tee "$out/audit.txt"
for name in $(sed -n 's!^#print axioms !!p' Audit.lean); do
  grep -Eq "^'$name' (depends on axioms: \[(propext|Classical.choice|Quot.sound)(, (propext|Classical.choice|Quot.sound))*\]|does not depend on any axioms)$" "$out/audit.txt"
done
for module in Pandigital.RatioBound Pandigital.Carry Pandigital.Families Pandigital.Small Pandigital.Zero Pandigital.One Pandigital.Two Pandigital; do
  LEAN_NUM_THREADS=1 leanchecker -v "$module"
done
echo 'Kernel replay completed.'
