#!/usr/bin/env bash
# Run with Lean and the pinned Mathlib on the search path.
set -euo pipefail
cd "$(dirname "$0")"
mkdir -p .lake
out=$(mktemp -d "$PWD/.lake/check-XXXXXXXX")
export LEAN_PATH="$out${LEAN_PATH:+:$LEAN_PATH}"
lean --version
lean -j2 -o "$out/GreedyBits.olean" GreedyBits.lean
lean -j2 Audit.lean | tee "$out/audit.txt"
for name in $(sed -n 's!^#print axioms !!p' Audit.lean); do
  grep -Eq "^'$name' (depends on axioms: \[(propext|Classical.choice|Quot.sound)(, (propext|Classical.choice|Quot.sound))*\]|does not depend on any axioms)$" "$out/audit.txt"
done
LEAN_NUM_THREADS=1 leanchecker -v GreedyBits
echo 'Kernel replay completed.'
