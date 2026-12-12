#!/usr/bin/env bash
# Build the isolated statement first so the proof can be copied unchanged upstream.
set -euo pipefail
cd "$(dirname "$0")"
mkdir -p .lake
out=$(mktemp -d "$PWD/.lake/check-XXXXXXXX")
mkdir -p "$out/OMAReductions"
export LEAN_PATH="$out${LEAN_PATH:+:$LEAN_PATH}"
lean --version
mod=OMAReductions/R_oeis_a339883_R2_H2_R1
lean -j2 -o "$out/$mod.olean" "$mod.lean"
lean -j2 -o "$out/TotientPair.olean" TotientPair.lean
lean -j2 Audit.lean | tee "$out/audit.txt"
test "$(grep -c '^#print axioms ' Audit.lean)" -eq 8
for name in $(sed -n 's!^#print axioms !!p' Audit.lean); do
  grep -Fxq "'$name' depends on axioms: [propext, Classical.choice, Quot.sound]" "$out/audit.txt"
done
LEAN_NUM_THREADS=1 leanchecker -v OMAReductions.R_oeis_a339883_R2_H2_R1
LEAN_NUM_THREADS=1 leanchecker -v TotientPair
echo 'Kernel replay completed.'
