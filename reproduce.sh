#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
tmp=$(cd "$tmp" && pwd)

echo "Reproducing 01-greedy-bits"
(
  cd 01-greedy-bits
  python3 check.py
)

echo "Reproducing 02-squarefree-two-up"
(
  cd 02-squarefree-two-up
  python3 graphs.py
)

echo "Reproducing 03-density-estimates"
(
  cd 03-density-estimates
  python3 graphs.py
)

echo "Reproducing 04-rainbow-matchings"
(
  cd 04-rainbow-matchings
  python3 graphs.py
)

echo "Reproducing 05-pandigital-ratios"
(
  cd 05-pandigital-ratios
  python3 check.py
  c++ -std=c++17 -O3 exhaustive.cpp -o "$tmp/exhaustive"
  "$tmp/exhaustive" > "$tmp/winners.txt"
  tail -n +2 figures/maxima.csv | cut -d, -f1,3,4 | tr ',' ' ' | diff -u "$tmp/winners.txt" -
)

echo "Reproducing 06-equal-totients"
(
  cd 06-equal-totients
  python3 search.py --verify
  python3 search.py
  python3 figures.py
)

echo "Reproducing 07-sun-antichains"
(
  cd 07-sun-antichains
  python3 graphs.py
)

echo "Reproducing 08-gerasimov-chains"
(
  cd 08-gerasimov-chains
  python3 graphs.py
)
