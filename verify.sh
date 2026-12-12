#!/usr/bin/env bash
# Run from a shared, pinned Mathlib environment. Each chapter builds in isolation.
set -euo pipefail
cd "$(dirname "$0")"
export LEAN_NUM_THREADS=1
mkdir -p .lake
out=$(mktemp -d "$PWD/.lake/run-XXXXXXXX")
chapters=(0?-*/)
test "${#chapters[@]}" -eq 8
for chapter in "${chapters[@]}"; do
  chapter=${chapter%/}
  echo "Checking $chapter"
  if find "$chapter" -name .lake -prune -o -name '*.lean' -print0 | xargs -0 grep -nE '(^|[^a-zA-Z0-9_])(sorry|admit|native_decide|axiom)([^a-zA-Z0-9_]|$)'; then
    echo "Unexpected proof placeholder or axiom." >&2
    exit 1
  fi
  bash "$chapter/verify.sh" 2>&1 | tee "$out/$chapter.log"
  python3 - "$chapter" "$out/$chapter.log" <<'PY'
from pathlib import Path
import sys
chapter, log = Path(sys.argv[1]), Path(sys.argv[2]).read_text().splitlines()
modules = sorted(".".join(p.relative_to(chapter).with_suffix("").parts)
                 for p in chapter.rglob("*.lean")
                 if ".lake" not in p.parts and p.name != "Audit.lean")
# A top-level import can cause leanchecker to replay dependencies a second time.
actual = sorted({line[len("replaying "):] for line in log if line.startswith("replaying ")})
if not modules or modules != actual:
    raise SystemExit(f"Kernel replay mismatch in {chapter}. Expected {modules}, saw {actual}")
names = [line.split()[-1] for line in (chapter/"Audit.lean").read_text().splitlines()
         if line.startswith("#print axioms ")]
if not names or len(set(names)) != len(names):
    raise SystemExit(f"Missing or duplicate checks in {chapter}")
for name in names:
    if not any(row.startswith(f"'{name}' ") for row in log):
        raise SystemExit(f"Missing audit of {name} in {chapter}")
print(f"{chapter} passed {len(modules)} kernel replays and {len(names)} axiom checks.")
PY
done
