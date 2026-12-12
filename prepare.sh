#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export MATHLIB_NO_CACHE_ON_UPDATE=1
lake update
# Use only the imports required by these six chapters.
imports=$(find 0?-*/ -name .lake -prune -o -name '*.lean' -exec sed -n 's/^import \(Mathlib[^ ]*\).*/\1/p' {} + | sort -u)
test -n "$imports"
lake exe cache get $imports
