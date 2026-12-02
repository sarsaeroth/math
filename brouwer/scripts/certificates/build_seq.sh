#!/bin/bash
# sequential builds with per-module time/memory
cd "$(dirname "$0")/../../lean"
for m in "$@"; do
  echo "=== $m $(date +%T)"
  /usr/bin/time -f "TIME $m wall=%e s user=%U s maxrss=%M KB" lake build MathFormal.Simplicial.$m 2>&1 | grep -v "^warning\|^trace\|linter\|^Note\|^$" | grep -E "error|TIME|Built|✖|took|⊢" | head -60
  st=${PIPESTATUS[0]}
done
