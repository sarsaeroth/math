#!/usr/bin/env bash
# Run every PARI/GP check script of the preprint and grep the outputs for failures.
#
# Each script runs under a 2 GB memory cap (systemd user scope, no swap) with the PARI/GP
# binary below. Outputs go to out/<script>.out; the outputs of the original runs are kept in
# reference_out/ for comparison. A script counts as failed if
#   - gp exits non-zero or prints a PARI error ("***"), or
#   - a line contains "FAIL", or a failure count "failures N" / "N failures" with N != 0.
# Lines that differ from the reference output (ignoring timings) are listed but do not count
# as failures by themselves.
#
# Usage: ./run_all.sh [script.gp ...]     (default: all check_r*.gp, i.e. check_r69_*.gp ... check_r80.gp)

set -u
cd "$(dirname "$0")"
GP="${GP:-$HOME/math/galois/tools/local/bin/gp}"
mkdir -p out

if [ "$#" -gt 0 ]; then scripts=("$@"); else scripts=(check_r*.gp); fi

total_fail=0
summary=()
for s in "${scripts[@]}"; do
  name="${s%.gp}"
  outf="out/${name}.out"
  # check_r69_aurif.gp needs the field data defined in aurif_fields.gp
  pre=()
  [ "$name" = "check_r69_aurif" ] && pre=(aurif_fields.gp)
  start=$(date +%s)
  systemd-run --user --scope -q -p MemoryMax=2G -p MemorySwapMax=0 \
    "$GP" -q -f "${pre[@]}" "$s" < /dev/null > "$outf" 2>&1
  rc=$?
  secs=$(( $(date +%s) - start ))
  # PARI errors (but not PARI's stack-size warnings) and explicit FAIL lines
  bad1=$(grep -n -E '\*\*\*|FAIL' "$outf" | grep -v 'Warning' || true)
  # failure counts: "failures N", "failures: N", or ": N failures" (a count right after a separator)
  bad2=$(grep -n -o -E 'failures?[ :=]*[0-9]+|(^|[:;,(]) *[0-9]+ failures' "$outf" \
         | grep -E '(failures?[ :=]*0*[1-9][0-9]*|[:;,( ]0*[1-9][0-9]* failures)$' || true)
  bad=$(printf '%s\n%s' "$bad1" "$bad2" | sed '/^$/d')
  status=ok
  if [ "$rc" -ne 0 ] || [ -n "$bad" ]; then status=FAILED; total_fail=$((total_fail+1)); fi
  ndiff=0
  if [ -f "reference_out/${name}.out" ]; then
    ndiff=$(diff <(grep -v -i -E 'wall time|^real|^user|^sys|time:? [0-9]' "reference_out/${name}.out") \
                 <(grep -v -i -E 'wall time|^real|^user|^sys|time:? [0-9]' "$outf") | grep -c '^[<>]' || true)
  fi
  summary+=("$(printf '%-24s %-7s exit=%-3s %5ss  lines differing from reference: %s' "$s" "$status" "$rc" "$secs" "$ndiff")")
  if [ -n "$bad" ]; then echo "== $s: failure lines"; echo "$bad"; fi
done

echo
echo "Summary"
printf '%s\n' "${summary[@]}"
echo "scripts with failures: $total_fail of ${#scripts[@]}"
exit $(( total_fail > 0 ))
