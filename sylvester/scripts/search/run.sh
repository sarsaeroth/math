#!/bin/bash
# Driver for search C (critical orbit of 1/2): resumable blocks; re-running skips completed blocks.
cd "$(dirname "$0")"
run() { # lo hi
  f=results/C_$1_$2.txt
  if grep -q "^# DONE" "$f" 2>/dev/null; then return; fi
  nice -n 10 ./searchC $1 $2 > "$f.tmp" 2>>logs/run.err && mv "$f.tmp" "$f"
  echo "$(date '+%F %T') $(tail -n 1 $f)" >> logs/run.log
}
lo=0; while [ $lo -lt 1000000000 ]; do hi=$((lo+100000000)); run $lo $hi; lo=$hi; done
while [ $lo -lt 10000000000 ]; do hi=$((lo+500000000)); run $lo $hi; lo=$hi; done
echo "$(date '+%F %T') ALL DONE" >> logs/run.log
