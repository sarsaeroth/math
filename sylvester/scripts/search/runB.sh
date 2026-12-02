#!/bin/bash
# Driver for search B (full orbits mod p): 0..1e9 in 1e8 chunks, then to 1e10 in 5e8 chunks.
cd "$(dirname "$0")"
run() { # lo hi
  f=resultsB/B_$1_$2.txt
  if grep -q "^# DONE" "$f" 2>/dev/null; then return; fi
  ./searchB $1 $2 > "$f.tmp" 2>>logs/runB.err && mv "$f.tmp" "$f"
  echo "$(date '+%F %T') $(tail -1 $f)" >> logs/runB.log
}
lo=0; while [ $lo -lt 1000000000 ]; do hi=$((lo+100000000)); run $lo $hi; lo=$hi; done
while [ $lo -lt 10000000000 ]; do hi=$((lo+500000000)); run $lo $hi; lo=$hi; done
echo "$(date '+%F %T') ALL DONE" >> logs/runB.log
