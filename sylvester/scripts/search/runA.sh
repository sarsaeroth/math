#!/bin/bash
# Driver for search A: N=100, primes 3 .. 1e13 in chunks of 1e11.
cd "$(dirname "$0")"
N=100
STEP=100000000000
run() { # lo hi
  f=resultsA/A_N${N}_$1_$2.txt
  if grep -q "^# DONE" "$f" 2>/dev/null; then return; fi
  ./searchA $1 $2 $N > "$f.tmp" 2>>logs/runA.err && mv "$f.tmp" "$f"
  echo "$(date '+%F %T') $(tail -1 $f)" >> logs/runA.log
}
run 3 $STEP
lo=$STEP
while [ $lo -lt 10000000000000 ]; do hi=$((lo+STEP)); run $lo $hi; lo=$hi; done
echo "$(date '+%F %T') ALL DONE" >> logs/runA.log
