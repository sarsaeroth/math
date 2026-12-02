#!/bin/bash
# Continuation of search B past 10^10 (OEIS A180871 already covers p < 10^10).
# Waits for runB.sh to finish, then runs [1e10, 3e10) in resumable 2e8 blocks.
# Re-running this script skips completed blocks (files containing '# DONE').
cd "$(dirname "$0")"
while pgrep -f "bash ./runB.sh" > /dev/null; do sleep 60; done
run() { # lo hi
  f=resultsB/B_$1_$2.txt
  if grep -q "^# DONE" "$f" 2>/dev/null; then return; fi
  ./searchB $1 $2 > "$f.tmp" 2>>logs/runB.err && mv "$f.tmp" "$f"
  echo "$(date '+%F %T') $(tail -n 1 $f)" >> logs/runB.log
}
lo=10000000000
while [ $lo -lt 30000000000 ]; do hi=$((lo+200000000)); run $lo $hi; lo=$hi; done
echo "$(date '+%F %T') ALL DONE (to 3e10)" >> logs/runB.log
