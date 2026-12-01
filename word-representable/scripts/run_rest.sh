#!/bin/sh
# waits for n=11 audit, then runs n=12 and n=13 under a memory cap, waiting for memory headroom first
cd "$(dirname "$0")"
while pgrep -f "audit_nt.py 11" >/dev/null; do sleep 30; done
for n in 12 13; do
  while :; do
    p=$(awk '/^some/ {split($3,a,"="); print int(a[2])}' /proc/pressure/memory)
    av=$(free -m | awk '/^Mem/ {print $7}')
    [ "$p" -le 5 ] && [ "$av" -ge 6000 ] && break
    echo "waiting n=$n: pressure avg60=$p available=${av}MB" ; sleep 180
  done
  systemd-run --user --scope -q -p MemoryMax=2G -p MemorySwapMax=0 sh -c "./plantri -Pc2m2 -a $n 2>/dev/null | .venv/bin/python -I -W ignore audit_nt.py $n audit patterns_n13.json"
  echo "exit n=$n status $?"
done
