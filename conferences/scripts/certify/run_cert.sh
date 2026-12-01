#!/bin/bash
# Rigorous Arb certificate of a frozen fresh-seed point (see METHOD.md).
# Usage: ./run_cert.sh ../points/V24g_params.txt certV24g.log [PREV]
# Requires python-flint (Arb). Settings below are those used for the logs in this directory.
set -e
cd "$(dirname "$0")"; export TMPDIR=$PWD/tmp; mkdir -p tmp run
export PARAMS=$(realpath "$1") CACHE=$PWD/run/cache LOG=${2:-cert.log}
export TOL=1e-36 PREC=180 NDEG=48 NQ=24 YP=28 YT=28 YI=16 RU=${RU:-13} NPROC=${NPROC:-16} PREV=${3:-0.3929021680349}
python3 certg.py > run/stdout.log 2> run/stderr.log
