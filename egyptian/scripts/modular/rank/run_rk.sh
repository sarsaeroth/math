#!/bin/sh
# usage: sh run_rk.sh N1 N2 ...   (scan orders N_i; prints SPLIT lines where one class equation has several ranks)
cd "$(dirname "$0")"
for N in "$@"; do echo "Read(\"rk.g\"); RunOrder($N); QUIT;" | gap -q -o 8g 2>&1; done
