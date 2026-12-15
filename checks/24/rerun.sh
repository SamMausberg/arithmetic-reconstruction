#!/bin/sh
# Replay each check with assertions enabled and compare its saved output.
set -eu
cd "$(dirname "$0")"
unset PYTHONOPTIMIZE
export PYTHONHASHSEED=0 PYTHONUTF8=1 OPENBLAS_NUM_THREADS=1
scratch=$(mktemp -d)
trap 'rm -rf "$scratch"' EXIT
count=0
for program in ./*.py
do
    name=${program%.py}
    "${PYTHON:-python3}" -B "$program" > "$scratch/current"
    diff -u "$name.txt" "$scratch/current"
    printf '%s agrees\n' "$program"
    count=$((count + 1))
done
printf '%d output files matched.\n' "$count"
