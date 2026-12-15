#!/usr/bin/env bash
# Generate, check and discard both multiplication tables.
set -euo pipefail
src=$(cd "$(dirname "$0")" && pwd)
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
cd "$work"
unset PYTHONOPTIMIZE
export PYTHONDONTWRITEBYTECODE=1
python3 -B "$src/planes.py" > coordinates.txt
c++ -std=c++17 -O2 "$src/algebra.cpp" -o algebra
./algebra < coordinates.txt > raw.txt
diff -u "$src/raw.txt" raw.txt
sha256sum -c "$src/raw.sha256"
./algebra corrected < coordinates.txt > corrected.txt
diff -u "$src/corrected.txt" corrected.txt
sha256sum -c "$src/corrected.sha256"
for p in socle symmetry; do
  python3 -B "$src/$p.py" > "$p.txt"
  diff -u "$src/$p.txt" "$p.txt"
  echo "$p.txt agrees"
done

