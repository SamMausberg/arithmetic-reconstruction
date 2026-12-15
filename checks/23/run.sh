#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
export PYTHONDONTWRITEBYTECODE=1
unset PYTHONOPTIMIZE
export OPENBLAS_NUM_THREADS=1 PYTHONHASHSEED=0
for script in *.py; do
    name=${script%.py}
    python3 "$script" > "$out/$name.txt"
    diff -u "$name.txt" "$out/$name.txt"
    echo "Passed 23/$script"
done
sh check_star23.sh > "$out/star23.txt"
diff -u star23.txt "$out/star23.txt"
echo "Passed 23/evaluate_star23.cpp"
