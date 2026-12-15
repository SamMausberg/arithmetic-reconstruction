#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
export PYTHONDONTWRITEBYTECODE=1
unset PYTHONOPTIMIZE
for script in *.py; do
    name=${script%.py}
    python3 "$script" > "$out/$name.txt"
    diff -u "$name.txt" "$out/$name.txt"
    echo "Passed 22/$script"
done
