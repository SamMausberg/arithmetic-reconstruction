#!/usr/bin/env bash
# Run the new tests independently or as the last part of checks/run.sh.
set -euo pipefail
cd "$(dirname "$0")"
export PYTHONDONTWRITEBYTECODE=1
unset PYTHONOPTIMIZE
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
for name in exterior wheel simplex probes; do
  python3 "$name.py" > "$out/$name.txt"
  diff -u "$name.txt" "$out/$name.txt"
  echo "Passed 20/$name.py"
done
cp -r intervals "$out/"
(cd "$out/intervals" && bash validate.sh)
(
  cd supplement
  python3 Check-intervals.py
  python3 Check-arrangement-review.py
) > "$out/originals.txt"
diff -u supplement/expected.txt "$out/originals.txt"
echo "Passed the two checks supplied with the corrected note"
