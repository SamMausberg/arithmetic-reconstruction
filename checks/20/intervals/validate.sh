#!/usr/bin/env bash
# Run at the top level of the extracted directory. Do not use python -O.
set -eu
mkdir -p build-checks
python3 triple.py example.json > build-checks/optimal.json
diff -u optimal.json build-checks/optimal.json
python3 triple.py --storage example.json > build-checks/cells.json
diff -u cells.json build-checks/cells.json
for file in checks extra one_space solver_test storage_test joint homology entropy_test; do
  python3 "$file.py" > "build-checks/$file.txt"
  diff -u "$file.txt" "build-checks/$file.txt"
  echo "$file passed"
done
