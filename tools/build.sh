#!/usr/bin/env bash
# Run with bash. The volume and the extracts use the same chapters.
set -euo pipefail
cd "$(dirname "$0")/../manuscript"
mkdir -p build
export SOURCE_DATE_EPOCH=1797336000
export FORCE_SOURCE_DATE=1
typeset_volume() {
  local job="$1" pass previous='' digest
  for pass in 1 2 3 4 5 6; do
    printf '%s, pdfLaTeX pass %s\n' "$job" "$pass"
    if ! pdflatex -no-shell-escape -halt-on-error -file-line-error -interaction=nonstopmode \
          -output-directory=build "$job.tex" >"build/$job-$pass.log" 2>&1; then
      tail -40 "build/$job-$pass.log"
      return 1
    fi
    digest=$(cat "build/$job.aux" "build/$job.out" | cksum)
    if [[ "$digest" = "$previous" ]]; then
      if grep -E 'undefined (references|citations)|multiply defined|multiply-defined|duplicate ignored|Overfull|Underfull|Missing character|has been referenced but does not exist|Rerun to get cross-references right|Label\(s\) may have changed|Token not allowed in a PDF string' "build/$job.log"; then
        echo 'Inspect the LaTeX log before using this PDF.' >&2
        return 1
      fi
      printf '%s, %s bytes\n' "$job.pdf" "$(wc -c < "build/$job.pdf")"
      return 0
    fi
    previous="$digest"
  done
  echo 'The auxiliary files did not stabilize after six runs.' >&2
  return 1
}
typeset_volume Arithmetic-reconstruction
python3 -B ../tools/extracts.py
typeset_volume Finite-witnesses
python3 -B ../tools/extracts.py --check
for job in Arithmetic-reconstruction Finite-witnesses; do
  if ! cmp -s "build/$job.pdf" "../$job.pdf"; then
    cp "build/$job.pdf" "../$job.pdf"
  fi
done
