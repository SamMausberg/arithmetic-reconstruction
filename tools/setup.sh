#!/usr/bin/env bash
# Bootstrap a checkout without changing the user's default Python or Lean.
set -euo pipefail
cd "$(dirname "$0")/.."
root="$PWD"
export PATH="$root/.deps/lean-4.24.0-linux/bin:$PATH"
for tool in git pdflatex kpsewhich c++ sha256sum diff; do
    command -v "$tool" >/dev/null || { echo "Missing tool $tool" >&2; exit 1; }
done
for sty in newtxtext newtxmath amsmath amsthm enumitem microtype geometry booktabs \
  tabularx fancyhdr needspace tikz caption titlesec hyperref; do
    kpsewhich "$sty.sty" >/dev/null || { echo "Install the TeX package $sty" >&2; exit 1; }
done
if command -v uv >/dev/null; then
    if [[ ! -x .venv/bin/python ]]; then uv venv --python 3.12 .venv; fi
    uv pip install --python .venv/bin/python -r tools/requirements.txt
else
    if [[ ! -x .venv/bin/python ]]; then python3.12 -m venv .venv; fi
    .venv/bin/python -m pip install -r tools/requirements.txt
fi
export PATH="$root/.venv/bin:$PATH"
python3 -c 'import numpy, sympy, mpmath, pymupdf'
cd lean
if ! lean --version 2>/dev/null | grep -q 'version 4.24.0,'; then
    if command -v elan >/dev/null; then
        elan toolchain install "$(cat lean-toolchain)"
        export PATH="$HOME/.elan/bin:$PATH"
    elif [[ $(uname -sm) == 'Linux x86_64' ]]; then
        mkdir -p "$root/.deps"
        tmp=$(mktemp -d "$root/.deps/download.XXXXXX")
        trap 'rm -rf "$tmp"' EXIT
        (
            cd "$tmp"
            curl -fsSL --retry 4 -o lean.tar.zst \
              https://github.com/leanprover/lean4/releases/download/v4.24.0/lean-4.24.0-linux.tar.zst
            echo 'b14f5e5159219dd1a1956c3b806813319f5e94ccd5bdfd56f54520609a5bb5ec  lean.tar.zst' | sha256sum -c -
            tar --zstd -xf lean.tar.zst
            mv lean-4.24.0-linux "$root/.deps/"
        )
        hash -r
    else
        echo 'Install elan for this platform and rerun make setup.' >&2
        exit 1
    fi
fi
lean --version | grep 'version 4.24.0,'
# A shallow checkout avoids downloading the whole Mathlib git history.
mathlib=.lake/packages/mathlib
if [[ ! -e "$mathlib" ]]; then
    git -c advice.detachedHead=false clone --depth=1 --branch v4.24.0 \
        https://github.com/leanprover-community/mathlib4.git "$mathlib"
fi
test "$(git -C "$mathlib" rev-parse HEAD)" = f897ebcf72cd16f89ab4577d0c826cd14afaafc7
LEAN_NUM_THREADS=2 lake exe cache get
python3 -B verify.py --inventory
