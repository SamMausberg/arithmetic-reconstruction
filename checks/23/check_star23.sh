#!/bin/sh
# Reproduce the 124 nonzero determinants for the four-dimensional case.
# Requires a C++17 compiler and a POSIX shell. Run with sh check_star23.sh.
set -eu
cd "$(dirname "$0")"
build=$(mktemp -d)
trap 'rm -f "$build/check"; rmdir "$build"' EXIT
c++ -std=c++17 -O3 -Wall -Wextra -pedantic evaluate_star23.cpp -o "$build/check"
"$build/check"
