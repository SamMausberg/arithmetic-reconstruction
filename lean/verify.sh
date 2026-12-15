#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
# 'lake exe cache get' installs the dependencies on a new machine.
exec lake env python3 -B verify.py "$@"
