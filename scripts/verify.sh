#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
python3 scripts/check-sources.py
python3 scripts/check-locked-dependencies.py
lake build
python3 verify.py
bash scripts/verify-comparator.sh
python3 scripts/verify-independent.py
python3 scripts/comparator-controls.py
