#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
test "$(uname -s)" = Linux
command -v bwrap
# elan exposes shims; the optional kernel binaries live in the pinned prefix.
export PATH="$(lean --print-prefix)/bin:$PATH"
python3 scripts/check-sources.py
# No --inadvisably-no-sandbox, no input exports, and no disabling NanoDa.
lake comparator --config comparator.json
