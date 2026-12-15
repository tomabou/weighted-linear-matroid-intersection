#!/usr/bin/env bash
# Run in a trusted source checkout, from any working directory.
set -euo pipefail
cd -- "$(dirname -- "$0")"
if [[ -n "${WMI_LEAN_BIN:-}" ]]; then
  export PATH="$WMI_LEAN_BIN:$PATH"
fi
exec python3 -B scripts/replay.py "$@"
