#!/usr/bin/env bash
# Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
# version 1.00 - Run the complete replay or an individual stage with persistent receipts.
set -euo pipefail
cd -- "$(dirname -- "$0")/.."
exec python3 -B scripts/replay.py "$@"
