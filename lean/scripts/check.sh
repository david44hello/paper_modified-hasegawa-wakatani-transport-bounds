#!/usr/bin/env bash
# Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
# version 6.20 - Check the frozen files, all statement headers, both maps and a single full-library axiom probe.
set -euo pipefail
cd -- "$(dirname -- "$0")/.."

sha256sum --quiet -c FROZEN_STATEMENTS_SHA256SUMS

# One header per line-start theorem. Local bindings stay in the header.
headers=$(awk '
    /^theorem / { if (active) exit 1; active=1; rows++ }
    active { if (sub(/ :=$/, "")) active=0; print }
    END { if (active || rows!=540) exit 1 }
' Transport/Paper/Statements.lean | sha256sum | cut -d' ' -f1)
if [[ $headers != 515b49f2a594681294714300b3fd748bdc438ebf0eac8aa6ee55ba65e5dbe765 ]]; then
    echo "The 540 statement headers have changed." >&2
    exit 1
fi

export LEAN_NUM_THREADS=${LEAN_NUM_THREADS:-1}
exec python3 -B scripts/audit.py "$@"
