#!/usr/bin/env bash
# WSL only, serial so it can run alongside the original two chains.
set -euo pipefail
cd "$(dirname "$0")/.."
py="${PYTHON:-python3}"
mode=all
if [[ $# -gt 0 ]]; then mode=$1; fi
case "$mode" in all|exact|numeric) ;; *) echo 'usage: bash reproduce_weyl.sh [all|exact|numeric]' >&2; exit 64;; esac
dir=$(mktemp -d "$PWD/logs/replay-weyl.XXXXXXXX")
printf 'Replay directory %s mode=%s\n' "$dir" "$mode"
if [[ "$mode" != numeric ]]; then
    # audit_weyl runs cert_p4_weyl from source,
    # compares the full output and independently computes Gram traces.
    bash src/guard.sh "$py" -Bu src/audit_weyl.py | tee "$dir/audit_weyl.log"
    cmp logs/audit_weyl.log "$dir/audit_weyl.log"
fi
if [[ "$mode" != exact ]]; then
    bash src/guard.sh "$py" -Bu src/check_p4_weyl.py --n 1024 --seed 2026122755 | tee "$dir/check_p4_weyl.log"
    bash src/guard.sh "$py" -Bu src/check_p4_cycles.py --n 768 --seed 2026122754 | tee "$dir/check_p4_cycles.log"
fi
printf 'PASS replay weyl %s\n' "$mode"
