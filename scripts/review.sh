#!/usr/bin/env bash
set -euo pipefail
umask 077
test "$#" = 1 || { echo "Usage: bash scripts/review.sh NEW-REPORT-DIRECTORY" >&2; exit 2; }
test "$(uname -s)" = Linux
test "$(id -u)" -ne 0
report="$(realpath -m -- "$1")"
cd "$(dirname "$0")/.."
test ! -e "$report"
test ! -e .lake
sha256sum -c SHA256SUMS
python3 -B scripts/verify_snapshot.py
python3 -B scripts/test_verify.py
python3 -B scripts/verify.py --out "$report"
python3 -B - "$report" <<'PY'
import json, sys
from pathlib import Path
out = Path(sys.argv[1])
run = json.loads((out / "run.json").read_text())
required = {"build", "audit", "type_probe", "prerequisites", "smoke-check", "smoke-negative",
            "smoke-comparator", "static", "check", "negative", "baseline", "comparator", "helper_names"}
if run["errors"] or run["scope"] != "full" or run["stage"] != "all" or not required <= run["results"].keys():
    sys.exit("Review incomplete")
if run["status"] != "all checks passed" or len(run["results"]["type_probe"]) != 17:
    sys.exit("Full positive evidence missing")
if (out/"negative-control.json").read_bytes() != (out/"baseline-control.json").read_bytes():
    sys.exit("Different control configurations")
print("Verified the full roster and both controls")
PY
