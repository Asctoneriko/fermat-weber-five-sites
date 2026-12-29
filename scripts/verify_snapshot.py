"""Check the 48 submitted files before running the tools. No Lean code runs here."""
from pathlib import Path
import hashlib
import json

root = Path(__file__).resolve().parent.parent
marker = root / "freeze/submission.json"
digest = "36398c8404b6d963f7e95925b1910e7f3d956331a237c5855c08c893dbdead1f"


def require(ok, msg):
    if not ok:
        raise SystemExit(msg)


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


require(not marker.is_symlink() and sha(marker) == digest, "Unrecognized submission manifest")
expected = json.loads(marker.read_text(encoding="utf8"))
require(len(expected) == 48, "Wrong submission size")
for rel, ref in expected.items():
    path = root / rel
    require(path.resolve().is_relative_to(root) and not path.is_symlink() and path.is_file()
            and sha(path) == ref, "Locked input changed or missing " + rel)
for path in root.rglob("*"):
    rel = path.relative_to(root)
    if rel.parts[0] in (".git", ".lake"):
        continue
    require(not path.is_symlink(), "Unexpected symbolic link " + str(rel))
    if path.suffix in (".lean", ".olean", ".ilean", ".so", ".dll") or path.name.startswith("lakefile."):
        require(rel.as_posix() in expected, "Unrecorded build input " + str(rel))
names = (root / "freeze/theorems.txt").read_text().splitlines()
cfg = json.loads((root / "comparator.json").read_text())
require(len(names) == len(set(names)) == 17 and cfg["theorem_names"] == names,
        "Inconsistent challenge roster")
helpers = (root / "scripts/helpers.txt").read_text().splitlines()
require(len(set(helpers + names)) == 122, "Incomplete audit list")
print("Locked submission verified", digest, len(names), "targets", len(helpers), "helpers")
