"""Check the paper/Lean distribution offline from a clean checkout."""
import hashlib
import json
from pathlib import Path
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]


def check(ok, message):
    if not ok:
        raise SystemExit(message)


def read(path):
    return path.read_text(encoding="utf-8")


def check_manifest():
    entries = {}
    for row in read(ROOT / "SHA256SUMS").splitlines():
        match = re.fullmatch(r"([0-9a-f]{64})  (.+)", row)
        check(match is not None, "Malformed checksum entry")
        digest, name = match.groups()
        p = ROOT / name
        check(p.resolve().is_relative_to(ROOT) and not p.is_symlink(), f"Unsafe path {name}")
        check(p.is_file() and name not in entries, f"Missing or duplicate file {name}")
        check(hashlib.sha256(p.read_bytes()).hexdigest() == digest, f"Changed file {name}")
        entries[name] = digest
    check({"paper/main.tex", "paper/paper.pdf", "CITATION.cff", "docs/TheoremMap.md",
           "scripts/verify_snapshot.py", "freeze/submission.json"} <= entries.keys(),
          "Required entry missing from SHA256SUMS")
    return entries


def check_links(entries):
    total = 0
    files = set(entries) | {"SHA256SUMS"}
    folders = {p.as_posix() for s in files for p in Path(s).parents}
    for name in sorted(files):
        if not name.endswith(".md"):
            continue
        doc = ROOT / name
        for label, href in re.findall(r"\[([^\]\n]+)\]\(([^)\n]+)\)", read(doc)):
            if href.startswith(("https://", "http://", "mailto:")):
                continue
            path, _, anchor = href.partition("#")
            target = (doc.parent / path).resolve() if path else doc
            check(target.is_relative_to(ROOT), f"{name} links outside repository")
            local = target.relative_to(ROOT).as_posix()
            check(local in files or local in folders, f"{name} has broken link {href}")
            if target.suffix == ".lean" and anchor:
                check(re.fullmatch("L[1-9][0-9]*", anchor), f"Invalid source anchor {href}")
                lines = read(target).splitlines()
                line = int(anchor[1:])
                check(line <= len(lines), f"Missing line in {href}")
                if label.startswith("`FW."):
                    short = label.strip("`").split(".")[-1]
                    check(re.search(r"\btheorem\s+" + re.escape(short) + r"\b", lines[line-1]),
                          f"{name} has a mismatched proof link for {label}")
            total += 1
    return total


def main():
    entries = check_manifest()
    subprocess.run([sys.executable, "-B", str(ROOT / "scripts/verify_snapshot.py")], check=True)
    targets = read(ROOT / "freeze/theorems.txt").splitlines()
    audit = json.loads(read(ROOT / "docs/Audit.json"))
    check(audit["submitted_manifest_sha256"] == entries["freeze/submission.json"],
          "The audit references a different submission")
    check(audit["targets"] == targets and audit["helper_count"] == 105,
          "The audit summary references a different list")
    for label, result in audit["sandbox"].items():
        if result["status"] == "accepted":
            kernels = result["kernel_reports"]
            check(result["exit"] == 0 and result["sandboxed"] is True and
                  len(kernels) == 6 and set(kernels.values()) == {"success"},
                  f"Incomplete kernel summary for {label}")
    mapping = read(ROOT / "docs/TheoremMap.md").split("## Where the arguments diverge")[0]
    mapped = re.findall(r"^\| [^|]+ \| \[`(FW\.\w+)`\]\([^)]+\.lean#L\d+\)", mapping, re.M)
    check(sorted(mapped) == sorted(targets), "The map must link each frozen target exactly once")
    claims = read(ROOT / "docs/Claims.md")
    check(re.findall(r"^\| [^|]+ \| `(FW\.\w+)` \|", claims, re.M) == targets,
          "The index differs from the frozen roster")
    types = re.sub(r" := by sorry\b", "", read(ROOT / "Challenge.lean")).strip()
    check(types == claims.split("```lean\n", 1)[1].split("```", 1)[0].strip(),
          "Types in the index differ from Challenge.lean")
    count = check_links(entries)
    print(f"Verified {len(entries)} checksums, {count} local links and {len(targets)} theorem mappings.")


if __name__ == "__main__":
    main()
