"""Run from a reviewed copy with Python 3.11+. See docs/Verification.md."""
import argparse
from datetime import datetime, timezone
import hashlib
import json
import os
from pathlib import Path
import platform
import re
import shutil
import subprocess
import sys
import tempfile
import tomllib

ROOT = Path(__file__).resolve().parent.parent
TOOLCHAIN = "leanprover/lean4:v4.37.1"
COMMIT = "6be762c4573d467cf3159beda61a8e74cc269a36"
AXIOMS = {"propext", "Quot.sound", "Classical.choice"}
KERNELS = {"Lean default": "leanchecker", "Lean paranoid": "leanchecker-paranoid",
           "lean4lean": "lean4lean", "nanoda": "nanoda_bin", "con-leche": "con-leche",
           "con-ron": "con-ron"}
STAGES = ("all", "static", "audit", "build", "probe", "check", "negative", "comparator")
REQ = {"lean-toolchain", "lake-manifest.json", "lakefile.toml", "Challenge.lean",
       "Definitions.lean", "freeze/theorems.txt", "comparator.json"}


class Failed(Exception):
    pass


def require(ok, message):
    if not ok:
        raise Failed(message)


def read(path):
    return path.read_text(encoding="utf-8-sig")


def digest(path):
    with path.open("rb") as f:
        return hashlib.file_digest(f, "sha256").hexdigest()


def encode(obj):
    return json.dumps(obj, sort_keys=True, ensure_ascii=False, indent=2) + "\n"


def write(path, obj):
    path.write_text(encode(obj), encoding="utf-8", newline="\n")


def now():
    return datetime.now(timezone.utc).isoformat()


def read_json(path):
    def no_duplicates(pairs):
        require(len(dict(pairs)) == len(pairs), f"Duplicate JSON key in {path.name}")
        return dict(pairs)
    return json.loads(read(path), object_pairs_hook=no_duplicates)


def sources(base):
    files = {}
    for folder, dirs, leafs in os.walk(base):
        dirs[:] = [d for d in dirs if d not in {".lake", ".git", "__pycache__"}]
        for name in dirs + leafs:
            p = Path(folder) / name
            require(not p.is_symlink(), f"Symlink in source snapshot: {p}")
            if name in leafs:
                require(p.is_file(), f"Non-file in source snapshot: {p}")
                files[p.relative_to(base).as_posix()] = digest(p)
    return files


def without_comments(s):
    # Conservative source checks for this package's layout, separate from kernel validation.
    s = re.sub(r"/-.*?-/", " ", s, flags=re.S)
    return re.sub(r"--[^\n]*", " ", s)


def validate_config(cfg, names):
    require(set(cfg) == {"challenge_module", "solution_module", "theorem_names",
                         "permitted_axioms"}, "Unexpected comparator settings")
    require((cfg["challenge_module"], cfg["solution_module"]) == ("Challenge", "Solution"),
            "Unexpected module names")
    require(len(cfg["permitted_axioms"]) == 3 and set(cfg["permitted_axioms"]) == AXIOMS,
            "Unexpected axiom policy")
    require(cfg["theorem_names"] and len(cfg["theorem_names"]) == len(names)
            and cfg["theorem_names"] == names, "Theorem roster mismatch")


def inspect(base, files, scope):
    require(REQ | {"freeze/SHA256SUMS", "Solution.lean"} <= files.keys(),
            "Required sources or locks missing")
    require(read(base / "lean-toolchain").strip() == TOOLCHAIN, "Toolchain drift")
    frozen = set()
    for line in read(base / "freeze/SHA256SUMS").splitlines():
        if not line.strip():
            continue
        m = re.fullmatch(r"([a-fA-F0-9]{64})[ \t]+\*?(.+)", line)
        require(m, "Malformed frozen SHA-256 row")
        f = m[2].removeprefix("./")
        require(f not in frozen and files.get(f) == m[1].lower(), f"Frozen file mismatch: {f}")
        frozen.add(f)
    require(REQ <= frozen, f"Unfrozen inputs: {sorted(REQ - frozen)}")
    names = read(base / "freeze/theorems.txt").splitlines()
    require(names and len(names) == len(set(names)) and
            all(re.fullmatch(r"FW\.[\w']+", x) for x in names), "Invalid frozen roster")
    config = read_json(base / "comparator.json")
    validate_config(config, names)
    sub = base / "comparator-proved.json"
    if sub.exists():
        subset = read_json(sub)
        selected = subset["theorem_names"]
        require(len(selected) == len(set(selected)) and set(selected) <= set(names),
                "Invalid diagnostic roster")
        validate_config(subset, selected)
        if scope == "proved":
            config = subset
    else:
        require(scope == "full", "No diagnostic comparator-proved.json")
    lake = tomllib.loads(read(base / "lakefile.toml"))
    require(lake["defaultTargets"] == ["Solution"], "Expected Solution as the sole default")
    libs = {x["name"]: x for x in lake["lean_lib"]}
    require({"Solution", "Challenge", "Definitions", "Proofs"} <= libs.keys(),
            "Missing Lean library targets")
    require(libs["Solution"].get("roots", ["Solution"]) == ["Solution"]
            and "globs" not in libs["Solution"], "Unexpected default root/glob")
    manifest = read_json(base / "lake-manifest.json")
    require(manifest["packagesDir"] == ".lake/packages", "Unexpected package directory")
    deps = {}
    for pkg in manifest["packages"]:
        name = pkg["name"]
        require(re.fullmatch(r"[\w-]+", name) and name not in deps
                and pkg["type"] == "git" and re.fullmatch("[a-f0-9]{40}", pkg["rev"])
                and pkg["url"].startswith("https://github.com/"), f"Unpinned dependency: {name}")
        deps[name] = pkg["rev"]
    require(any(r["name"] == "mathlib" and r.get("rev") == deps["mathlib"]
                for r in lake["require"]), "Unpinned mathlib in lakefile")
    code = {p[:-5].replace("/", "."): without_comments(read(base / p))
            for p in files if p.endswith(".lean")}
    targets = re.findall(r"(?m)^\s*(?:public\s+)?theorem\s+([\w.']+)", code["Challenge"])
    targets = [n if n.startswith("FW.") else "FW." + n for n in targets]
    require(targets == names, "Frozen statements and roster disagree")
    require(len(re.findall(r"\bsorry\b", code["Challenge"])) == len(names),
            "Expected one placeholder per challenge theorem")
    imports = {m: set(re.findall(r"(?m)^\s*(?:public\s+)?(?:meta\s+)?import\s+(?:all\s+)?([\w.]+)",
                                 text)) & code.keys() for m, text in code.items()}

    def closure(module):
        seen, todo = set(), [module]
        while todo:
            m = todo.pop()
            seen.add(m)
            todo.extend(imports[m] - seen)
        return seen

    trusted = closure("Challenge") - {"Challenge"}
    require("Definitions" in trusted and all(
        (m == "Definitions" or m.startswith("Definitions.")) and
        m.replace(".", "/") + ".lean" in frozen for m in trusted),
        "Challenge dependency drift")
    reachable = closure("Solution")
    require("Challenge" not in reachable and trusted <= reachable,
            "Invalid Solution dependencies")
    for m in reachable:
        require(not re.search(r"\b(?:sorry|sorryAx|admit|axiom|native_decide|debug\.skipKernelTC|"
                              r"Lean\.trustCompiler)\b", code[m]), f"Review required in module {m}")
    chosen = config["theorem_names"]
    return {"frozen": names, "config": config, "outside_scope": sorted(set(names) - set(chosen)),
            "closure": sorted(reachable), "git_revisions": deps}


def mutate(path, config):
    # Deliberately change a leaf declaration in the temporary solution only.
    text = read(path)
    pattern = r"(?ms)^(theorem[ \t]+example8\b.*?)(?=^end FW\s*\Z)"
    m = re.search(pattern, text)
    require(m and "FW.example8" in config["theorem_names"] and
            not re.search(r"(?m)^(?:theorem|def|lemma|namespace)\s", m[1][1:]),
            "No isolated final FW.example8 in this diagnostic scope")
    path.write_text(text[:m.start()] + "theorem example8 : True := by trivial\n\n" +
                    text[m.end():], encoding="utf-8", newline="\n")
    require(text != read(path), "Mutation missing")
    return "FW.example8"


def adjudicate(data, rc, config=None, negative=None):
    """Validate the report from the fixed 4.37.1 source, including all six kernels."""
    require(data.get("version") == "0.1.0" and data.get("sandboxed") is True,
            "Unknown report version or missing sandbox")
    report = data["report"]
    steps = ["resolve_dependencies"]
    if config is None:
        steps += ["build_report"]
    else:
        steps += ["build_challenge", "export_challenge", "build_solution", "export_solution"]
        used = report["config"]
        require(all(used.get(k) == v for k, v in config.items()), "Actual comparator setup drift")
        require(not used.get("definition_names") and not used.get("external_kernels")
                and not used.get("enable_nanoda"), "Unexpected extra configuration")
        if not negative:
            steps += ["compare_statements"]
    if not negative:
        steps += ["check_axioms"]
    for step in steps:
        require(report[step]["judgement"] == "success", f"Failed or skipped: {step}")
    kernels = {k: v["judgement"] for k, v in report["kernel_reports"].items()}
    require(set(kernels) == set(KERNELS), "Bundled checker list changed")
    if negative:
        mismatch = report["compare_statements"]
        require(rc == 1 and data["judgement"] == "failure" and mismatch["judgement"] == "failure"
                and f"theorem statement do not match: '{negative}'" in encode(mismatch["output"])
                and report["check_axioms"]["judgement"] == "skipped"
                and set(kernels.values()) == {"skipped"}, "Wrong reason for negative result")
    else:
        require(rc == 0 and data["judgement"] == "accepted"
                and set(kernels.values()) == {"success"}, "Incomplete or rejected kernel run")
    return {"steps_passed": steps, "kernel_reports": kernels, "expected_mismatch": negative}


def audit_lines(text, names):
    prints = re.findall(r"(?m)^theorem\s+([\w.']+)(?:\.\{[^}]*\})?\s", text)
    matches = re.findall(r"(?m)^'([^'\n]+)' (?:does not depend on any axioms|"
                         r"depends on axioms:\s*\[([^\]]*)\])", text)
    used = {name: sorted(x.strip() for x in raw.split(",") if x.strip()) for name, raw in matches}
    failures = [n for n in names if prints.count(n) != 1 or n not in used
                or not set(used[n]) <= AXIOMS]
    return {"axioms": used, "failed_or_missing": failures, "printed": prints,
            "complete": not failures and len(matches) == len(names) == len(prints)}


def make_type_probe(base, names):
    """Apply the actual proof terms at the types transcribed in the challenge."""
    raw = read(base / "Challenge.lean")
    parts = re.findall(r"(?ms)^theorem\s+(\w+)\s*(.*?)\s*:= by sorry", raw)
    code = ["import Solution", "namespace FW", "open Polynomial"]
    seen = []
    for name, decl in parts:
        if "FW." + name not in names:
            continue
        # Each binder in this reviewed challenge is explicit and parenthesized.
        level = 0
        for i, ch in enumerate(decl):
            if ch == ":" and not level:
                break
            level += int(ch == "(") - int(ch == ")")
        require(decl[i] == ":" and level == 0, "Malformed binder")
        binders = decl[:i].strip()
        prop = ("∀ " + binders + ", " if binders else "") + decl[i+1:].strip()
        code.append(f"example : {prop} := @FW.{name}")
        seen.append("FW." + name)
    require(set(seen) == set(names) and len(seen) == len(names), "Missing typed probes")
    return "\n\n".join(code + ["end FW", ""])


def smoke(base):
    (base / "lean-toolchain").write_text(TOOLCHAIN + "\n", encoding="utf-8")
    (base / "lakefile.toml").write_text(
        'name = "smoke"\ndefaultTargets = ["Solution"]\n'
        '[[lean_lib]]\nname = "Solution"\n[[lean_lib]]\nname = "Challenge"\n', encoding="utf-8")
    write(base / "lake-manifest.json", {"version": "1.3.0", "name": "smoke",
          "packagesDir": ".lake/packages", "lakeDir": ".lake", "fixedToolchain": False,
          "packages": []})
    for mod, proof in [("Solution", "rfl"), ("Challenge", "sorry")]:
        (base / (mod + ".lean")).write_text(
            f"namespace FW\ntheorem example8 (n : Nat) : n = n := by {proof}\nend FW\n",
            encoding="utf-8")
    config = {"challenge_module": "Challenge", "solution_module": "Solution",
              "theorem_names": ["FW.example8"], "permitted_axioms": sorted(AXIOMS)}
    write(base / "comparator.json", config)
    return config


def required_results(stage):
    require(stage in STAGES, "Unknown stage")
    keys = {"static"}
    if stage in {"all", "build", "audit"}:
        keys |= {"helper_names", "audit", "type_probe"}
    if stage in {"all", "build"}:
        keys.add("build")
    if stage in {"probe", "all", "check", "negative", "comparator"}:
        keys |= {"prerequisites", "smoke-check", "smoke-negative", "smoke-comparator"}
    if stage in {"all", "check"}:
        keys.add("check")
    if stage in {"all", "negative"}:
        keys |= {"negative", "baseline"}
    if stage in {"all", "comparator"}:
        keys.add("comparator")
    return keys


class Run:
    def __init__(self, args):
        self.opts = args
        self.out = args.out.resolve()
        self.work = (args.work_parent or Path(tempfile.gettempdir())).resolve()
        require(not self.out.is_relative_to(ROOT) and not self.work.is_relative_to(ROOT),
                "Logs and scratch must be outside the source tree")
        self.out.mkdir(mode=0o700, parents=True, exist_ok=False)
        self.state = {"started": now(), "stage": args.stage, "scope": args.scope,
                      "system": platform.platform(), "python": sys.version,
                      "commands": [], "results": {}, "errors": [], "status": "incomplete"}
        self.flush()

    def flush(self):
        write(self.out / "run.json", self.state)

    def command(self, label, base, *args, expect=True, is_json=False):
        dest = self.out / (label + (".json" if is_json else ".stdout"))
        err = self.out / (label + ".stderr")
        item = {"label": label, "cwd": str(base), "argv": list(args), "started": now(),
                "stdout": dest.name, "stderr": err.name}
        self.state["commands"].append(item)
        self.flush()
        print(f"[{label}] {' '.join(args)}", flush=True)
        with dest.open("xb") as stdout, err.open("xb") as stderr:
            proc = subprocess.run(args, cwd=base, stdin=subprocess.DEVNULL,
                                  stdout=stdout, stderr=stderr, check=False)
        item.update(exit=proc.returncode, finished=now(), sha256=digest(dest),
                    stderr_sha256=digest(err))
        self.flush()
        if expect:
            require(proc.returncode == 0, f"{label} exited {proc.returncode}, see {err.name}")
        return proc.returncode, dest

    def prepare(self):
        self.files = sources(ROOT)
        write(self.out / "snapshot.json", self.files)
        self.state["snapshot_sha256"] = digest(self.out / "snapshot.json")
        self.plan = inspect(ROOT, self.files, self.opts.scope)
        self.state["plan"] = self.plan
        self.state["results"]["static"] = "locks and source layout verified"
        self.config = self.plan["config"]
        self.flush()

    def check_tools(self, sandbox):
        _, lean = self.command("lean-version", ROOT, "lean", "--version")
        _, lake = self.command("lake-version", ROOT, "lake", "--version")
        require(COMMIT in read(lean) and "4.37.1" in read(lean) and "4.37.1" in read(lake),
                "Wrong Lean or Lake on PATH")
        self.command("git-version", ROOT, "git", "--version")
        for mode in ["check", "comparator"]:
            _, help_path = self.command(mode + "-help", ROOT, "lake", mode, "--help")
            require(all(flag in read(help_path) for flag in ["--json", "--paranoid"]),
                    f"Missing expected flags in {mode} --help")
        if not sandbox:
            return
        require(sys.platform == "linux" and os.geteuid() != 0 and os.getuid() != 0,
                "Need an ordinary Linux user")
        require(not any(k in os.environ for k in ["LAKE_CHECK_EXPORT", "COMPARATOR_BWRAP",
                    "LAKE_INADVISABLY_NO_SANDBOX", "LEAN_PATH", "LAKE_PKG_URL_MAP"]),
                "Remove environment overrides before review")
        _, prefix_file = self.command("lean-prefix", ROOT, "lean", "--print-prefix")
        bindir = Path(read(prefix_file).strip()) / "bin"
        for tool in [*KERNELS.values(), "leanexport"]:
            require((bindir / tool).is_file() and os.access(bindir / tool, os.X_OK),
                    f"Missing toolchain executable: {tool}")
        self.command("bwrap-version", ROOT, "bwrap", "--version")
        for share in [False, True]:
            self.command("bwrap-net" if share else "bwrap-isolated", ROOT,
                         "bwrap", "--ro-bind", "/", "/", "--tmpfs", "/tmp", "--dev", "/dev",
                         "--proc", "/proc", "--unshare-user", "--unshare-all", "--new-session",
                         "--die-with-parent", *(["--share-net"] if share else []),
                         "--chdir", "/", "--", "/bin/true")
        self.state["results"]["prerequisites"] = "Linux user namespace and bubblewrap probes passed"

    def stage_copy(self, base):
        for f in self.files:
            (base / f).parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(ROOT / f, base / f)
        require(sources(base) == self.files, "Clean-copy digest mismatch")
        require(not (base / ".lake").exists(), "Unexpected pre-existing .lake")

    def copy_packages(self, base):
        if self.opts.packages is None:
            return
        origin = self.opts.packages.resolve(strict=True)
        require(origin.name == "packages" and origin.parent.name == ".lake",
                "Expected an explicit .lake/packages directory")
        dest = base / ".lake/packages"
        dest.mkdir(parents=True)
        for name, rev in self.plan["git_revisions"].items():
            package = origin / name
            require(package.is_dir() and (package / ".git").is_dir(),
                    f"Expected full dependency worktree: {name}")
            _, ptr = self.command("pin-" + name, package, "git", "rev-parse", "HEAD")
            require(read(ptr).strip() == rev, "Wrong dependency HEAD: " + name)
            _, status = self.command("status-" + name, package, "git", "status", "--porcelain",
                                     "--untracked-files=normal")
            require(not read(status).strip(), "Dirty dependency: " + name)
            shutil.copytree(package, dest / name, symlinks=True)
        self.state["results"]["packages"] = "copied trusted local dependencies and artifacts"

    def audit(self, base):
        requested = self.config["theorem_names"]
        helpers = read(base / "scripts/helpers.txt").splitlines()
        require(helpers and len(set(helpers)) == len(helpers)
                and all(re.fullmatch(r"FW\.[\w.']+", x) for x in helpers)
                and not set(helpers) & set(self.plan["frozen"]), "Invalid helper names")
        names = requested + helpers
        self.state["results"]["helper_names"] = helpers
        source = self.out / "PrintAudit.lean"
        source.write_text("import Solution\n" + "".join(
            f"#print {n}\n#print axioms {n}\n" for n in names), encoding="utf-8", newline="\n")
        rc, path = self.command("print-audit", base, "lake", "env", "lean", str(source), expect=False)
        result = audit_lines(read(path), names)
        write(self.out / "axioms.json", result)
        self.state["results"]["audit"] = result
        require(rc == 0 and result["complete"], "Missing declarations or invalid axiom audit")
        # Supplementary elaboration test. It has no independent kernel or sandbox verdict.
        probe = self.out / "TypeProbe.lean"
        probe.write_text(make_type_probe(base, requested), encoding="utf-8", newline="\n")
        self.command("type-probe", base, "lake", "env", "lean", str(probe))
        self.state["results"]["type_probe"] = requested

    def build(self):
        with tempfile.TemporaryDirectory(prefix="fw-b-", dir=self.work) as temp:
            base = Path(temp)
            self.stage_copy(base)
            self.copy_packages(base)
            self.command("build", base, "lake", "build")
            require(sources(base) == self.files, "Source or lock drift after build")
            libs = base / ".lake/build/lib/lean"
            for m in self.plan["closure"]:
                require((libs / (m.replace(".", "/") + ".olean")).is_file(),
                        f"Missing default build output: {m}")
            require(not (libs / "Challenge.olean").exists(), "Challenge included in default build")
            self.state["results"]["build"] = "clean project build, default solution closure present"
            self.audit(base)

    def judge(self, stage, tiny=False):
        label = ("smoke-" if tiny else "") + stage
        with tempfile.TemporaryDirectory(prefix="fw-j-", dir=self.work) as temp:
            base = Path(temp)
            if tiny:
                cfg = smoke(base)
            else:
                self.stage_copy(base)
                cfg = self.config
            mode = "check" if stage == "check" else "comparator"
            extra = []
            if stage in ("negative", "baseline"):
                # Holding the one-name configuration fixed isolates the effect of the mutation.
                require("FW.example8" in cfg["theorem_names"], "Missing control theorem")
                cfg = {**cfg, "theorem_names": ["FW.example8"]}
                control = self.out / (label + "-control.json")
                write(control, cfg)
                extra = [f"--config={control}"]
            elif not tiny and self.opts.scope == "proved" and mode == "comparator":
                extra = ["--config=comparator-proved.json"]
            negative = mutate(base / "Solution.lean", cfg) if stage == "negative" else None
            snap = sources(base)
            write(self.out / (label + "-input.json"), snap)
            require(not (base / ".lake").exists(), "Pre-existing .lake before judgment")
            rc, path = self.command(label, base, "lake", mode, "--paranoid", "--json", *extra,
                                    expect=False, is_json=True)
            require(rc in (0, 1), f"{label} could not run, exit {rc}")
            require(sources(base) == snap, f"Source or lock drift during {label}")
            result = adjudicate(read_json(path), rc, cfg if mode == "comparator" else None, negative)
            self.state["results"][label] = result
            self.flush()

    def run(self):
        stage = self.opts.stage
        self.prepare()
        if stage == "static":
            return
        sandbox = stage not in ("build", "audit")
        self.check_tools(sandbox)
        if sandbox:
            for task in ("check", "negative", "comparator"):
                self.judge(task, tiny=True)
        if stage == "audit":
            self.audit(ROOT)
        for tag in ("build", "check", "negative", "comparator"):
            if stage in ("all", tag):
                try:
                    if tag == "build":
                        self.build()
                    else:
                        self.judge(tag)
                        if tag == "negative":
                            self.judge("baseline")
                except Exception as exc:
                    self.state["errors"].append(f"{tag}: {exc}")
                    self.flush()
        require(sources(ROOT) == self.files, "Original source changed during review")

    def finish(self):
        try:
            self.run()
        except Exception as exc:
            self.state["errors"].append(f"{type(exc).__name__}: {exc}")
        required = required_results(self.opts.stage)
        self.state["required_results"] = sorted(required)
        missing = required - set(self.state["results"])
        if missing:
            self.state["errors"].append(f"Missing evidence: {sorted(missing)}")
        ok = not self.state["errors"]
        full = self.opts.stage == "all" and self.opts.scope == "full"
        self.state.update(finished=now(), status="failed" if not ok else
                          ("all checks passed" if full else "requested stage or subset only"))
        self.flush()
        for error in self.state["errors"]:
            print(error, file=sys.stderr)
        print(self.state["status"], self.out)
        return 0 if ok else 1


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--stage", choices=STAGES, default="all")
    p.add_argument("--scope", choices=("full", "proved"), default="full")
    p.add_argument("--out", type=Path, required=True, help="new directory outside the source")
    p.add_argument("--work-parent", type=Path, help="existing scratch directory outside the source")
    p.add_argument("--packages", type=Path, help="trusted dependency copy, build stage only")
    args = p.parse_args()
    if args.packages and args.stage != "build":
        p.error("--packages is confined to --stage build")
    if args.scope == "proved" and args.stage in ("all", "check", "probe"):
        p.error("Use a full roster for all/check/probe")
    return Run(args).finish()


if __name__ == "__main__":
    raise SystemExit(main())
