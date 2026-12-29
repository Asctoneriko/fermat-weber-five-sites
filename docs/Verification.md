# Reproducing the verification

## Choose a check

* For the exact arithmetic in the paper, follow the [Python instructions](../computations/).
* To check the repository files, run `python3 -B scripts/check_repository.py`. This works offline with Python 3.11 or newer and verifies the distribution, the locked inputs, the theorem links and the fixed target list.
* To compile the proofs, run `lake build`. This checks the default solution with the pinned toolchain.
* For a full sandbox run use a fresh checkout without `.lake` and follow the steps below. The [results page](Results.md) records which checks have actually finished.

## Required environment

Use an ordinary, non-root account on x86-64 Linux with working user namespaces, bubblewrap, Git, Python 3.11 or newer and the official Lean 4.37.1 toolchain on the path. Both the compiler and the bundled external checkers are required. Allow space for independent builds of Mathlib from source and multi-gigabyte exports. Prefer native Linux storage. Check the source, verification scripts and toolchain before running them. Treat ordinary builds of new submissions as code execution and use a disposable host. Read-only checkout permissions are sufficient for the scripted full review. The temporary workspace and new report directory must be writable and outside the checkout.

Lean is pinned by [lean-toolchain](../lean-toolchain). The Mathlib commit is pinned by [lakefile.toml](../lakefile.toml). All nine Git revisions, including the transitive dependencies, are in [lake-manifest.json](../lake-manifest.json). The [third-party notice](../THIRD_PARTY.md) describes the small source port used by the finite-field proof producer. The package does not require a private Git repository, a manuscript, a previous project or prebuilt project objects.

## Integrity and scope

Preserve the exact bytes on extraction. Some frozen files have Windows line endings. The Git attributes disable line-ending conversion. From the unmodified project root run

```sh
sha256sum -c SHA256SUMS
tr -d '\r' < freeze/SHA256SUMS | sha256sum -c -
python3 -B scripts/verify_snapshot.py
python3 -B scripts/test_verify.py
```

The first list covers the repository distribution except itself, including the paper and both arithmetic scripts. Run it before rebuilding the paper, since BibTeX may rewrite `paper/main.bbl`.

The second list covers the prepared problem, all project-local imports of the challenge, the full ordered roster, the comparator configuration, toolchain and package locks. Its seven lines have CRLF endings. The pipeline removes carriage returns from the list in memory so that command-line tools read the exact file names. It leaves every file on disk untouched.

The JSON file [submission.json](../freeze/submission.json) records the 48 files in the solution submission, including the seven frozen inputs, all proofs, notices and the verification driver. It omits the later explanatory documents and distribution wrappers. `verify_snapshot.py` checks the JSON digest, the listed files and unrecorded Lean inputs. Keep a separate trusted copy of the hashes. A self-contained hash list alone cannot authenticate authorship.

The challenge imports only `Definitions`. The default target `Solution` imports the entire proof graph and excludes `Challenge`. Compare the standalone [mathematical interpretation](Claims.md) to the definitions before trusting any result. The comparator tests Lean statements and their definitions. It cannot decide whether a formal problem faithfully represents the intended mathematics.

## Full run

Start with no `.lake`. Use a fresh output name and an external temporary directory. Leave the default sandbox and export mechanisms in force. Dependency resolution needs access to the locked Git sources. Builds and checker runs inside the Lake sandbox have no network.

```sh
bash scripts/review.sh ../review-001
```

The local wrapper sets a restrictive file creation mask and requires the full roster. It invokes [verify.py](../scripts/verify.py). The stages are as follows.

1. Verify hashes, dependency revisions, imports, roster, Lean version and the help screens for both Lake commands. Probe both forms of namespace isolation. Run a tiny positive check, a deliberate comparator mismatch and a positive comparator test.
2. Run `lake build` on a new source tree. Check every expected project module in the default closure and exclude the challenge. Execute `#print` and `#print axioms` for all 17 names and the [105 auxiliary declarations](../scripts/helpers.txt). Only `propext`, `Quot.sound` and `Classical.choice` are permitted. Reapply each theorem at the type written in the challenge. This ordinary type probe is supplementary.
3. In another unbuilt tree run `lake check --paranoid --json`. Inspect the build and export stage, the actual axiom check and the six named kernels.
4. In two fresh copies run `lake comparator --paranoid --json` with identical single-target configurations for `FW.example8`. In the first, replace only the final declaration in `Solution.lean` by a proof of `True`. Both modules must build and export successfully. Require exit 1, an explicit statement mismatch naming the target, and the appropriate later checks marked skipped. Any other failure fails the control. The independent unmodified copy must pass.
5. In another fresh copy run `lake comparator --paranoid --json` against the complete ordered list in [comparator.json](../comparator.json). Require both modules to build and export and the statement comparison, axiom check and all six kernels to succeed. The full comparator and default check are distinct judgments.

Every positive judgment needs exit 0, a sandboxed, accepted version 0.1.0 JSON report and success for every required step. The six labels are Lean default, Lean paranoid, lean4lean, nanoda, con-leche and con-ron. The full wrapper exits unsuccessfully for missing evidence, a partial roster, a failed stage or inconsistent control configurations.

The optional [workflow](../.github/workflows/review.yml) runs only on manual dispatch, has read-only repository permission and retains no checkout token. Its final job requires all four Lean jobs and the separate paper links and arithmetic job to succeed. A hosted run is optional. The local instructions above work independently of GitHub.

## Diagnostics and reports

Retain `run.json`, `snapshot.json`, the command outputs, standard errors, raw Lake JSON, control configurations, print and type transcripts and `axioms.json`. Raw reports may contain local identifiers. Review them before sharing. The final distribution does not include such reports.

```sh
python3 -B scripts/verify.py --stage static --out ../static-001
python3 -B scripts/verify.py --stage build --out ../build-001
python3 -B scripts/verify.py --stage check --out ../check-001
python3 -B scripts/verify.py --stage negative --out ../control-001
python3 -B scripts/verify.py --stage comparator --out ../comparison-001
```

Each command reports just that stage. For ordinary builds only, `--packages` can supply a trusted `.lake/packages` directory. The driver checks each repository's HEAD and worktree, then copies the dependencies and their artifacts. This is not used for Lake's sandboxed judgments. For an offline source mirror, verify the Git objects, commit IDs, trees and tracked status. Map the pinned URLs to local bare repositories during fetch only, without changing global Git settings. Do not supply compiled dependencies to the sandbox. A source-only mirror is an alternative transport for the same Git trees.

The previous local audit shared a separately recorded set of passing small probes and used the same driver functions for each fresh judgment. This permits independent scheduling. The public script repeats the probes as needed. The optional `proved` scope inherited by the driver has no subset file in this package. No subset is required or used.
