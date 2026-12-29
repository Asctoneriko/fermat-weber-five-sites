# Local review record

**29 December 2026 · Interim report on the frozen Lean submission**

| Check | Outcome |
| --- | --- |
| Ordinary build and type checks on Windows and Linux | Passed for all 17 targets |
| Axiom inspection | Matching reports for 17 targets and 105 supporting declarations |
| Sandbox probes with small test inputs | Expected acceptance and rejection observed |
| Full `lake check --paranoid` | Awaiting verdict |
| Full `lake comparator --paranoid` | Accepted for all 17 statements by all six kernels |
| Deliberate mismatch for `FW.example8` and restoration of the original | Awaiting both formal judgments |

The build and axiom reports refer to the proof sources retained in this repository. The [48-file index](../freeze/submission.json) excludes the paper, arithmetic scripts and editorial additions. The [distribution checksums](../SHA256SUMS) cover those files as well. A hosted GitHub Actions run is outside this local record.


Submission SHA-256 (digest of [the indexed snapshot](../freeze/submission.json))

`36398c8404b6d963f7e95925b1910e7f3d956331a237c5855c08c893dbdead1f`

All 17 frozen targets have proofs without additional mathematical assumptions, including the spectrum equality, both individual-coordinate exclusions, all four global examples and the complete squarefree octic factorization. The proof replaces parts of the original mathematical route with explicit descents and linear algebra in a quotient ring. This record describes the tested package and makes no claim about publication or a human referee's approval.

## Source and ordinary checks

* Lean 4.37.1, compiler commit `6be762c4573d467cf3159beda61a8e74cc269a36`. The project uses Mathlib at `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf` with eight other pinned packages.
* The statement file, shared definitions, toolchain, package configuration and manifest, target list and comparator configuration were frozen before writing solutions. The full roster is unchanged. Review of the mathematical correspondence was internal to the AI-assisted formalization.
* Ordinary Windows and Linux builds passed. Linux used an independent source tree with verified dependency repositories and reusable dependency artifacts. The default target reached 36 local modules and excluded the challenge.
* Each platform printed all 17 targets and 105 supporting theorems and tested the 17 challenge types. The two 122-entry axiom reports were byte-identical. All 17 targets and 103 supporting theorems use only the three permitted axioms. `FW.Mirror.H_scale` and `FW.Mirror.section_product` use just `propext` and `Quot.sound`. The raw axiom report has SHA-256 `4e4a251b4826d6a5a1b8fc3f31a0d9c31ef1732283a8151bd368738c6fe8d073`.
* Build diagnostics include module-system recommendations and style suggestions from Lean. These do not replace any proof obligation. The challenge alone uses placeholders.

## Linux sandbox

The [machine-readable summary](Audit.json) identifies the 17 declarations, the SHA-256 digests of the source manifest and recorded reports, and the judgments received so far. It excludes private paths and logs. Times are in UTC.

The comparator finished on 29 December 2026 at 09:15 UTC with exit code 0. Its configuration matched the fixed theorem list and permitted axioms. The report records successful builds and exports for both modules, statement comparison, axiom checking and acceptance by Lean default, Lean paranoid, lean4lean, nanoda, con-leche and con-ron.

The separate default-solution check is still pending in this snapshot. The formal negative control requires rejection of the deliberately changed `FW.example8` for the expected reason and acceptance of the restored version. The small sandbox probes use different inputs. See the [acceptance criteria](Verification.md).

The local runs used an ordinary Linux account on x86-64, bubblewrap 0.9.0 and the bundled checkers. Each formal judgment began in a separate tree without `.lake`. Verified Git mirrors supplied the nine pinned dependency trees. Project builds, dependency builds and exports were generated afresh for each formal judgment.

## Companion materials

The [two Python checks](../computations/) completed successfully on Python 3.12. Both recovered the same normalized determinant counts. The [paper](../paper/paper.pdf) was built with Tectonic 0.17.0. Neither check changes the formal review status.
