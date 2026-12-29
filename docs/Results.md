# Local review record

**29 December 2026 · All required local checks passed**

All six kernels accepted the default solution and the full comparison against the 17 frozen statements. The comparator correctly rejected a deliberately altered statement. Under the same configuration, all six kernels then accepted the original.

[Machine-readable summary](Audit.json) · [Reproduction instructions](Verification.md) · [Correspondence with the manuscript](TheoremMap.md)

## Scope

The checks cover the [48 submitted files](../freeze/submission.json). That index excludes the manuscript, arithmetic scripts and editorial additions. The [repository checksums](../SHA256SUMS) cover those materials as well. The manual GitHub Actions workflow has not been run.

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

Local runs used an ordinary x86-64 Linux account, bubblewrap 0.9.0 and the official toolchain checkers. Both namespace probes and the small positive and deliberately wrong examples passed their expected tests. Each formal Lake invocation started without a .lake directory in a separate Linux copy. Verified local bare Git mirrors supplied the nine locked source trees during dependency resolution. No prior project objects, dependency builds or exports were supplied to these judgments.

| Judgment | Exit | Sandbox | Result |
|---|---:|---|---|
| Default solution, all imported modules | 0 | On | Accepted, six kernels successful |
| Complete 17-name challenge | 0 | On | Accepted, six kernels successful |
| Deliberately wrong `FW.example8` | 1 | On | Expected statement mismatch after both builds and exports |
| Restored `FW.example8`, identical single-target configuration | 0 | On | Accepted, six kernels successful |

The full comparator matched the ordered roster exactly. No subset was used. Every required positive step succeeded, including the statement and definition comparison where applicable. The three positive judgments each recorded success for Lean default, Lean paranoid, lean4lean, nanoda, con-leche and con-ron. In the negative test, the only changed source was `Solution.lean`, with its final target replaced by a proof of `True`. The rejection named `FW.example8`. The subsequent axiom and kernel steps in that negative run were skipped as expected.

For the default check, nanoda reported that it skipped the exported but unpermitted `sorryAx` declaration. The same line appeared in a default check of a tiny reflexivity proof. Lean 4.37.1 declares that constant in `Init/Prelude.lean`. The axiom scan in `Lake/Check/Axioms.lean` checks dependencies. The default use list was exactly `propext, Classical.choice, Quot.sound`. No solution proof depends on `sorryAx`. It was never permitted. The full comparator accepted all 17 declarations.

## Raw report fingerprints

| Report | SHA-256 |
|---|---|
| check | `56b7571514424ff46312e99620edd362589c4ee2543f417728063cbe74ce75a7` |
| comparator | `ab3ac737c12732053daaf886db3cea370902eaf523934155e6e8771eaa9e8b5c` |
| negative | `13ae6c22dfb95d474bcd3937c614fc85f9704ae970b26219b9057dcf3f9e5e7a` |
| baseline | `839dd25f7d82f9afccbf8950b6d95f85fa9b5913b59cdcb8ab6cb8f83de5cb18` |

The [summary](Audit.json) records the outcome of each run, including the expected failure for the altered statement. The two single-target configurations were byte-identical. Raw logs and machine-specific paths are excluded from this repository.

## Rebuild and companion materials

The extracted Lean source archive was rebuilt independently. Its 17 type checks passed and its 122-declaration axiom report matched the Windows and Linux reports byte for byte. The repository retains every file in the 48-file index without modification.

The [two Python programs](../computations/) agreed on the normalized determinant counts. Recompiling the [manuscript](../paper/paper.pdf) using the same fonts, fixed build time and Tectonic 0.17.0 reproduced the PDF and bibliography byte for byte. See the [paper instructions](../paper/README.md).
