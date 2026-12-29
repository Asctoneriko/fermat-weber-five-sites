# Exact arithmetic checks

Both scripts run from the repository root with Python 3.9 or newer. They use only the standard library and take no input files. Leave assertions enabled. Each program stops with an error on a failed check and prints `PASS` on success.

```sh
python3 -B computations/verify_mirror_theorem.py --full
python3 -B computations/independent_mirror_check.py
```

The [first program](verify_mirror_theorem.py) reconstructs the matrix by exact interpolation, computes minors, and checks a determinant expansion. The `--full` option also prints the coefficient lists and lifts common zeros of the primitive minors through powers of two to 128.

The [second program](independent_mirror_check.py) implements sparse polynomial arithmetic, constructs the matrix independently, and tests all residues modulo 32 with at least one odd coordinate. Its finite-field checks use Frobenius powers and greatest common divisors.

## Values to compare

| Manuscript | Expected result |
| --- | --- |
| [§2.3](../paper/median.tex) | Heights 1, 3, 7, 20 give degrees 8, 2, 6, 1 in that order. |
| [§§5.3–6](../paper/products.tex) | The five constraints give the matrix in (24). No primitive representative survives the common-minor test modulo 128. |
| [Lemma 6.1](../paper/determinant.tex) | The determinant in (25) is nonzero modulo 32 on all 61,440 normalized representatives and on all 983,040 vectors with an odd coordinate. |
| [Appendix A.3](../paper/descent.tex) | The two source curves have 8 and 4 points over the field of seven elements, including the point at infinity. The scripts also count points modulo 11. |

For the determinant test, normalize the first odd coordinate to 1 by multiplying by an odd unit modulo 32. There are 16 choices of such a unit in each orbit. The four possible positions of the first odd coordinate give $32^3+16\cdot32^2+16^2\cdot32+16^3=61{,}440$ representatives.

| 2-adic valuation | 0 | 1 | 2 | 3 | 4 |
| --- | ---: | ---: | ---: | ---: | ---: |
| Normalized | 32,768 | 8,192 | 16,384 | 2,048 | 2,048 |
| All vectors with an odd coordinate | 524,288 | 131,072 | 262,144 | 32,768 | 32,768 |

These computations check particular identities and finite cases. The manuscript proves the determinant claim by parity arguments. The [formal proofs](../docs/TheoremMap.md) do not call either Python program.
