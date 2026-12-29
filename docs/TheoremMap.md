# From the manuscript to Lean 4

[Paper](../paper/paper.pdf) · [Definitions](../Definitions.lean) · [Exact statements](Claims.md) · [Lean proof guide](Proof.md) · [Audit record](Results.md)

The links in the tables lead to the proofs. The [frozen challenge](../Challenge.lean) contains the same 17 targets as the [comparator list](../freeze/theorems.txt). Page and equation references use the accompanying 15-page manuscript.

## Theorem 1.1 · Degree of the minimizer

[Statement, p. 1](../paper/introduction.tex) · [Geometric argument and examples, pp. 3–4](../paper/median.tex)

The sites are five distinct rational points, not all on one line, invariant under reflection in some real affine line. Each site has weight one. The minimum is taken over the **whole real plane**. The degree is the dimension of the joint coordinate field over the rationals. Its finiteness is proved separately.

| Paper | Frozen target and proof | Content of the formal statement |
| --- | --- | --- |
| §2.1 | [`FW.unique`](../Proofs/Geometry.lean#L93) | Exactly one global minimizer exists. |
| §2.1 | [`FW.on_axis`](../Proofs/Geometry.lean#L112) | Every reflection axis preserving the sites contains the minimizer. |
| §§2.1–2.2 | [`FW.algebraic`](../Proofs/Upper.lean#L71) | Both coordinates are algebraic and the joint degree is finite. |
| §§2.1–2.2 | [`FW.bound`](../Proofs/Classification.lean#L53) | Every joint degree belongs to the four-element set. |
| §2.1 | [`FW.no_four`](../Proofs/Classification.lean#L57) | Neither separate coordinate has degree four. |
| §2.3 | [`FW.example8`](../Solution.lean#L7) | Height 1, degree 8, with $0<t<1$. |
| §2.3 | [`FW.example2`](../Proofs/Examples.lean#L24) | Height 3, degree 2, with $t=4-\sqrt7$. |
| §2.3 | [`FW.example6`](../Proofs/Examples.lean#L29) | Height 7, degree 6, with $1<t<2$. |
| §2.3 | [`FW.example1`](../Proofs/Examples.lean#L18) | Height 20, degree 1, with $t=-1$. |
| §2.3 | [`FW.lower`](../Proofs/Examples.lean#L46) | Each listed degree occurs at a genuine global minimum. |
| Theorem 1.1 | [`FW.classification`](../Proofs/Classification.lean#L61) | The joint degree spectrum equals $\lbrace 1,2,6,8\rbrace$. |

**Individual coordinates.** The manuscript also says that each irrational coordinate generates the full joint field. This is stronger than `FW.no_four`. In [`FW.parameter_facts`](../Proofs/Upper.lean#L41), both coordinates are rational affine functions of a common parameter that generates the joint field. [`FW.affine_field`](../Proofs/Fields.lean#L33) proves equality of fields for a nonzero slope. [`FW.coordinate_dichotomy`](../Proofs/Upper.lean#L83) states the resulting degree alternative. These are supporting results, separate from the 17 targets.

**The four examples.** `Realizes` includes strict convexity, integrality, validity, and global optimality of $(t,0)$ as well as both exact degrees. The four proofs apply these conditions to the pentagon in (1). The modular certificates are in [Cases](../Proofs/Cases.lean) and the real-root choices are in [Selections](../Proofs/Selections.lean).

## Equation (2) · Selecting the minimizing root

[Section 2.2, p. 3](../paper/median.tex)

| Paper | Frozen target and proof | Content of the formal statement |
| --- | --- | --- |
| §2.2, axial site | [`FW.focal`](../Proofs/RealAxis.lean#L87) | At $z$, optimality is equivalent to $\lvert S(z)\rvert\le 1/2$. |
| (5) | [`FW.nonfocal`](../Proofs/RealAxis.lean#L104) | Away from $z$, optimality is equivalent to the correctly signed equation on the relevant side. |
| (6) | [`FW.eliminate`](../Proofs/RealAxis.lean#L141) | With admissible rational parameters, the nonfocal minimum is a root of $F$. |

The first two tests hold for real parameters with positive heights. The last implication is one-way. A real root of $F$ may fail the sign test.

## Theorem 1.2 · The entire octic

[Statement and equation (3), p. 2](../paper/introduction.tex) · [Conclusion, p. 13](../paper/determinant.tex)

| Paper | Frozen target and proof | Content of the formal statement |
| --- | --- | --- |
| (3) | [`FW.octic`](../Proofs/Split.lean#L10) | Degree 8 and leading coefficient $-15$ for arbitrary rational parameters. |
| Theorem 1.2 | [`FW.factorization`](../Proofs/Classification.lean#L50) | Irreducibility or an exact product of irreducibles of degrees 2 and 6. |
| Theorem 1.2 | [`FW.squarefree`](../Proofs/Separability.lean#L359) | No repeated irreducible factor. |

The last two rows require positive rational $b,c$ and rational $k$, excluding the simultaneous conditions $k=0$ and $b=c$. They concern all roots of the octic.

## Where the arguments diverge

The two proofs share the geometric reduction and the need to rule out **any** rational quartic divisor, including a product of two quadratics or a square. Agreement of the conclusions does not certify each intermediate manuscript lemma.

| Manuscript | Lean route and scope |
| --- | --- |
| [§3](../paper/curve.tex), Lemmas 3.1–3.2 | [`FW.even_factor`](../Proofs/Parity.lean#L207) gives parity. [`FW.quartic_curve`](../Proofs/Curve.lean#L114) starts with a hypothetical quartic divisor and keeps its full quotient algebra, including zero divisors. |
| [§4](../paper/classes.tex), especially Lemma 4.2 | The paper pulls back divisor classes on a genus-one curve. Lean obtains linear dependencies in a four-dimensional algebra. See the [proof guide](Proof.md) for the replacement of the divisor-class argument. |
| [§5](../paper/products.tex) and [Appendix A](../paper/descent.tex) | [`FW.E0_points`](../Proofs/Ezero.lean#L404) restricts the affine abscissas to 0 or 4. [`FW.quartic_E1`](../Proofs/E1.lean#L261) proves the needed quartic implication. [Two integer descents](Descents.md) supply these facts. The full isogeny calculations in the appendix are separate arguments. |
| [§6](../paper/determinant.tex), Lemma 6.1 | [Determinant identity](../Proofs/Matrix.lean#L115), [modulo 32 obstruction](../Proofs/Mod32.lean#L352) and [full column rank](../Proofs/Matrix.lean#L131) give the matrix obstruction. |
| Proposition 3.3 and Theorem 1.2 | [`FW.no_quartic`](../Proofs/Classification.lean#L39) excludes quartic divisors. The [separability proof](../Proofs/Separability.lean) also supplies a direct argument using the derivative. |

The [arithmetic programs](../computations/) test selected identities, residue counts, and examples independently of the Lean build.
