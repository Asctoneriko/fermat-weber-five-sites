# Attribution and licensing

## Reused Lean code

The stable dependency is [Mathlib v4.37.1](https://github.com/leanprover-community/mathlib4/tree/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf). It lacks the later Rabin certificate producer used here. Files in [Proofs/Port](Proofs/Port/) adapt selected sources from [Mathlib v4.38.0-rc1](https://github.com/leanprover-community/mathlib4/tree/59eeb892afd065d2c2235b764388c2ea2f47e00b), commit `59eeb892afd065d2c2235b764388c2ea2f47e00b`. Their copyright and author notices remain with the files. The [Apache License 2.0](Proofs/Port/LICENSE) there covers the reused material.

| Local file | Upstream file under Mathlib | Changes for 4.37.1 |
|---|---|---|
| CoeffList.lean | Tactic/Polynomial/CoeffList.lean | Retained coefficient arithmetic. Added a port notice. |
| PolyMod.lean | Tactic/PolynomialIrred/PolyMod.lean | Redirected dependencies to local modules. |
| Rabin.lean | Tactic/PolynomialIrred/Rabin.lean | Redirected imports. Used divisibility in a quotient to construct a Bézout identity. Added the modular cast calculation locally using the identity in Data/ZMod/Basic.lean (Chris Hughes and contributors). |
| Supplement.lean | Algebra/Polynomial/CoeffList.lean and RingTheory/Polynomial/Content.lean | Selected later lemmas only, including the degree-preserving reduction criterion. Imported the coefficient-list body explicitly. |

[Cert.lean](Proofs/Cert.lean) adapts the proof-term construction pattern from [Tactic/PolynomialIrred.lean](https://github.com/leanprover-community/mathlib4/blob/59eeb892afd065d2c2235b764388c2ea2f47e00b/Mathlib/Tactic/PolynomialIrred.lean), copyright 2026 Rao Xiaojia, under the same Apache terms. It uses a fixed prime and a decimal coefficient string. There is no automated prime search. The local adaptation retains only the term generator. See [Cases.lean](Proofs/Cases.lean) for three fresh certificates and the exact integer polynomials, their factorization identities and the independent passage to minimal polynomial degrees. The port and generator have been checked in the present project. No other project is a build dependency.

## Research and release decisions

The project owner supplied the research questions, proposed mathematical arguments and the four examples. AI assistants wrote and checked the new Lean proofs. The original material has no public license here. Human approval, final authorship and independent external review are pending. The Apache license for the reused material remains in force.
