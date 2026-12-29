/-
Copyright (c) 2023 Alex Meiburg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Meiburg
-/
/-
Copyright (c) 2020 Aaron Anderson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aaron Anderson
-/
-- Adapted excerpts for Lean 4.37.1. See THIRD_PARTY.md.
module
public import Mathlib.Algebra.Polynomial.CoeffList
import all Mathlib.Algebra.Polynomial.CoeffList
public import Mathlib.Data.Nat.Digits.Defs
public import Mathlib.RingTheory.Polynomial.Content

public section
namespace Polynomial
section
variable {R : Type*} [Semiring R]
theorem natDegree_ofCoeffList_le (l : List R) : (ofCoeffList l).natDegree ≤ l.length - 1 := by
  rw [natDegree_le_iff_coeff_eq_zero]
  intro i hi
  rw [coeff_ofCoeffList, List.getD_eq_getElem?_getD, List.getElem?_eq_none (by lia),
    Option.getD_none]

theorem coeff_ofCoeffList_length_sub_one (l : List R) :
    (ofCoeffList l).coeff (l.length - 1) = l.getLastD 0 := by
  cases l using List.reverseRecOn <;> simp

theorem natDegree_ofCoeffList {l : List R} (h : l.getLastD 0 ≠ 0) :
    (ofCoeffList l).natDegree = l.length - 1 :=
  natDegree_eq_of_le_of_coeff_ne_zero (natDegree_ofCoeffList_le l)
    (by rwa [coeff_ofCoeffList_length_sub_one])

theorem leadingCoeff_ofCoeffList {l : List R} (h : l.getLastD 0 ≠ 0) :
    (ofCoeffList l).leadingCoeff = l.getLastD 0 := by
  rw [leadingCoeff, natDegree_ofCoeffList h, coeff_ofCoeffList_length_sub_one]

end
section
variable {R : Type*} [CommSemiring R]
/-- A primitive polynomial is irreducible if it is irreducible after mapping by a ring
homomorphism that preserves its degree. This generalizes `Monic.irreducible_of_irreducible_map`. -/
theorem IsPrimitive.irreducible_of_irreducible_map_of_leadingCoeff_ne_zero [NoZeroDivisors R]
    {S : Type*} [Semiring S] [NoZeroDivisors S] {φ : R →+* S} {p : R[X]} (hp : p.IsPrimitive)
    (hφ : φ p.leadingCoeff ≠ 0) (h_irr : Irreducible (p.map φ)) : Irreducible p := by
  have key (a b : R[X]) (h : p = a * b) (hu : IsUnit (a.map φ)) : IsUnit a := by
    have hdeg : a.natDegree = 0 := by
      have ha : φ a.leadingCoeff ≠ 0 := fun h0 ↦
        hφ (by rw [h, leadingCoeff_mul, map_mul, h0, zero_mul])
      rw [← natDegree_map_of_leadingCoeff_ne_zero φ ha, natDegree_eq_zero_of_isUnit hu]
    rw [eq_C_of_natDegree_eq_zero hdeg] at h ⊢
    exact isUnit_C.mpr (hp _ (Dvd.intro _ h.symm))
  refine ⟨fun h ↦ h_irr.not_isUnit (h.map (mapRingHom φ)), fun a b h ↦ ?_⟩
  refine (h_irr.isUnit_or_isUnit (by rw [h, Polynomial.map_mul])).imp (key a b h) (key b a ?_)
  rw [h, mul_comm]

end
/-! ### Polynomials over `ℕ` from their values

The coefficients of a polynomial over `ℕ` are the digits in base `b` of its value at `b` when they
are below `b`, which holds when its value at `1` is below `b`. -/

theorem eval_ofCoeffList_eq_ofDigits (l : List ℕ) (b : ℕ) :
    (ofCoeffList l).eval b = Nat.ofDigits b l := by
  induction l <;> simp_all [ofCoeffList_cons, Nat.ofDigits_cons]

theorem digits_eval {b : ℕ} {P : ℕ[X]} (hP : ∀ i, P.coeff i < b) :
    Nat.digits b (P.eval b) = P.coeffList.reverse := by
  rcases eq_or_ne P 0 with rfl | h0; · simp
  have hb : 1 < b := (Nat.one_le_iff_ne_zero.mpr (leadingCoeff_ne_zero.mpr h0)).trans_lt (hP _)
  conv_lhs => rw [← ofCoeffList_reverse_coeffList P, eval_ofCoeffList_eq_ofDigits]
  exact Nat.digits_ofDigits b hb _ (by simp [coeffList, hP]) (by simp)

theorem coeff_le_eval_one [Semiring R] [Preorder R] [CanonicallyOrderedAdd R] (P : R[X]) (i : ℕ) :
    P.coeff i ≤ P.eval 1 := by
  by_cases hi : i ∈ P.support
  · simpa [eval_eq_sum, Polynomial.sum] using Finset.single_le_sum_of_canonicallyOrdered hi
  · simp [notMem_support_iff.mp hi]

theorem eq_of_eval_eq_of_eval_one_lt {b : ℕ} {P Q : ℕ[X]} (h : P.eval b = Q.eval b)
    (hP : P.eval 1 < b) (hQ : Q.eval 1 < b) : P = Q := by
  rw [← ofCoeffList_reverse_coeffList P, ← ofCoeffList_reverse_coeffList Q,
    ← digits_eval fun i ↦ (coeff_le_eval_one P i).trans_lt hP,
    ← digits_eval fun i ↦ (coeff_le_eval_one Q i).trans_lt hQ, h]

end Polynomial
