import Definitions
import Proofs.Cert
import Mathlib.RingTheory.Polynomial.GaussLemma

/-!
# Direct irreducibility certificates for the examples
All lists are in order of increasing degree. In particular, the test at 7
is applied to the whole degree-eight polynomial, with all proper divisors
of 8 checked. The test does not merely exclude roots in the prime field.
-/
noncomputable section
namespace FW
open Polynomial

set_option maxHeartbeats 1500000
set_option maxRecDepth 4096

def quadZ : ℤ[X] := ofCoeffList [9, -8, 1]
def sextZ : ℤ[X] := ofCoeffList [-637637, 626808, -132559, 16112, -1807, 120, -5]
def octZ : ℤ[X] := ofCoeffList [36481, -18336, -90508, 45728, -71338, 31776, -5804, 480, -15]

theorem irred2 : Irreducible quadZ := rabin_proof 5 "9 -8 1"
theorem irred6 : Irreducible sextZ := rabin_proof 17 "-637637 626808 -132559 16112 -1807 120 -5"
theorem irred8 : Irreducible octZ := rabin_proof 7 "36481 -18336 -90508 45728 -71338 31776 -5804 480 -15"

theorem roots_degree {p : ℤ[X]} {n : ℕ} {t : ℝ}
    (hirr : Irreducible p) (hd : p.natDegree = n) (hn : n ≠ 0)
    (hroot : aeval t (p.map (Int.castRingHom ℚ)) = 0) :
    IsAlgebraic ℚ t ∧ single t = n := by
  have hprim := hirr.isPrimitive (hd ▸ hn)
  have hi := (Polynomial.IsPrimitive.Int.irreducible_iff_irreducible_map_cast hprim).mp hirr
  refine ⟨⟨_, hi.ne_zero, hroot⟩, ?_⟩
  rw [single, ← minpoly.eq_of_irreducible hi hroot,
    natDegree_mul_C_of_isUnit (isUnit_iff_ne_zero.mpr
      (inv_ne_zero (leadingCoeff_ne_zero.mpr hi.ne_zero))),
    natDegree_map_eq_of_injective (Int.cast_injective (α := ℚ)), hd]

theorem expand6 :
    F 8 7 7 = (3 * (X - 4)^2 - 125) * sextZ.map (Int.castRingHom ℚ) := by
  apply Polynomial.funext
  intro x
  simp only [F, sextZ, ofCoeffList_cons, ofCoeffList_nil, Polynomial.map_add,
    Polynomial.map_mul, Polynomial.map_C, Polynomial.map_X, Polynomial.map_zero,
    eval_add, eval_mul, eval_sub, eval_pow, eval_C, eval_X, eval_zero,
    eval_ofNat, Int.coe_castRingHom]
  norm_num
  ring

theorem expand8 : F 8 1 1 = octZ.map (Int.castRingHom ℚ) := by
  apply Polynomial.funext
  intro x
  simp only [F, octZ, ofCoeffList_cons, ofCoeffList_nil, Polynomial.map_add,
    Polynomial.map_mul, Polynomial.map_C, Polynomial.map_X, Polynomial.map_zero,
    eval_add, eval_mul, eval_sub, eval_pow, eval_C, eval_X, eval_zero,
    eval_ofNat, Int.coe_castRingHom]
  norm_num
  ring

theorem case2 (t : ℝ) (ht : t = 4 - Real.sqrt 7) : IsAlgebraic ℚ t ∧ single t = 2 := by
  apply roots_degree irred2 (by unfold quadZ; rw [natDegree_ofCoeffList (by decide)]; rfl)
    (by decide)
  simp only [quadZ, ofCoeffList_cons, ofCoeffList_nil, Polynomial.map_add,
    Polynomial.map_mul, Polynomial.map_C, Polynomial.map_X, Polynomial.map_zero,
    aeval_add, aeval_mul, aeval_C, aeval_X, map_zero, Int.coe_castRingHom]
  norm_num
  rw [ht]
  nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 7)]

theorem case6 (t : ℝ) (hl : 1 < t) (hu : t < 2) (hf : aeval t (F 8 7 7) = 0) :
    IsAlgebraic ℚ t ∧ single t = 6 := by
  apply roots_degree irred6 (by unfold sextZ; rw [natDegree_ofCoeffList (by decide)]; rfl)
    (by decide)
  rw [expand6, aeval_mul] at hf
  refine (mul_eq_zero.mp hf).resolve_left ?_
  simp only [aeval_sub, aeval_mul, aeval_X, map_pow, map_ofNat]
  nlinarith [mul_pos (sub_pos.mpr hl) (sub_pos.mpr hu)]

theorem case8 (t : ℝ) (hf : aeval t (F 8 1 1) = 0) :
    IsAlgebraic ℚ t ∧ single t = 8 := by
  apply roots_degree irred8 (by unfold octZ; rw [natDegree_ofCoeffList (by decide)]; rfl)
    (by decide)
  rwa [← expand8]

end FW
