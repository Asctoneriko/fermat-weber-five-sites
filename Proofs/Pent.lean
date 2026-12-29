import Proofs.Geometry
import Mathlib.Tactic.FinCases

/-! One convex polygon family. Reduction to the axis uses global existence
and uniqueness, including in the nonsmooth case. -/

noncomputable section
namespace FW

private def reversePent : Equiv.Perm (Fin 5) where
  toFun i := -i
  invFun i := -i
  left_inv i := neg_neg i
  right_inv i := neg_neg i

theorem pent_symm (b : ℚ) (i : Fin 5) :
    Mirrors 0 1 0 (pt (pent b) i) (pt (pent b) (reversePent i)) := by
  fin_cases i <;> norm_num [Mirrors, pt, pent, reversePent, Fin.neg_def]

theorem pent_valid (b : ℚ) (hb : 0 < b) : Valid (pent b) := by
  refine ⟨?_, ?_, 0, 1, 0, by norm_num, reversePent, pent_symm b⟩
  · intro i j
    fin_cases i <;> fin_cases j <;> norm_num [pent] <;> intro he <;> linarith
  · intro A B hab
    by_contra hc
    have hz (i : Fin 5) : cross A B (pt (pent b) i) = 0 :=
      by_contra fun h => hc ⟨i,h⟩
    have h₁ := hz 1
    have h₂ := hz 2
    have h₃ := hz 3
    norm_num [cross, pt, pent] at h₁ h₂ h₃
    have hr : (0 : ℝ) < b := by exact_mod_cast hb
    apply hab
    apply Prod.ext
    · apply mul_right_cancel₀ hr.ne'
      linarith only [h₂, h₃]
    · linarith only [h₁, h₂]

theorem pent_ccw (b : ℚ) (hb : 0 < b) : StrictCCW (pent b) := by
  have hr : (0 : ℝ) < b := by exact_mod_cast hb
  intro i j
  fin_cases i <;> fin_cases j <;>
    norm_num [cross, pt, pent, Fin.add_def] <;> linarith only [hr, hb]

theorem pent_integer (b : ℤ) : IntegralSites (pent (b : ℚ)) := by
  intro i
  fin_cases i
  · exact ⟨-1,0, by norm_num [pent]⟩
  · exact ⟨0,-b, by norm_num [pent]⟩
  · exact ⟨8,-b, by norm_num [pent]⟩
  · exact ⟨8,b, by norm_num [pent]⟩
  · exact ⟨0,b, by norm_num [pent]⟩

theorem pent_loss (b : ℚ) (t : ℝ) : loss (pent b) (t,0) = axisLoss 8 b b (-1) t := by
  norm_num [loss, ed, pt, pent, axisLoss, Fin.sum_univ_succ, Real.sqrt_sq_eq_abs]
  ring

theorem pent_best (b : ℚ) (hb : 0 < b) (t : ℝ)
    (hm : ∀ x, axisLoss 8 b b (-1) t ≤ axisLoss 8 b b (-1) x) :
    Best (pent b) (t,0) := by
  obtain ⟨⟨x, y⟩, hxy⟩ := best_exists (pent b)
  have hy := on_axis _ (pent_valid b hb) _ hxy 0 1 0 (by norm_num)
    reversePent (pent_symm b)
  simp only [zero_mul, one_mul, zero_add] at hy
  subst y
  intro B
  apply le_trans _ (hxy B)
  rw [pent_loss, pent_loss]
  exact hm x

end FW

