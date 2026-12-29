import Definitions
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.IntervalCases

/-! Elementary arithmetic tools for a two-isogeny descent. -/

noncomputable section
namespace FW
namespace Descent

theorem split_fourth (X Y n β : ℤ) (hn : n ≠ 0)
    (he : X*Y = β*n^4) (hc : IsCoprime (X+Y) n) :
    ∃ r s d e : ℤ, r*s=n ∧ IsCoprime r s ∧ d*e=β ∧ X=d*r^4 ∧ Y=e*s^4 := by
  let r := (n.gcd X : ℤ)
  have hr : r ∣ n := Int.gcd_dvd_left n X
  have hx : r ∣ X := Int.gcd_dvd_right n X
  obtain ⟨s,hs⟩ := hr
  have hr₀ : r ≠ 0 := left_ne_zero_of_mul (hs ▸ hn)
  have hs' : s ∣ n := ⟨r, by rw [mul_comm, ← hs]⟩
  have hxy : n ∣ X*Y := by rw [he]; exact dvd_mul_of_dvd_right (dvd_pow_self _ (by decide)) _
  have hy : s ∣ Y := by
    have h : n ∣ r*Y := by
      rw [show r = _ from Int.gcd_eq_gcd_ab n X, add_mul, mul_assoc, mul_right_comm X]
      exact dvd_add (dvd_mul_right ..) (dvd_mul_of_dvd_left hxy _)
    rw [hs] at h
    exact Int.dvd_of_mul_dvd_mul_left hr₀ h
  have hrc : IsCoprime r Y := by
    have h := hc.symm.of_isCoprime_of_dvd_left (show r ∣ n from ⟨s,hs⟩)
    obtain ⟨a,ha⟩ := hx
    rw [ha, add_comm] at h
    exact h.of_add_mul_left_right
  have hsc : IsCoprime s X := by
    have h := hc.symm.of_isCoprime_of_dvd_left hs'
    obtain ⟨a,ha⟩ := hy
    rw [ha] at h
    exact h.of_add_mul_left_right
  have hpow : n^4 ∣ X*Y := by rw [he]; exact dvd_mul_left ..
  have hrpow : r^4 ∣ X := hrc.pow_left.dvd_of_dvd_mul_right
    ((pow_dvd_pow_of_dvd (show r ∣ n from ⟨s,hs⟩) 4).trans hpow)
  have hspow : s^4 ∣ Y :=
    hsc.pow_left.dvd_of_dvd_mul_left ((pow_dvd_pow_of_dvd hs' 4).trans hpow)
  obtain ⟨d,hd⟩ := hrpow
  obtain ⟨e,he'⟩ := hspow
  refine ⟨r,s,d,e,hs.symm,hrc.of_isCoprime_of_dvd_right hy,?_,hd.trans (mul_comm ..),
    he'.trans (mul_comm ..)⟩
  apply mul_right_cancel₀ (pow_ne_zero 4 hn)
  rw [← he, hd, he', hs]
  ring

theorem roots (T W D : ℤ) (he : W^2 = T^2 - 4*D) :
    ∃ X Y : ℤ, X+Y=T ∧ X-Y=W ∧ X*Y=D := by
  have even (n : ℤ) : n^2%2=n%2 := by
    rw [sq,Int.mul_emod]
    have hn := Int.emod_nonneg n (show (2:ℤ) ≠ 0 by decide)
    have ht := Int.emod_lt_of_pos n (show (0:ℤ) < 2 by decide)
    generalize n%2=r at *
    interval_cases r <;> decide
  have h₁ := even T
  have h₂ := even W
  let X := (T+W)/2
  let Y := (T-W)/2
  have hs : X+Y=T := by unfold X Y; omega
  have hd : X-Y=W := by unfold X Y; omega
  refine ⟨X,Y,hs,hd,?_⟩
  rw [← hs, ← hd] at he
  linarith

theorem rat_root (z : ℚ) (D : ℤ) (he : z^2 = (D:ℚ)) : ∃ W : ℤ, W^2 = D := by
  have h := Rat.isSquare_intCast_iff.mp (show IsSquare (D:ℚ) from he ▸ IsSquare.sq z)
  obtain ⟨a,ha⟩ := (isSquare_iff_exists_sq _).mp h
  exact ⟨a, ha.symm⟩

theorem rat_pair (z : ℚ) (hn : z ≠ 0) :
    ∃ m n : ℤ, m ≠ 0 ∧ n ≠ 0 ∧ IsCoprime m n ∧ (m:ℚ) = z*n := by
  refine ⟨z.num,z.den,?_,by exact_mod_cast z.den_ne_zero,?_,?_⟩
  · simpa using hn
  · rw [Int.isCoprime_iff_gcd_eq_one, Int.gcd_eq_natAbs]
    exact z.reduced
  · push_cast
    exact (div_eq_iff (by exact_mod_cast z.den_ne_zero : (z.den : ℚ) ≠ 0)).mp z.num_div_den

end Descent
end FW
