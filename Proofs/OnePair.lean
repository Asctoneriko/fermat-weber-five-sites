import Proofs.RealAxis

noncomputable section
namespace FW

open Polynomial Filter
open scoped Topology

private theorem affine_abs_near (x t : ℝ) (h : t ≠ x) :
    ∃ m : ℝ, (m = -1 ∨ m = 1) ∧ ∀ᶠ r in 𝓝 t, |r-x| - |t-x| = m * (r-t) := by
  rcases h.lt_or_gt with h | h
  · refine ⟨-1, Or.inl rfl, ?_⟩
    have hn : ∀ᶠ r in 𝓝 t, r < x := Iio_mem_nhds h
    apply hn.mono
    intro r hr
    rw [abs_of_neg (sub_neg.mpr hr), abs_of_neg (sub_neg.mpr h)]
    ring
  · refine ⟨1, Or.inr rfl, ?_⟩
    have hn : ∀ᶠ r in 𝓝 t, x < r := Ioi_mem_nhds h
    apply hn.mono
    intro r hr
    rw [abs_of_pos (sub_pos.mpr hr), abs_of_pos (sub_pos.mpr h)]
    ring

private theorem signed_slope_vanish (b t m : ℝ) (hb : 0 < b)
    (h : ∀ᶠ r in 𝓝 t, 0 ≤ (2 * (r / Real.sqrt (r^2+b^2)) + m) * (r-t)) :
    2 * t + m * Real.sqrt (t^2+b^2) = 0 := by
  have hc : Continuous (fun r => 2 * (r / Real.sqrt (r^2+b^2)) + m) := by
    refine Continuous.add (Continuous.mul continuous_const (Continuous.div continuous_id ?_ ?_))
      continuous_const
    · exact ((continuous_id.pow 2).add continuous_const).sqrt
    · intro r
      exact ne_of_gt (by positivity)
  have he : 2 * (t / Real.sqrt (t^2+b^2)) + m = 0 := by
    apply le_antisymm
    · refine le_of_tendsto ((hc.tendsto t).mono_left
        (show 𝓝[<] t ≤ 𝓝 t from nhdsWithin_le_nhds)) ?_
      have ht : ∀ᶠ r in 𝓝[<] t, r < t := self_mem_nhdsWithin
      apply (ht.and (h.filter_mono nhdsWithin_le_nhds)).mono
      rintro r ⟨hr, hp⟩
      apply le_of_mul_le_mul_right _ (sub_pos.mpr hr)
      linarith only [hp]
    · refine ge_of_tendsto ((hc.tendsto t).mono_left
        (show 𝓝[>] t ≤ 𝓝 t from nhdsWithin_le_nhds)) ?_
      have ht : ∀ᶠ r in 𝓝[>] t, t < r := self_mem_nhdsWithin
      apply (ht.and (h.filter_mono nhdsWithin_le_nhds)).mono
      rintro r ⟨hr, hp⟩
      exact nonneg_of_mul_nonneg_left hp (sub_pos.mpr hr)
  have hp : 0 < Real.sqrt (t^2+b^2) := by positivity
  field_simp at he
  linarith only [he]

/-- Non-focal stationarity for one mirror pair and three axial sites.
The slope of the three absolute values can only be +1 or -1. -/
theorem one_pair_equation (b x y z : ℝ) (hb : 0 < b) (t : ℝ)
    (hx : t ≠ x) (hy : t ≠ y) (hz : t ≠ z)
    (hm : ∀ r : ℝ, 2 * Real.sqrt (t^2 + b^2) + |t-x| + |t-y| + |t-z| ≤
      2 * Real.sqrt (r^2 + b^2) + |r-x| + |r-y| + |r-z|) :
    3 * t^2 = b^2 := by
  obtain ⟨i, hi, ei⟩ := affine_abs_near x t hx
  obtain ⟨j, hj, ej⟩ := affine_abs_near y t hy
  obtain ⟨k, hk, ek⟩ := affine_abs_near z t hz
  have he : 2 * t + (i+j+k) * Real.sqrt (t^2+b^2) = 0 := by
    apply signed_slope_vanish b t (i+j+k) hb
    apply (ei.and (ej.and ek)).mono
    rintro r ⟨hi', hj', hk'⟩
    linarith only [hi', hj', hk', hm r, rad_support r t b hb]
  have hs : (2*t)^2 = (i+j+k)^2 * (t^2+b^2) := by
    rw [show 2*t = -((i+j+k) * Real.sqrt (t^2+b^2)) by linarith only [he],
      neg_sq, mul_pow, Real.sq_sqrt (by positivity)]
  have hsq : (i+j+k)^2 = 1 ∨ (i+j+k)^2 = 9 := by
    rcases hi with rfl | rfl <;> rcases hj with rfl | rfl <;>
      rcases hk with rfl | rfl <;> norm_num
  rcases hsq with h | h
  · rw [h] at hs
    linarith only [hs]
  · rw [h] at hs
    linarith only [hs, sq_nonneg t, sq_pos_of_pos hb]

private theorem three_nonsquare : ¬ IsSquare (3 : ℚ) := by
  rw [Rat.isSquare_ofNat_iff]
  rintro ⟨m, hm⟩
  by_cases h : m ≤ 1
  · have h' := Nat.mul_le_mul h h
    omega
  · have h' : 2 ≤ m := by omega
    have h'' := Nat.mul_le_mul h' h'
    omega

theorem one_pair (b x y z : ℚ) (hb : 0 < b) (t : ℝ)
    (hx : t ≠ (x : ℝ)) (hy : t ≠ (y : ℝ)) (hz : t ≠ (z : ℝ))
    (hm : ∀ r : ℝ, 2 * Real.sqrt (t^2 + (b:ℝ)^2) + |t-x| + |t-y| + |t-z| ≤
      2 * Real.sqrt (r^2 + (b:ℝ)^2) + |r-x| + |r-y| + |r-z|) :
    IsAlgebraic ℚ t ∧ single t = 2 := by
  have h := one_pair_equation b x y z (by exact_mod_cast hb) t hx hy hz hm
  have he : aeval t (X^2 - C (b^2 / 3)) = 0 := by
    simp [map_ofNat]
    linarith only [h]
  have hp := monic_X_pow_sub_C (b^2 / 3) (show (2 : ℕ) ≠ 0 by decide)
  have hi : IsIntegral ℚ t := ⟨_, hp, he⟩
  refine ⟨hi.isAlgebraic, le_antisymm ?_ ?_⟩
  · exact (natDegree_le_of_dvd (minpoly.dvd ℚ t he) hp.ne_zero).trans_eq
      (natDegree_X_pow_sub_C _)
  · apply (minpoly.two_le_natDegree_iff hi).mpr
    rintro ⟨q, hq⟩
    change (q:ℝ) = t at hq
    rw [← hq] at h
    have hq' : 3 * q^2 = b^2 := by exact_mod_cast h
    apply three_nonsquare
    refine ⟨3*q/b, ?_⟩
    field_simp
    linarith only [hq']

end FW
