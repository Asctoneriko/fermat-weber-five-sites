import Definitions

noncomputable section
namespace FW

open Polynomial Filter Set
open scoped Topology

/-- A supporting line for the distance to an off-axis point. -/
theorem rad_support (t x b : ℝ) (hb : 0 < b) :
    Real.sqrt (t^2+b^2) + t / Real.sqrt (t^2+b^2) * (x-t) ≤ Real.sqrt (x^2+b^2) := by
  have hp : 0 < Real.sqrt (t^2+b^2) := by positivity
  have hs : t * x + b^2 ≤ Real.sqrt (x^2+b^2) * Real.sqrt (t^2+b^2) := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
    nlinarith only [sq_nonneg (b * (x-t))]
  rw [div_mul_eq_mul_div, add_div' _ _ _ hp.ne', div_le_iff₀ hp]
  nlinarith only [hs, Real.sq_sqrt (show 0 ≤ t^2+b^2 by positivity)]

theorem continuous_S (k b c : ℝ) (hb : 0 < b) (hc : 0 < c) : Continuous (S k b c) := by
  unfold S
  refine Continuous.add (Continuous.div continuous_id ?_ ?_) (Continuous.div ?_ ?_ ?_)
  · exact ((continuous_id.pow 2).add continuous_const).sqrt
  · intro t
    exact ne_of_gt (by positivity)
  · exact continuous_id.sub continuous_const
  · exact (((continuous_id.sub continuous_const).pow 2).add continuous_const).sqrt
  · intro t
    exact ne_of_gt (by positivity)

/-- The variable coefficient is evaluated at the supporting point, keeping
the absolute value exact, even at its corner. -/
theorem axis_support (k b c z t x : ℝ) (hb : 0 < b) (hc : 0 < c) :
    axisLoss k b c z t + (|x-z| - |t-z|) + 2 * S k b c t * (x-t) ≤ axisLoss k b c z x := by
  unfold S axisLoss
  linarith only [rad_support t x b hb, rad_support (t-k) (x-k) c hc]

private theorem reversed_support (k b c z t : ℝ) (hb : 0 < b) (hc : 0 < c)
    (hm : ∀ x, axisLoss k b c z t ≤ axisLoss k b c z x) (x : ℝ) :
    0 ≤ (|x-z| - |t-z|) + 2 * S k b c x * (x-t) := by
  linarith only [hm x, axis_support k b c z x t hb hc]

private theorem right_slope (k b c z t : ℝ) (hb : 0 < b) (hc : 0 < c)
    (hm : ∀ x, axisLoss k b c z t ≤ axisLoss k b c z x) :
    (if z ≤ t then -1/2 else 1/2) ≤ S k b c t := by
  refine ge_of_tendsto (((continuous_S k b c hb hc).tendsto t).mono_left
    (show 𝓝[>] t ≤ 𝓝 t from nhdsWithin_le_nhds)) ?_
  have hgt : ∀ᶠ x in 𝓝[>] t, t < x := self_mem_nhdsWithin
  split_ifs with h
  · apply hgt.mono
    intro x hx
    have h0 := reversed_support k b c z t hb hc hm x
    rw [abs_of_nonneg (sub_nonneg.mpr (le_trans h hx.le)),
      abs_of_nonneg (sub_nonneg.mpr h)] at h0
    apply le_of_mul_le_mul_right _ (sub_pos.mpr hx)
    linarith only [h0]
  · have hlt : ∀ᶠ x in 𝓝[>] t, x < z := mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (not_le.mp h))
    apply (hgt.and hlt).mono
    rintro x ⟨hx, hz⟩
    have h0 := reversed_support k b c z t hb hc hm x
    rw [abs_of_neg (sub_neg.mpr hz), abs_of_neg (sub_neg.mpr (not_le.mp h))] at h0
    apply le_of_mul_le_mul_right _ (sub_pos.mpr hx)
    linarith only [h0]

private theorem left_slope (k b c z t : ℝ) (hb : 0 < b) (hc : 0 < c)
    (hm : ∀ x, axisLoss k b c z t ≤ axisLoss k b c z x) :
    S k b c t ≤ (if t ≤ z then 1/2 else -1/2) := by
  refine le_of_tendsto (((continuous_S k b c hb hc).tendsto t).mono_left
    (show 𝓝[<] t ≤ 𝓝 t from nhdsWithin_le_nhds)) ?_
  have hlt : ∀ᶠ x in 𝓝[<] t, x < t := self_mem_nhdsWithin
  split_ifs with h
  · apply hlt.mono
    intro x hx
    have h0 := reversed_support k b c z t hb hc hm x
    rw [abs_of_nonpos (sub_nonpos.mpr (le_trans hx.le h)),
      abs_of_nonpos (sub_nonpos.mpr h)] at h0
    apply le_of_mul_le_mul_right _ (sub_pos.mpr hx)
    linarith only [h0]
  · have hgt : ∀ᶠ x in 𝓝[<] t, z < x := mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds (not_le.mp h))
    apply (hlt.and hgt).mono
    rintro x ⟨hx, hz⟩
    have h0 := reversed_support k b c z t hb hc hm x
    rw [abs_of_pos (sub_pos.mpr hz), abs_of_pos (sub_pos.mpr (not_le.mp h))] at h0
    apply le_of_mul_le_mul_right _ (sub_pos.mpr hx)
    linarith only [h0]

theorem focal (k b c z : ℝ) (hb : 0 < b) (hc : 0 < c) :
    (∀ x, axisLoss k b c z z ≤ axisLoss k b c z x) ↔ |S k b c z| ≤ 1/2 := by
  rw [abs_le]
  constructor
  · intro hm
    constructor
    · simpa only [ite_eq_left (le_refl z), neg_div] using right_slope k b c z z hb hc hm
    · simpa only [ite_eq_left (le_refl z)] using left_slope k b c z z hb hc hm
  · rintro ⟨hl, hr⟩ x
    have hs := axis_support k b c z z x hb hc
    rw [sub_self z, abs_zero, sub_zero] at hs
    rcases le_total z x with h | h
    · rw [abs_of_nonneg (sub_nonneg.mpr h)] at hs
      linarith only [hs, mul_le_mul_of_nonneg_right hl (sub_nonneg.mpr h)]
    · rw [abs_of_nonpos (sub_nonpos.mpr h)] at hs
      linarith only [hs, mul_le_mul_of_nonneg_right hr (sub_nonneg.mpr h)]

theorem nonfocal (k b c z t : ℝ) (hb : 0 < b) (hc : 0 < c) (ht : t ≠ z) :
    (∀ x, axisLoss k b c z t ≤ axisLoss k b c z x) ↔
    ((z < t ∧ S k b c t = -1/2) ∨ (t < z ∧ S k b c t = 1/2)) := by
  constructor
  · intro hm
    have hl := left_slope k b c z t hb hc hm
    have hr := right_slope k b c z t hb hc hm
    rcases ht.lt_or_gt with h | h
    · rw [ite_eq_left h.le] at hl
      rw [ite_eq_right h.not_ge] at hr
      exact Or.inr ⟨h, le_antisymm hl hr⟩
    · rw [ite_eq_right h.not_ge] at hl
      rw [ite_eq_left h.le] at hr
      exact Or.inl ⟨h, le_antisymm hl hr⟩
  · intro h x
    have hs := axis_support k b c z t x hb hc
    rcases h with ⟨h, he⟩ | ⟨h, he⟩
    · rw [he, abs_of_pos (sub_pos.mpr h)] at hs
      linarith only [hs, le_abs_self (x-z)]
    · rw [he, abs_of_neg (sub_neg.mpr h)] at hs
      linarith only [hs, neg_le_abs (x-z)]

private theorem clear_radicals (x y a b : ℝ) (ha : 0 < a) (hb : 0 < b)
    (hs : x/a + y/b = -1/2 ∨ x/a + y/b = 1/2) :
    (4 * x^2 * b^2 + 4 * y^2 * a^2 - a^2 * b^2)^2 -
      4 * (4 * x^2 * b^2) * (4 * y^2 * a^2) = 0 := by
  have hw : a^2 * b^2 = (2*x*b + 2*y*a)^2 := by
    rcases hs with h | h
    · field_simp at h
      have he : 2*x*b + 2*y*a = -(a*b) := by linarith
      rw [he, neg_sq, mul_pow]
    · field_simp at h
      have he : 2*x*b + 2*y*a = a*b := by linarith
      rw [he, mul_pow]
  rw [hw]
  ring

theorem eliminate (k b c : ℚ) (h : Params k b c) (z t : ℝ) (ht : t ≠ z)
    (hm : ∀ x, axisLoss k b c z t ≤ axisLoss k b c z x) :
    aeval t (F k b c) = 0 := by
  have hb : 0 < (b : ℝ) := by exact_mod_cast h.1
  have hc : 0 < (c : ℝ) := by exact_mod_cast h.2.1
  have hs := (nonfocal k b c z t hb hc ht).mp hm
  have hs' : S k b c t = -1/2 ∨ S k b c t = 1/2 :=
    hs.imp And.right And.right
  have he := clear_radicals t (t-k) (Real.sqrt (t^2+(b : ℝ)^2))
    (Real.sqrt ((t-k)^2+(c : ℝ)^2)) (by positivity) (by positivity) hs'
  rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)] at he
  simpa [F, map_ofNat] using he

end FW
