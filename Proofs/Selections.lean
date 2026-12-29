import Proofs.RealAxis

noncomputable section
namespace FW

/-- An open bracket for a root of the signed equation, entirely to
the right of the focus. -/
theorem bracket (b l r : ℝ) (hb : 0 < b) (hlr : l ≤ r) (hl : -1 ≤ l)
    (h₁ : S 8 b b l < -1/2) (h₂ : -1/2 < S 8 b b r) :
    ∃ t : ℝ, (l < t ∧ t < r) ∧ ∀ x, axisLoss 8 b b (-1) t ≤ axisLoss 8 b b (-1) x := by
  obtain ⟨t, ht, he⟩ := intermediate_value_Ioo hlr (continuous_S 8 b b hb hb).continuousOn
    (show (-1/2 : ℝ) ∈ Set.Ioo (S 8 b b l) (S 8 b b r) from ⟨h₁, h₂⟩)
  have hlt := lt_of_le_of_lt hl ht.1
  exact ⟨t, ht, (nonfocal 8 b b (-1) t hb hb hlt.ne').mpr (.inl ⟨hlt,he⟩)⟩

theorem select1 :
    ∃ t : ℝ, t = -1 ∧ ∀ x, axisLoss 8 20 20 (-1) t ≤ axisLoss 8 20 20 (-1) x := by
  refine ⟨-1, rfl, (focal 8 20 20 (-1) (by norm_num) (by norm_num)).mpr ?_⟩
  have h₁ : (20 : ℝ) < Real.sqrt 401 := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  have h₂ : (21 : ℝ) < Real.sqrt 481 := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  have h₃ : -1/20 < -1 / Real.sqrt 401 := by
    rw [lt_div_iff₀ (by positivity)]
    linarith only [h₁]
  have h₄ : -3/7 < -9 / Real.sqrt 481 := by
    rw [lt_div_iff₀ (by positivity)]
    linarith only [h₂]
  norm_num [S, abs_le]
  constructor
  · linarith only [h₃, h₄]
  · have h₅ : 0 < 1 / Real.sqrt 401 := by positivity
    have h₆ : 0 < 9 / Real.sqrt 481 := by positivity
    rw [neg_div, neg_div]
    linarith only [h₅, h₆]

theorem select2 :
    ∃ t : ℝ, (t = 4 - Real.sqrt 7 ∧ 1 < t ∧ t < 2) ∧
      ∀ x, axisLoss 8 3 3 (-1) t ≤ axisLoss 8 3 3 (-1) x := by
  let r := Real.sqrt 7
  have h₂ : 2 < r := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  have h₃ : r < 3 := (Real.sqrt_lt (by norm_num) (by norm_num)).mpr (by norm_num)
  have he : r^2 = 7 := Real.sq_sqrt (by norm_num)
  have hq : Real.sqrt ((4-r)^2 + 3^2) = 2 * (r-1) := by
    rw [show (4-r)^2 + 3^2 = (2*(r-1))^2 by nlinarith only [he], Real.sqrt_sq (by linarith)]
  have hR : Real.sqrt ((4-r-8)^2 + 3^2) = 2 * (r+1) := by
    rw [show (4-r-8)^2 + 3^2 = (2*(r+1))^2 by nlinarith only [he], Real.sqrt_sq (by linarith)]
  have h₁ : (4-r) / (2*(r-1)) = (r-1)/4 := by
    rw [div_eq_iff (by linarith : 2*(r-1) ≠ 0)]
    nlinarith only [he]
  have h₄ : (4-r-8) / (2*(r+1)) = -(r+1)/4 := by
    rw [div_eq_iff (by linarith : 2*(r+1) ≠ 0)]
    nlinarith only [he]
  have hgt : -1 < 4-r := by linarith
  refine ⟨4-r, ⟨rfl, by linarith, by linarith⟩,
    (nonfocal 8 3 3 (-1) (4-r) (by norm_num) (by norm_num) hgt.ne').mpr
      (.inl ⟨hgt, ?_⟩)⟩
  rw [S, hq, hR, h₁, h₄]
  ring

theorem select6 :
    ∃ t : ℝ, (1 < t ∧ t < 2) ∧ ∀ x, axisLoss 8 7 7 (-1) t ≤ axisLoss 8 7 7 (-1) x := by
  apply bracket 7 1 2 (by norm_num) (by norm_num) (by norm_num)
  · have h₁ : 1 / Real.sqrt 50 < 1/6 := by
      rw [div_lt_iff₀ (by positivity)]
      linarith only [(Real.lt_sqrt (by norm_num : (0 : ℝ) ≤ 6)).mpr (by norm_num : (6:ℝ)^2 < 50)]
    have h₂ : -7 / Real.sqrt 98 < -7/10 := by
      rw [div_lt_iff₀ (by positivity)]
      linarith only [(Real.sqrt_lt (by norm_num : (0:ℝ) ≤ 98)
        (by norm_num : (0 : ℝ) ≤ 10)).mpr (by norm_num)]
    norm_num [S] at h₁ h₂ ⊢
    linarith only [h₁,h₂]
  · have h₁ : 1/4 < 2 / Real.sqrt 53 := by
      rw [lt_div_iff₀ (by positivity)]
      linarith only [(Real.sqrt_lt (by norm_num : (0:ℝ) ≤ 53)
        (by norm_num : (0 : ℝ) ≤ 8)).mpr (by norm_num)]
    have h₂ : -2/3 < -6 / Real.sqrt 85 := by
      rw [lt_div_iff₀ (by positivity)]
      linarith only [(Real.lt_sqrt (by norm_num : (0 : ℝ) ≤ 9)).mpr (by norm_num : (9:ℝ)^2 < 85)]
    norm_num [S] at h₁ h₂ ⊢
    linarith only [h₁,h₂]

theorem select8 :
    ∃ t : ℝ, (0 < t ∧ t < 1) ∧ ∀ x, axisLoss 8 1 1 (-1) t ≤ axisLoss 8 1 1 (-1) x := by
  apply bracket 1 0 1 (by norm_num) (by norm_num) (by norm_num)
  · norm_num [S]
    rw [div_lt_iff₀ (by positivity)]
    linarith only [(Real.sqrt_lt (by norm_num : (0:ℝ) ≤ 65)
      (by norm_num : (0 : ℝ) ≤ 9)).mpr (by norm_num)]
  · have h₁ : 1/2 < 1 / Real.sqrt 2 := by
      rw [lt_div_iff₀ (by positivity)]
      linarith only [(Real.sqrt_lt (by norm_num : (0:ℝ) ≤ 2)
        (by norm_num : (0 : ℝ) ≤ 2)).mpr (by norm_num)]
    have h₂ : -1 < -7 / Real.sqrt 50 := by
      rw [lt_div_iff₀ (by positivity)]
      linarith only [(Real.lt_sqrt (by norm_num : (0 : ℝ) ≤ 7)).mpr (by norm_num : (7:ℝ)^2 < 50)]
    norm_num [S] at h₁ h₂ ⊢
    linarith only [h₁,h₂]

end FW
