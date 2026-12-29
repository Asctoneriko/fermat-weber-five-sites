import Definitions

/-! Decompose the image of a labelled configuration, peeling off a
positive-height site and its reflected partner at each step. The resulting
identities hold for the actual loss at every point of the axis. -/

noncomputable section
namespace FW

private def stable (U : Finset (ℚ × ℚ)) : Prop :=
  ∀ P ∈ U, (P.1,-P.2) ∈ U

private theorem peel (U : Finset (ℚ × ℚ)) (hs : stable U)
    (ho : ∃ P ∈ U, P.2 ≠ 0) :
    ∃ (a b : ℚ) (T : Finset (ℚ × ℚ)), 0 < b ∧ (a,b) ∈ U ∧ (a,b) ∉ T ∧
      stable T ∧ T.card = U.card - 2 ∧
      ∀ f : ℚ × ℚ → ℝ, ∑ P ∈ U, f P = f (a,b) + f (a,-b) + ∑ P ∈ T, f P := by
  have hpos : ∃ a b : ℚ, 0 < b ∧ (a,b) ∈ U := by
    obtain ⟨⟨x,y⟩, hxy, hy⟩ := ho
    change y ≠ 0 at hy
    rcases hy.lt_or_gt with h|h
    · exact ⟨x, -y, neg_pos.mpr h, hs (x,y) hxy⟩
    · exact ⟨x, y, h, hxy⟩
  obtain ⟨a,b,hb,hu⟩ := hpos
  let T := (U.erase (a,b)).erase (a,-b)
  have hv : (a,-b) ∈ U.erase (a,b) :=
    Finset.mem_erase.mpr ⟨by simp; linarith, hs (a,b) hu⟩
  refine ⟨a,b,T,hb,hu,by simp [T],?_,?_,?_⟩
  · rintro ⟨x,y⟩ he
    have he' := hs (x,y) (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase he))
    simp only [T, Finset.mem_erase, ne_eq, Prod.mk.injEq] at he ⊢
    exact ⟨fun h => he.2.1 ⟨h.1,neg_inj.mp h.2⟩,
      fun h => he.1 ⟨h.1,by linarith only [h.2]⟩, he'⟩
  · rw [show T = _ from rfl, Finset.card_erase_of_mem hv, Finset.card_erase_of_mem hu]
    omega
  · intro f
    rw [← Finset.add_sum_erase _ f hu, ← Finset.add_sum_erase _ f hv, add_assoc]

private def atAxis (r : ℝ) (P : ℚ × ℚ) : ℝ := ed (r,0) (P.1,P.2)

private theorem off_contribution (a b : ℚ) (r : ℝ) :
    atAxis r (a,b) + atAxis r (a,-b) =
    2 * Real.sqrt ((r-a)^2 + (b:ℝ)^2) := by
  simp [atAxis,ed,two_mul]

private theorem on_contribution (P : ℚ × ℚ) (hy : P.2 = 0) (r : ℝ) :
    atAxis r P = |r - P.1| := by
  simp [atAxis,ed,hy,Real.sqrt_sq_eq_abs]

theorem orbits (Q : Sites) (t : ℝ) (hi : Function.Injective Q)
    (hs : ∀ i, ∃ j, Q j = ((Q i).1, -(Q i).2)) (ho : ∃ i, (Q i).2 ≠ 0)
    (ha : Best Q (t,0)) :
    ∃ (a b : ℚ), 0 < b ∧
      ((∃ x y z : ℚ, ∀ r : ℝ,
        2 * Real.sqrt ((t-a)^2 + (b:ℝ)^2) + |t-a-x| + |t-a-y| + |t-a-z| ≤
        2 * Real.sqrt (r^2 + (b:ℝ)^2) + |r-x| + |r-y| + |r-z|) ∨
       (∃ k c z : ℚ, Params k b c ∧
        ∀ r : ℝ, axisLoss k b c z (t-a) ≤ axisLoss k b c z r)) := by
  let U := Finset.univ.image Q
  have hc : U.card = 5 := by simp [U, Finset.card_image_of_injective _ hi]
  have hU : stable U := by
    intro P hP
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hP
    obtain ⟨j,hj⟩ := hs i
    exact Finset.mem_image.mpr ⟨j, Finset.mem_univ _, hj⟩
  have hw : ∃ P ∈ U, P.2 ≠ 0 := by
    obtain ⟨i,h⟩ := ho
    exact ⟨Q i, Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩, h⟩
  obtain ⟨a,b,T,hb,_,hrem,hT,hcard,hf⟩ := peel U hU hw
  rw [hc] at hcard
  have hs₁ (r : ℝ) : loss Q (r+a,0) =
      2 * Real.sqrt (r^2 + (b:ℝ)^2) + ∑ P ∈ T, atAxis (r+a) P := by
    calc
      _ = ∑ P ∈ U, atAxis (r+a) P := (Finset.sum_image hi.injOn).symm
      _ = _ := by rw [hf, off_contribution, add_sub_cancel_right]
  have hmin (r : ℝ) : loss Q (t-a+a,0) ≤ loss Q (r+a,0) := by
    rw [sub_add_cancel]
    exact ha _
  refine ⟨a,b,hb,?_⟩
  by_cases h₂ : ∃ R ∈ T, R.2 ≠ 0
  · right
    obtain ⟨d,c,V,hc,hd,_,hV,hv,hg⟩ := peel T hT h₂
    rw [hcard] at hv
    obtain ⟨Z,hZ⟩ := Finset.card_eq_one.mp hv
    have hz : Z.2 = 0 := by
      rw [hZ] at hV
      have he := Finset.mem_singleton.mp (hV Z (Finset.mem_singleton_self Z))
      have hh : -Z.2 = Z.2 := congrArg Prod.snd he
      linarith
    have hp : Params (d-a) b c := by
      refine ⟨hb,hc,?_⟩
      by_contra! he
      rw [sub_eq_zero.mp he.1, ← he.2] at hd
      exact hrem hd
    have hval (r : ℝ) : loss Q (r+a,0) = axisLoss (d-a : ℚ) b c (Z.1-a : ℚ) r := by
      rw [hs₁, hg, hZ, Finset.sum_singleton, off_contribution, on_contribution Z hz]
      simp only [axisLoss, Rat.cast_sub]
      rw [show r+a-(d:ℝ) = r-((d:ℝ)-a) by ring,
        show r+a-(Z.1:ℝ) = r-((Z.1:ℝ)-a) by ring]
      ring
    refine ⟨d-a,c,Z.1-a,hp,fun r => ?_⟩
    rw [← hval, ← hval]
    exact hmin r
  · left
    push Not at h₂
    obtain ⟨X,Y,Z,hxy,hxz,hyz,hxyz⟩ := Finset.card_eq_three.mp hcard
    have hx := h₂ X (by simp [hxyz])
    have hy := h₂ Y (by simp [hxyz])
    have hz := h₂ Z (by simp [hxyz])
    have hval (r : ℝ) : loss Q (r+a,0) =
        2 * Real.sqrt (r^2 + (b:ℝ)^2) + |r-((X.1-a : ℚ):ℝ)| +
        |r-((Y.1-a : ℚ):ℝ)| + |r-((Z.1-a : ℚ):ℝ)| := by
      rw [hs₁,hxyz, Finset.sum_insert (by simp [hxy,hxz]),
        Finset.sum_insert (by simp [hyz]), Finset.sum_singleton,
        on_contribution X hx, on_contribution Y hy, on_contribution Z hz]
      simp only [Rat.cast_sub]
      rw [show r+a-(X.1:ℝ) = r-((X.1:ℝ)-a) by ring,
        show r+a-(Y.1:ℝ) = r-((Y.1:ℝ)-a) by ring,
        show r+a-(Z.1:ℝ) = r-((Z.1:ℝ)-a) by ring]
      ring
    refine ⟨X.1-a,Y.1-a,Z.1-a,fun r => ?_⟩
    rw [← hval, ← hval]
    exact hmin r

end FW

