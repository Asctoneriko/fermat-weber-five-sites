import Definitions
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.FunProp

/-!
The plane has the product topology. All quantitative statements use the
Euclidean square root from Definitions. One site already bounds the sublevel
set used for compactness. We use the determinant identity for midpoint
strictness, so no smoothness is assumed at a site.
-/

noncomputable section
namespace FW

private theorem ed_nonneg (A B : Plane) : 0 ≤ ed A B :=
  Real.sqrt_nonneg _

private theorem ed_sq (A B : Plane) :
    ed A B ^ 2 = (A.1 - B.1)^2 + (A.2 - B.2)^2 :=
  Real.sq_sqrt (by positivity)

private theorem loss_continuous (P : Sites) : Continuous (loss P) := by
  unfold loss ed
  fun_prop

theorem best_exists (P : Sites) : ∃ A, Best P A := by
  let O := pt P 0
  let r := loss P O
  let K := Set.Icc (O.1 - r) (O.1 + r) ×ˢ Set.Icc (O.2 - r) (O.2 + r)
  have hr : 0 ≤ r := Finset.sum_nonneg fun i _ => ed_nonneg O (pt P i)
  have ho : O ∈ K := by
    exact ⟨⟨sub_le_self _ hr, le_add_of_nonneg_right hr⟩,
      ⟨sub_le_self _ hr, le_add_of_nonneg_right hr⟩⟩
  have hk : IsCompact K := isCompact_Icc.prod isCompact_Icc
  obtain ⟨A, _, hA⟩ := hk.exists_isMinOn ⟨O, ho⟩ (loss_continuous P).continuousOn
  refine ⟨A, fun B => ?_⟩
  by_cases small : loss P B ≤ r
  · have hd : ed B O ≤ loss P B :=
      Finset.single_le_sum (f := fun i => ed B (pt P i))
        (fun i _ => ed_nonneg B (pt P i)) (Finset.mem_univ 0)
    have h₁ : |B.1 - O.1| ≤ r := by
      rw [← Real.sqrt_sq_eq_abs]
      exact (Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg _))).trans (hd.trans small)
    have h₂ : |B.2 - O.2| ≤ r := by
      rw [← Real.sqrt_sq_eq_abs]
      exact (Real.sqrt_le_sqrt (le_add_of_nonneg_left (sq_nonneg _))).trans (hd.trans small)
    rcases abs_le.mp h₁ with ⟨hx, hx'⟩
    rcases abs_le.mp h₂ with ⟨hy, hy'⟩
    apply isMinOn_iff.mp hA B
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  · exact (isMinOn_iff.mp hA O ho).trans (le_of_not_ge small)

private def half (A B : Plane) : Plane := ((A.1+B.1)/2, (A.2+B.2)/2)

private theorem midpoint_ed (A B D : Plane) :
    2 * ed (half A B) D ≤ ed A D + ed B D ∧
    (cross A B D ≠ 0 → 2 * ed (half A B) D < ed A D + ed B D) := by
  let q := (A.1 - D.1) * (B.1 - D.1) + (A.2 - D.2) * (B.2 - D.2)
  have hq : (ed A D * ed B D)^2 = q^2 + (cross A B D)^2 := by
    rw [mul_pow, ed_sq, ed_sq]
    unfold q cross
    ring
  have hn := mul_nonneg (ed_nonneg A D) (ed_nonneg B D)
  have h1 : q ≤ ed A D * ed B D := by
    nlinarith only [hq, hn, sq_nonneg (cross A B D)]
  have hid : (ed A D + ed B D)^2 - (2 * ed (half A B) D)^2 =
      2 * (ed A D * ed B D - q) := by
    rw [add_sq, mul_pow, ed_sq, ed_sq, ed_sq]
    unfold q half
    dsimp
    ring
  have hh := add_nonneg (ed_nonneg A D) (ed_nonneg B D)
  refine ⟨?_, fun h => ?_⟩
  · nlinarith only [hid, h1, hh]
  · have h2 : q < ed A D * ed B D := by
      apply lt_of_le_of_ne h1
      intro he
      rw [he] at hq
      linarith only [hq, sq_pos_of_ne_zero h]
    nlinarith only [hid, h2, hh]

theorem best_eq (P : Sites) (hs : Spans P) {A B : Plane}
    (ha : Best P A) (hb : Best P B) : A = B := by
  by_contra h
  obtain ⟨j,hj⟩ := hs A B h
  have gt : 2 * loss P (half A B) < loss P A + loss P B := by
    unfold loss
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_lt_sum (fun i _ => (midpoint_ed A B (pt P i)).1)
      ⟨j, Finset.mem_univ j, (midpoint_ed A B (pt P j)).2 hj⟩
  linarith [ha (half A B), hb (half A B)]

theorem unique (P : Sites) (h : Valid P) : ∃! A, Best P A := by
  obtain ⟨A, hA⟩ := best_exists P
  exact ⟨A, hA, fun _ hB => best_eq P h.2.1 hB hA⟩

theorem reflected_ed {u v d : ℝ} (hn : 0 < u^2 + v^2) {A B A' B' : Plane}
    (ha : Mirrors u v d A A') (hb : Mirrors u v d B B') : ed A B = ed A' B' := by
  have h₁ : v * (A.1 - B.1) - u * (A.2 - B.2) =
      v * (A'.1 - B'.1) - u * (A'.2 - B'.2) := by
    linarith only [ha.1, hb.1]
  have h₂ : u * (A.1 - B.1) + v * (A.2 - B.2) =
      -(u * (A'.1 - B'.1) + v * (A'.2 - B'.2)) := by
    linarith only [ha.2, hb.2]
  have norm (a b : ℝ) : (u^2 + v^2) * (a^2 + b^2) =
      (v*a-u*b)^2 + (u*a+v*b)^2 := by ring
  unfold ed
  congr 1
  apply mul_left_cancel₀ hn.ne'
  rw [norm, norm, h₁, h₂, neg_sq]

theorem on_axis (P : Sites) (h : Valid P) (A : Plane) (ha : Best P A)
    (u v d : ℝ) (hn : 0 < u^2 + v^2) (σ : Equiv.Perm (Fin 5))
    (hs : ∀ i, Mirrors u v d (pt P i) (pt P (σ i))) :
    u * A.1 + v * A.2 = d := by
  let r := 2 * (d - u*A.1 - v*A.2) / (u^2 + v^2)
  let B : Plane := (A.1 + u*r, A.2 + v*r)
  have hm : Mirrors u v d A B := by
    unfold Mirrors
    dsimp [B]
    constructor
    · ring
    · have hr : (u^2 + v^2) * r = 2 * (d - u*A.1 - v*A.2) :=
        mul_div_cancel₀ _ hn.ne'
      linarith only [hr]
  have he : loss P A = loss P B :=
    Fintype.sum_equiv σ (fun i => ed A (pt P i)) (fun i => ed B (pt P i))
      (fun i => reflected_ed hn hm (hs i))
  have hab : A = B := best_eq P h.2.1 ha (fun C => he.symm.le.trans (ha C))
  have hm' := hm.2
  rw [← hab] at hm'
  linarith only [hm']

end FW

