import Proofs.Separability
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# Lifting the entire quartic quotient to the fixed curve

We work in the quotient ring itself, allowing zero divisors. Every cancellation
uses a proved unit. The spanning and generation claims are statements about
the algebra, without a choice of geometric roots.
-/
noncomputable section
namespace FW
open Polynomial
namespace Curve
set_option maxHeartbeats 1500000
variable {K : Type} [CommRing K] [Algebra ℚ K]

private theorem unit16 : IsUnit (16:K) := by
  simpa only [map_ofNat] using (isUnit_iff_ne_zero.mpr (by norm_num : (16:ℚ) ≠ 0)).map (algebraMap ℚ K)

omit [Algebra ℚ K] in
private theorem quotient {x : K} (hx : IsUnit x) (y : K) : ∃ t, x*t = y := by
  obtain ⟨i,hi⟩ := hx.exists_right_inv
  exact ⟨i*y,by rw [←mul_assoc,hi,one_mul]⟩

private theorem coordinate (x b u : K) (hx : IsUnit x) (hb : IsUnit b)
    (hu : u^2*(x^2+b^2) = 16*x^2) :
    ∃ s, x*s = b*u ∧ s^2 + u^2 = 16 ∧ IsUnit s := by
  obtain ⟨s,hs⟩ := quotient hx (b*u)
  have hu' : IsUnit (u^2) := isUnit_of_mul_isUnit_left (hu.symm ▸ unit16.mul (hx.pow 2))
  have huu : IsUnit u := isUnit_of_mul_isUnit_left (by rwa [← sq])
  refine ⟨s,hs, ?_,isUnit_of_mul_isUnit_right (show IsUnit (x*s) by rw [hs]; exact hb.mul huu)⟩
  apply (hx.pow 2).mul_left_cancel
  linear_combination hu + (x*s+b*u)*hs

private theorem circles (x y b c : K) (hx : IsUnit x) (hy : IsUnit y)
    (hb : IsUnit b) (hc : IsUnit c)
    (hq : IsUnit (x^2+b^2)) (hr : IsUnit (y^2+c^2))
    (hf : (4*x^2*(y^2+c^2)+4*y^2*(x^2+b^2)-(x^2+b^2)*(y^2+c^2))^2 -
      4*(4*x^2*(y^2+c^2))*(4*y^2*(x^2+b^2)) = 0) :
    ∃ w s r, x*s = b*(1+w) ∧ y*r = c*(1-w) ∧ s^2+(1+w)^2 = 16 ∧
       r^2+(1-w)^2 = 16 ∧ IsUnit s ∧ IsUnit r := by
  let U := 4*x^2*(y^2+c^2)
  let V := 4*y^2*(x^2+b^2)
  let W := (x^2+b^2)*(y^2+c^2)
  have hw : IsUnit W := hq.mul hr
  obtain ⟨w,hw'⟩ := quotient hw (U-V)
  change (U+V-W)^2 - 4*U*V = 0 at hf
  have he : (1+w)^2*W = 4*U := by
    apply hw.mul_right_cancel
    linear_combination hf + (2*W + W*w + (U-V))*hw'
  have he' : (1-w)^2*W = 4*V := by
    apply hw.mul_right_cancel
    linear_combination hf + (-2*W + W*w + (U-V))*hw'
  have hu : (1+w)^2*(x^2+b^2) = 16*x^2 := by
    apply hr.mul_right_cancel
    rw [mul_assoc, he]
    unfold U
    ring
  have hv : (1-w)^2*(y^2+c^2) = 16*y^2 := by
    apply hq.mul_right_cancel
    rw [mul_assoc, mul_comm (y^2+c^2), he']
    unfold V
    ring
  obtain ⟨s,hxs,hs,hus⟩ := coordinate x b _ hx hb hu
  obtain ⟨r,hyr,hr',hur⟩ := coordinate y c _ hy hc hv
  exact ⟨w,s,r,hxs,hyr,hs,hr',hus,hur⟩

private theorem divide_mem [Module.Finite ℚ K] (S : Subalgebra ℚ K) (x s : K)
    (hs : s ∈ S) (hu : IsUnit s) (h : x*s ∈ S) : x ∈ S := by
  let t : S := ⟨s,hs⟩
  have ht : Function.Injective (LinearMap.mulLeft ℚ t) := by
    intro a b hab
    apply Subtype.ext
    exact hu.mul_left_cancel (congrArg (fun z : S => (z:K)) hab)
  obtain ⟨u,hu'⟩ := LinearMap.surjective_of_injective ht ⟨x*s,h⟩
  have hv : s*(u:K) = x*s := congrArg (fun z : S => (z:K)) hu'
  rw [mul_comm] at hv
  rw [← hu.mul_right_cancel hv]
  exact u.property

private theorem curve [Module.Finite ℚ K] (x k b c : K) (hb : b ∈ (⊥ : Subalgebra ℚ K))
    (w s r : K) (hx : x*s = b*(1+w)) (hy : (x-k)*r = c*(1-w))
    (hs : s^2+(1+w)^2=16) (hr : r^2+(1-w)^2=16) (hu : IsUnit s) :
    ∃ A B : K, (1+A^2)*(1+B^2)=16 ∧
      -k*(A^2-B^2) + (b-c)*A*(1+B^2) + (b+c)*B*(1+A^2) = 0 ∧
      x ∈ Algebra.adjoin ℚ ({A,B} : Set K) := by
  have h2 : IsUnit (2:K) := by
    simpa only [map_ofNat] using (isUnit_iff_ne_zero.mpr (by norm_num : (2:ℚ) ≠ 0)).map (algebraMap ℚ K)
  obtain ⟨A,hA⟩ := quotient h2 (r+s)
  obtain ⟨B,hB⟩ := quotient h2 (r-s)
  have hs' : s = A-B := by apply h2.mul_left_cancel; linear_combination hB - hA
  have hr' : r = A+B := by apply h2.mul_left_cancel; linear_combination -hA - hB
  subst s r
  have hw : w = A*B := by
    apply (h2.pow 2).mul_left_cancel
    linear_combination hs - hr
  subst w
  refine ⟨A,B,?_,?_,?_⟩
  · linear_combination hs
  · linear_combination -(A+B)*hx + (A-B)*hy
  · let S := Algebra.adjoin ℚ ({A,B} : Set K)
    have ha : A ∈ S := Algebra.subset_adjoin (by simp)
    have hb' : B ∈ S := Algebra.subset_adjoin (by simp)
    apply divide_mem S x (A-B) (S.sub_mem ha hb') hu
    rw [hx]
    exact S.mul_mem (show b ∈ S from (bot_le : (⊥ : Subalgebra ℚ K) ≤ S) hb)
      (S.add_mem S.one_mem (S.mul_mem ha hb'))

end Curve

open Curve

theorem quartic_curve (k b c : ℚ) (h : Params k b c) (p : ℚ[X]) (hp : p.natDegree = 4)
    (hd : p ∣ F k b c) :
    Module.Finite ℚ (AdjoinRoot p) ∧ Module.finrank ℚ (AdjoinRoot p) = 4 ∧
    ∃ A B : AdjoinRoot p, (1 + A^2) * (1 + B^2) = 16 ∧
      -(algebraMap ℚ (AdjoinRoot p) k) * (A^2-B^2) +
      (algebraMap ℚ (AdjoinRoot p) (b-c))*A*(1+B^2) +
      (algebraMap ℚ (AdjoinRoot p) (b+c))*B*(1+A^2) = 0 ∧
      Algebra.adjoin ℚ ({A,B} : Set (AdjoinRoot p)) = ⊤ := by
  have hdim : Module.finrank ℚ (AdjoinRoot p) = 4 :=
    (finrank_quotient_span_eq_natDegree (f := p)).trans hp
  have hfin : Module.Finite ℚ (AdjoinRoot p) := Module.finite_of_finrank_pos (by omega)
  refine ⟨hfin,hdim,?_⟩
  have hp₀ : p ≠ 0 := by intro he; simp [he] at hp
  obtain ⟨u,v,huv⟩ := Simple.denominators_coprime k b c h p hp₀ hd
  let φ := AdjoinRoot.mk p
  let ι := algebraMap ℚ (AdjoinRoot p)
  have hm (z : ℚ) : φ (C z) = ι z := rfl
  have hz : φ p = 0 := AdjoinRoot.mk_eq_zero.mpr (dvd_refl p)
  have he := congrArg φ huv
  simp only [map_mul,map_add,map_sub,map_pow,map_one,hz,mul_zero,zero_add,hm] at he
  have hunit := IsUnit.of_mul_eq_one_right _ he
  have hxy := isUnit_of_mul_isUnit_left hunit
  have hqr := isUnit_of_mul_isUnit_right hunit
  have hf : φ (F k b c) = 0 := AdjoinRoot.mk_eq_zero.mpr hd
  simp only [F,map_add,map_sub,map_mul,map_pow,map_ofNat,hm] at hf
  obtain ⟨w,s,r,hxs,hyr,hs,hr,hsu,_⟩ :=
    circles (φ X) (φ X - ι k) (ι b) (ι c)
      (isUnit_of_mul_isUnit_left hxy) (isUnit_of_mul_isUnit_right hxy)
      ((isUnit_iff_ne_zero.mpr h.1.ne').map ι) ((isUnit_iff_ne_zero.mpr h.2.1.ne').map ι)
      (isUnit_of_mul_isUnit_left hqr) (isUnit_of_mul_isUnit_right hqr) hf
  obtain ⟨A,B,hj,ht,hx⟩ := curve (φ X) (ι k) (ι b) (ι c) (Subalgebra.algebraMap_mem _ b)
    w s r hxs hyr hs hr hsu
  refine ⟨A,B,hj,by rw [map_sub,map_add]; exact ht,top_unique ?_⟩
  rw [← AdjoinRoot.adjoinRoot_eq_top (f := p)]
  exact Algebra.adjoin_le (Set.singleton_subset_iff.mpr hx)

end FW
