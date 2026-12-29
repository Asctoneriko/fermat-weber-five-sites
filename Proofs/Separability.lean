import Proofs.Parity
import Mathlib.Algebra.Squarefree.Basic
import Mathlib.Data.Rat.Lemmas

/-!
# Excluding repeated factors directly

A repeated root would give a point on both circles at which the linear
constraint is tangent. The squared ratio of their transverse coordinates
satisfies a cubic and a quadratic. Positivity over the ground field makes
a linear combination effective even when the cubic has nonreal roots.
-/
noncomputable section
namespace FW
open Polynomial
namespace Simple
set_option maxHeartbeats 2000000

private def α {K : Type*} [CommRing K] (B H : K) := 24 * (9 - 3 * B + H)
private def β {K : Type*} [CommRing K] (B H : K) := 24 * (9 * B - 3 + H)
private def γ {K : Type*} [CommRing K] (B H : K) :=
  9 * (B^2 - 34 * B + 1) - 22 * H * (B+1) - 15 * H^2

private theorem coeff_nonzero (B H : ℚ) (hb : 0 < B) (hh : 0 ≤ H)
    (h0 : β B H ^ 2 - α B H * γ B H = 0)
    (h1 : α B H ^ 2 * B - β B H * γ B H = 0) : False := by
  have hsum : 0 < α B H + β B H := by unfold α β; linarith
  have hneg : 8 * γ B H + α B H * B + β B H < 0 := by
    unfold γ α β
    nlinarith [mul_nonneg hh hb.le, sq_nonneg H]
  have hγ : 0 < γ B H := by
    rcases lt_or_ge 0 (α B H) with ha|ha
    · by_contra! hn
      have hβ : (β B H)^2 = 0 := by
        nlinarith [sq_nonneg (β B H), mul_nonpos_of_nonneg_of_nonpos ha.le hn]
      rw [sq_eq_zero_iff.mp hβ] at h1
      nlinarith [mul_pos (sq_pos_of_pos ha) hb]
    · have ht : 0 < β B H := by linarith
      by_contra! hn
      have aux : (α B H)^2 = 0 := by
        by_contra h
        have hs := mul_pos (lt_of_le_of_ne (sq_nonneg _) (Ne.symm h)) hb
        nlinarith [mul_nonpos_of_nonneg_of_nonpos ht.le hn]
      rw [sq_eq_zero_iff.mp aux] at h0
      nlinarith
  have ha : 0 ≤ α B H := by
    by_contra! hn
    nlinarith [mul_neg_of_neg_of_pos hn hγ]
  have ht : 0 ≤ β B H := by
    by_contra! hn
    nlinarith [mul_neg_of_neg_of_pos hn hγ, mul_nonneg (sq_nonneg (α B H)) hb.le]
  linarith [mul_nonneg ha hb.le]

variable {K : Type*} [Field K] [CharZero K]

private theorem ratio_rat (L : K) (B H : ℚ) (hb : 0 < B) (hh : 0 ≤ H)
    (h3 : L^3 = (B : K))
    (h2 : α (B:K) (H:K) * L^2 + β (B:K) (H:K) * L + γ (B:K) (H:K) = 0) :
    ∃ l : ℚ, L = (l : K) := by
  let E := β B H ^ 2 - α B H * γ B H
  let T := α B H ^ 2 * B - β B H * γ B H
  have he : L * (E:K) = (T:K) := by
    unfold E T
    unfold α β γ at *
    push_cast
    linear_combination
      (24 * (9 - 3 * (B:K) + H))^2 * h3 +
      (24 * (9 * (B:K) - 3 + H) - 24 * (9 - 3 * (B:K) + H) * L) * h2
  have hn : E ≠ 0 := by
    intro h
    have ht : (T:K) = 0 := by rw [← he,h]; simp
    exact coeff_nonzero B H hb hh h (by exact_mod_cast ht)
  exact ⟨T/E, by rw [Rat.cast_div, eq_div_iff (by exact_mod_cast hn)]; exact he⟩

private theorem eliminate_ratio (L H s w : K) (hs : s^2 = 15 - 2*w - w^2)
    (hd : (L-1)*s^2 = 4*w)
    (hk : H * s^2 = ((L+1)-(L-1)*w)^2) :
    α (L^3) H * L^2 + β (L^3) H * L + γ (L^3) H = 0 ∧
    ((L+1)^2 + 15*(L-1)^2) * ((L-1)*w) = 60*H - 2*(L+1)*((L+1)^2 - 15*(L-1)^2) := by
  let a := L+1
  let d := L-1
  let m := d*w
  have ht : s^2 * (m+2*a) = 60 := by
    unfold m d a
    linear_combination (w+2) * hd + 4 * hs
  have hm : m^2 + 2*a*m - 15*d^2 = 0 := by
    unfold m d a
    linear_combination (L-1)^2 * hs - (L-1)*hd
  have hk' : H*s^2 = (a-m)^2 := hk
  have he : (a^2+15*d^2)*m = 60*H - 2*a*(a^2-15*d^2) := by
    linear_combination H * ht - (m+2*a) * hk' + (2*a-m) * hm
  refine ⟨?_,he⟩
  let N := a^2 + 15*d^2
  let R := 60*H - 2*a*(a^2-15*d^2)
  change N*m = R at he
  have hpoly : R^2 + 2*a*N*R - 15*d^2*N^2 = 0 := by
    rw [← he]
    linear_combination N^2 * hm
  have hid : (-240 : K) * (α (L^3) H * L^2 + β (L^3) H * L + γ (L^3) H) =
      R^2 + 2*a*N*R - 15*d^2*N^2 := by
    unfold α β γ R N a d
    ring
  exact (mul_eq_zero.mp (hid.trans hpoly)).resolve_left (by norm_num)

private theorem rational_w (L s w : K) (B H : ℚ) (hb : 0 < B) (hh : 0 ≤ H)
    (hs : s^2 = 15 - 2*w - w^2) (hd : (L-1)*s^2 = 4*w)
    (hk : (H:K) * s^2 = ((L+1)-(L-1)*w)^2) (hl : L^3 = (B:K)) :
    ∃ l z : ℚ, L = (l:K) ∧ w = (z:K) := by
  obtain ⟨hpoly,hw⟩ := eliminate_ratio L H s w hs hd hk
  rw [hl] at hpoly
  obtain ⟨l,rfl⟩ := ratio_rat _ _ _ hb hh hl hpoly
  by_cases hd₁ : l = 1
  · rw [hd₁,Rat.cast_one,sub_self,zero_mul] at hd
    exact ⟨l,0,rfl,by rw [Rat.cast_zero]; linear_combination -hd / 4⟩
  have hden : (l+1)^2 + 15*(l-1)^2 ≠ 0 := by
    have := sq_pos_of_ne_zero (sub_ne_zero.mpr hd₁)
    nlinarith [sq_nonneg (l+1)]
  refine ⟨l, (60*H - 2*(l+1)*((l+1)^2-15*(l-1)^2))/(((l+1)^2+15*(l-1)^2)*(l-1)),
    rfl, ?_⟩
  have hne := mul_ne_zero hden (sub_ne_zero.mpr hd₁)
  rw [Rat.cast_div, eq_div_iff (by exact_mod_cast hne)]
  push_cast
  linear_combination hw

private theorem no_tangent (x y s r w : K) (k b c : ℚ) (hb : 0 < b) (hc : 0 < c)
    (hx : ∀ z : ℚ, x ≠ (z:K)) (hxy : x - y = (k:K))
    (hs : s^2 = 15 - 2*w - w^2) (hr : r^2 = 15 + 2*w - w^2)
    (hsn : s ≠ 0) (hrn : r ≠ 0)
    (hu : x*s = (b:K)*(1+w)) (hv : y*r = (c:K)*(1-w))
    (ht : (c:K)*s^3 + (b:K)*r^3 = 0) : False := by
  have hb' : (b:K) ≠ 0 := by exact_mod_cast hb.ne'
  let L := (r/s)^2
  have hls : L*s^2 = r^2 := by unfold L; field_simp
  have hd : (L-1)*s^2 = 4*w := by linear_combination hls + hr - hs
  have ht' : (c:K)*s = -(b:K)*L*r := by
    apply mul_right_cancel₀ (pow_ne_zero 2 hsn)
    linear_combination ht + (b:K)*r*hls
  have hk : (k:K)*s = (b:K) * ((L+1)-(L-1)*w) := by
    have hy : y*s = -(b:K)*L*(1-w) := by
      apply mul_right_cancel₀ hrn
      linear_combination s*hv + (1-w)*ht'
    linear_combination hu - hy - s*hxy
  have h3 : L^3 = ((c^2/b^2:ℚ):K) := by
    unfold L
    push_cast
    field_simp
    linear_combination ((b:K)*r^3 - (c:K)*s^3)*ht
  have hk₂ : ((k^2/b^2:ℚ):K) * s^2 = ((L+1)-(L-1)*w)^2 := by
    push_cast
    field_simp
    linear_combination ((k:K)*s + (b:K)*((L+1)-(L-1)*w)) * hk
  obtain ⟨l,z,hl,hz⟩ := rational_w L s w (c^2/b^2) (k^2/b^2)
    (by positivity) (by positivity) hs hd hk₂ h3
  by_cases hk₀ : k = 0
  · have hzero : L+1 = (L-1)*w := by
      rw [hk₀,Rat.cast_zero,zero_mul] at hk
      exact sub_eq_zero.mp ((mul_eq_zero.mp hk.symm).resolve_left hb')
    have hn : L - 1 ≠ 0 := by
      intro he
      rw [he,zero_mul,sub_eq_zero.mp he] at hzero
      norm_num at hzero
    have hz5 : w^2 = 5 := by
      apply mul_left_cancel₀ (mul_ne_zero (by norm_num : (3:K) ≠ 0) hn)
      linear_combination (L-1)*hs - hd - 2*w*hzero
    rw [hz] at hz5
    have hs5 : z^2 = 5 := by exact_mod_cast hz5
    have bad : IsSquare (5:ℚ) := ⟨z, by rw [← sq, hs5]⟩
    exact (show Nat.Prime 5 by decide).not_isSquare (Rat.isSquare_ofNat_iff.mp bad)
  let q := b * ((l+1)-(l-1)*z)/k
  have hsq : s = (q:K) := by
    unfold q
    push_cast
    rw [eq_div_iff (by exact_mod_cast hk₀),mul_comm,← hl,← hz]
    exact hk
  apply hx (b*(1+z)/q)
  push_cast
  rw [← hsq,← hz,eq_div_iff hsn]
  exact hu


private def value (x y b c : K) : K :=
  let q := x^2 + b^2
  let R := y^2 + c^2
  let U := 4*x^2 * R
  let V := 4*y^2 * q
  (U+V-q*R)^2 - 4*U*V

private def slope (x y b c : K) : K :=
  let q := x^2 + b^2
  let R := y^2 + c^2
  let U := 4*x^2 * R
  let V := 4*y^2 * q
  let dU := 8*x*R + 4*x^2*(2*y)
  let dV := 8*y*q + 4*y^2*(2*x)
  2*(U+V-q*R)*(dU+dV-(2*x*R+q*(2*y))) - 4*(dU*V+U*dV)

omit [CharZero K] in
private theorem eval_pair (φ : ℚ[X] →+* K) (k b c : ℚ) (hf : φ (F k b c) = 0)
    (hg : φ (derivative (F k b c)) = 0) :
    value (φ X) (φ X - k) b c = 0 ∧ slope (φ X) (φ X - k) b c = 0 := by
  have he (z : ℚ) : φ (C z) = (z:K) := by simpa only [Rat.cast_id,RingHom.comp_apply] using map_ratCast (φ.comp C) z
  constructor
  · simpa only [value,F,map_add,map_mul,map_pow,map_ofNat,map_sub,he] using hf
  · rw [← hg]
    simp only [slope,F,derivative_sq,derivative_mul,derivative_C,
      derivative_ofNat,derivative_X,map_add,map_mul,map_pow,map_ofNat,map_sub,he,
      map_one,map_zero]
    ring


private theorem deriv_identity (x y b c : K) (hf : value x y b c = 0)
    (hg : slope x y b c = 0) :
    let q := x^2 + b^2
    let R := y^2 + c^2
    let U := 4*x^2*R
    let V := 4*y^2*q
    (q*R-U+V)*x*b^2*R^2 + (q*R+U-V)*y*c^2*q^2 = 0 := by
  dsimp only
  unfold value at hf
  unfold slope at hg
  apply mul_left_cancel₀ (by norm_num : (16:K) ≠ 0)
  linear_combination
    2*(2*x*(y^2+c^2)+(x^2+b^2)*(2*y))*hf - (x^2+b^2)*(y^2+c^2)*hg

private theorem cube_identity (x y b c u v q R : K) (hx : x ≠ 0) (hy : y ≠ 0)
    (hu : u^2*q = 16*x^2) (hv : v^2*R = 16*y^2)
    (he : v*x*b^2*R^2 + u*y*c^2*q^2 = 0) :
    c*(b*u/x)^3 + b*(c*v/y)^3 = 0 := by
  have hu' : u^4 * q^2 = 256*x^4 := by
    linear_combination (u^2*q+16*x^2)*hu
  have hv' : v^4 * R^2 = 256*y^4 := by
    linear_combination (v^2*R+16*y^2)*hv
  have ht : b^2*u^3*y^3 + c^2*v^3*x^3 = 0 := by
    apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero (by norm_num : (256:K) ≠ 0) hx) hy)
    linear_combination u^3*v^3*he - x*b^2*u^3*hv' - y*c^2*v^3*hu'
  field_simp
  linear_combination b*c*ht


private theorem denominators (x : K) (k b c : ℚ) (h : Params k b c)
    (hx : ∀ z : ℚ, x ≠ (z:K))
    (hf : value x (x-k) b c = 0) :
    x ≠ 0 ∧ x-k ≠ 0 ∧ x^2+(b:K)^2 ≠ 0 ∧ (x-k)^2+(c:K)^2 ≠ 0 := by
  have hx0 : x ≠ 0 := by simpa only [Rat.cast_zero] using hx 0
  have hy0 : x-k ≠ 0 := sub_ne_zero.mpr (hx k)
  refine ⟨hx0, hy0, ?_⟩
  have hn (hq : x^2+(b:K)^2 = 0) (hr : (x-k)^2+(c:K)^2 = 0) : False := by
    by_cases hk : k = 0
    · rw [hk, Rat.cast_zero, sub_zero] at hr
      have ht : (b:K)^2 = (c:K)^2 := by linear_combination hq - hr
      have ht' : b^2 = c^2 := by exact_mod_cast ht
      exact (h.2.2.resolve_left (not_not.mpr hk))
        (by nlinarith [h.1, h.2.1, sq_nonneg (b-c)])
    · apply hx ((k^2+c^2-b^2)/(2*k))
      push_cast
      rw [eq_div_iff (mul_ne_zero (by norm_num) (by exact_mod_cast hk))]
      linear_combination hq - hr
  constructor
  · intro hq
    apply hn hq
    simpa [value,hq,hx0] using hf
  · intro hr
    apply (fun hq => hn hq hr)
    simpa [value,hr,hy0] using hf

private theorem circle_data (x b u : K) (hx : x ≠ 0) (hb : b ≠ 0)
    (hu : u^2*(x^2+b^2) = 16*x^2) :
    (b*u/x)^2 = 16 - u^2 ∧ b*u/x ≠ 0 ∧ x*(b*u/x) = b*u := by
  have hn : u ≠ 0 := by
    intro h
    simp [h,hx] at hu
  refine ⟨?_,div_ne_zero (mul_ne_zero hb hn) hx,by field_simp⟩
  field_simp
  linear_combination hu

private theorem no_multiple (x : K) (k b c : ℚ) (h : Params k b c)
    (hn : ∀ z : ℚ, x ≠ (z:K))
    (hf : value x (x-k) b c = 0) (hg : slope x (x-k) b c = 0) : False := by
  obtain ⟨hx,hy,hq,hr⟩ := denominators _ _ _ _ h hn hf
  let y := x - (k:K)
  let q := x^2 + (b:K)^2
  let R := y^2 + (c:K)^2
  let U := 4*x^2*R
  let V := 4*y^2*q
  let W := q*R
  let w := (U-V)/W
  have hw : W ≠ 0 := mul_ne_zero hq hr
  have he := deriv_identity _ _ _ _ hf hg
  change (U+V-W)^2 - 4*U*V = 0 at hf
  change (W-U+V)*x*(b:K)^2*R^2 + (W+U-V)*y*(c:K)^2*q^2 = 0 at he
  have hu : (1+w)^2*q = 16*x^2 := by
    apply mul_right_cancel₀ hr
    have hh : (1+w)^2*W = 4*U := by
      unfold w
      field_simp
      linear_combination hf
    rw [mul_assoc]
    exact hh.trans (by unfold U R y; ring)
  have hv : (1-w)^2*R = 16*y^2 := by
    apply mul_right_cancel₀ hq
    have hh : (1-w)^2*W = 4*V := by
      unfold w
      field_simp
      linear_combination hf
    change (1-w)^2*R*q = _
    rw [mul_assoc,mul_comm R q]
    exact hh.trans (by unfold V q; ring)
  have hg' : (1-w)*x*(b:K)^2*R^2 + (1+w)*y*(c:K)^2*q^2 = 0 := by
    unfold w
    field_simp
    linear_combination he
  obtain ⟨hs,hsn,hxs⟩ := circle_data x b (1+w) hx (by exact_mod_cast h.1.ne') hu
  obtain ⟨hr',hrn,hyr⟩ := circle_data y c (1-w) hy (by exact_mod_cast h.2.1.ne') hv
  exact no_tangent x y _ _ w k b c h.1 h.2.1 hn (by unfold y; ring)
    (by linear_combination hs) (by linear_combination hr') hsn hrn hxs hyr
    (cube_identity _ _ _ _ _ _ _ _ hx hy hu hv hg')

theorem irrational_root (p : ℚ[X]) (hp : Irreducible p) (he : Even p.natDegree)
    [Fact (Irreducible p)] : ∀ z : ℚ, AdjoinRoot.mk p X ≠ (z:AdjoinRoot p) := by
  intro z hz
  have hC : AdjoinRoot.mk p (C z) = (z:AdjoinRoot p) := by
    simpa only [Rat.cast_id,RingHom.comp_apply] using map_ratCast ((AdjoinRoot.mk p).comp C) z
  have hd : p ∣ X - C z := AdjoinRoot.mk_eq_zero.mp (by rw [map_sub,hC,hz,sub_self])
  have hle := natDegree_le_of_dvd hd (X_sub_C_ne_zero _)
  rw [natDegree_X_sub_C] at hle
  obtain ⟨m,hm⟩ := he
  have := hp.natDegree_pos
  omega

theorem simple (k b c : ℚ) (h : Params k b c) (p : ℚ[X]) (hp : Irreducible p)
    (hdiv : p ∣ F k b c) (hder : p ∣ derivative (F k b c)) : False := by
  let _ : Fact (Irreducible p) := ⟨hp⟩
  let _ : CharZero (AdjoinRoot p) := charZero_of_injective_ringHom ((AdjoinRoot.mk p).comp C).injective
  obtain ⟨hf,hg⟩ := eval_pair (AdjoinRoot.mk p) k b c
    (AdjoinRoot.mk_eq_zero.mpr hdiv) (AdjoinRoot.mk_eq_zero.mpr hder)
  exact no_multiple _ k b c h (irrational_root p hp (even_factor k b c h p hp hdiv)) hf hg


/-- The four denominators are units modulo every divisor of the octic. -/
theorem denominators_coprime (k b c : ℚ) (h : Params k b c) (p : ℚ[X])
    (hp : p ≠ 0) (hd : p ∣ F k b c) :
    IsCoprime p (X * (X-C k) * ((X^2+C b^2) * ((X-C k)^2+C c^2))) := by
  apply isCoprime_of_dvd _ _ (fun he => hp he.1)
  intro u hu _ hup huq
  obtain ⟨q,_,hq,hqu⟩ := exists_monic_irreducible_factor u hu
  let _ : Fact (Irreducible q) := ⟨hq⟩
  let _ : CharZero (AdjoinRoot q) := charZero_of_injective_ringHom ((AdjoinRoot.mk q).comp C).injective
  have hf := (hqu.trans hup).trans hd
  have he (z : ℚ) : AdjoinRoot.mk q (C z) = (z:AdjoinRoot q) := by
    simpa only [Rat.cast_id,RingHom.comp_apply] using map_ratCast ((AdjoinRoot.mk q).comp C) z
  have hv := AdjoinRoot.mk_eq_zero.mpr hf
  have hz := AdjoinRoot.mk_eq_zero.mpr (hqu.trans huq)
  simp only [F,map_mul,map_add,map_pow,map_sub,map_ofNat,he] at hv hz
  obtain ⟨hx,hy,ha,hb⟩ := denominators _ _ _ _ h
    (irrational_root q hq (even_factor k b c h q hq hf)) hv
  exact mul_ne_zero (mul_ne_zero hx hy) (mul_ne_zero ha hb) hz

end Simple
theorem squarefree (k b c : ℚ) (h : Params k b c) : Squarefree (F k b c) := by
  intro f hf
  by_contra hn
  obtain ⟨p,_,hp,hd⟩ := exists_monic_irreducible_factor f hn
  have hp2 : p^2 ∣ F k b c := by rw [sq]; exact (mul_dvd_mul hd hd).trans hf
  apply Simple.simple k b c h p hp (hd.trans (dvd_of_mul_right_dvd hf))
  simpa using pow_sub_one_dvd_derivative_of_pow_dvd hp2

end FW
