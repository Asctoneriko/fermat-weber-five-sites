import Proofs.Descent

/-!
# Rational points on E₀ by elementary descent

For x ≠ 0 write y/x = m/n in lowest terms. The discriminant of
x² - ((m/n)² + 7)x + 16 = 0 forces the quartic relation below. Its
height is m² + 7n². The argument uses integer quadratic factorizations
and does not require finite generation of an elliptic curve group.

* In second_split the two integral factors have product 16n⁴.
  A congruence modulo 9 removes 2 and 8 as square classes of the
  coefficients. Exchanging the factors makes the new denominator q odd.
* In first_split the product is -15q⁴. Normalization and reduction
  modulo 16 leave the positive coefficient 1 or 5.
* The first case returns the smaller pair (R,S). In the second case
  next_five splits a quadratic over the integers. The product of the
  two new heights is 144R⁴ + 352R²S² + 16S⁴. For R²S² ≥ 25 one height
  is strictly below q⁴. Smaller inputs are disposed of in next_pair.
* The recursive call is on the resulting primitive pair. Its strict
  height decrease is checked by Lean.
-/

noncomputable section
namespace FW.Ezero
open Descent

set_option maxHeartbeats 1500000

private theorem unit_sq (x : ℤ) (h : x ≠ 0) : 1 ≤ x^2 := by
  have : 0 < x^2 := sq_pos_of_ne_zero h
  omega

private theorem primitive_pair (a b : ℤ) (ha : a ≠ 0) (hb : b ≠ 0) :
    ∃ x y k : ℤ, k ≠ 0 ∧ IsCoprime x y ∧ a=x*k ∧ b=y*k := by
  obtain ⟨x,y,hx,hy,hc,he⟩ := rat_pair ((a:ℚ)/b)
    (div_ne_zero (by exact_mod_cast ha) (by exact_mod_cast hb))
  rw [div_mul_eq_mul_div, eq_div_iff (by exact_mod_cast hb : (b:ℚ) ≠ 0)] at he
  have h : x*b=a*y := by exact_mod_cast he
  obtain ⟨k,hk⟩ := hc.dvd_of_dvd_mul_right (show x ∣ a*y from ⟨b,h.symm⟩)
  refine ⟨x,y,k,right_ne_zero_of_mul (hk ▸ ha),hc,hk,?_⟩
  apply mul_left_cancel₀ hx
  rw [h,hk]
  ring

/-- Split a quadratic with integral coefficients and square discriminant
as (vX-u)(zX-w). No primitivity of the second factor is required. -/
private theorem split_quad (A B C D : ℤ) (ha : A ≠ 0) (hc : C ≠ 0)
    (he : D^2=B^2-4*A*C) :
    ∃ u v w z : ℤ, u*w=C ∧ v*z=A ∧ u*z+v*w=B := by
  obtain ⟨X,Y,hs,_,hp⟩ := roots B D (A*C) (by linarith only [he])
  have hx : X ≠ 0 := left_ne_zero_of_mul (hp.symm ▸ mul_ne_zero ha hc)
  obtain ⟨u,v,z,hz,hco,h₁,h₂⟩ := primitive_pair X A hx ha
  rw [h₁,h₂] at hp
  have h : u*Y=v*C := by
    apply mul_right_cancel₀ hz
    linarith only [hp]
  obtain ⟨w,hw⟩ := hco.dvd_of_dvd_mul_left (show u ∣ v*C from ⟨Y,h.symm⟩)
  have hy : Y=v*w := by
    apply mul_left_cancel₀ (left_ne_zero_of_mul (h₁ ▸ hx) : u ≠ 0)
    rw [h,hw]
    ring
  exact ⟨u,v,w,z,hw.symm,h₂.symm,by rw [← h₁,← hy,hs]⟩

def Relation (m n W : ℤ) : Prop := W^2 = (m^2 + 7*n^2)^2 - 64*n^4

private theorem descend_scale (a b D : ℤ) (ha : a ≠ 0) (hb : b ≠ 0)
    (h : Relation a b D) :
    ∃ x y W : ℤ, y ≠ 0 ∧ IsCoprime x y ∧ Relation x y W ∧
      x^2+7*y^2 ≤ a^2+7*b^2 ∧ (x^2=y^2 → a^2=b^2) := by
  obtain ⟨x,y,k,hk,hco,rfl,rfl⟩ := primitive_pair a b ha hb
  unfold Relation at h
  obtain ⟨W,hW⟩ := rat_root ((D:ℚ)/k^2) ((x^2+7*y^2)^2-64*y^4) (by
    rw [div_pow, div_eq_iff (pow_ne_zero _ (pow_ne_zero _ (by exact_mod_cast hk : (k:ℚ) ≠ 0)))]
    have hi : D^2 = ((x^2+7*y^2)^2-64*y^4)*(k^2)^2 := by linarith only [h]
    exact_mod_cast hi)
  refine ⟨x,y,W,left_ne_zero_of_mul hb,hco,hW,?_,?_⟩
  · have : 0 ≤ (x^2+7*y^2)*(k^2-1) :=
      mul_nonneg (by positivity) (sub_nonneg.mpr (unit_sq k hk))
    linarith only [this]
  · intro he
    rw [mul_pow,mul_pow,he]

private theorem next_five (R S p : ℤ) (hr : R ≠ 0) (hs : S ≠ 0)
    (hne : R^2 ≠ S^2) (hbig : 25 ≤ R^2*S^2)
    (he : 4*p^2 = 5*R^4 + 14*R^2*S^2 - 3*S^4) :
    ∃ m n W : ℤ, n ≠ 0 ∧ IsCoprime m n ∧ Relation m n W ∧
      m^2+7*n^2 < (R*S)^4 ∧ m^2 ≠ n^2 := by
  obtain ⟨u,v,w,z,huw,hvz,huz⟩ := split_quad (R^2-S^2) (8*R*S)
    (-(5*R^2+3*S^2)) (4*p) (sub_ne_zero.mpr hne) (by
      have := unit_sq R hr
      linarith only [this, sq_nonneg S]) (by linarith only [he])
  have hh : (u^2+7*v^2)*(w^2+7*z^2) =
      144*R^4 + 352*R^2*S^2 + 16*S^4 := by
    have h : (u^2+7*v^2)*(w^2+7*z^2) = (u*w-7*(v*z))^2 + 7*(u*z+v*w)^2 := by ring
    rw [h, huw, hvz, huz]
    ring
  have hbig' : (u^2+7*v^2)*(w^2+7*z^2) < (R*S)^4*(R*S)^4 := by
    have hr4 : 1 ≤ R^4 := by nlinarith only [unit_sq R hr]
    have hs4 : 1 ≤ S^4 := by nlinarith only [unit_sq S hs]
    have hq : 625 ≤ (R*S)^4 := by nlinarith only [hbig]
    have h₁ : R^4 ≤ (R*S)^4 := by
      rw [mul_pow]
      exact le_mul_of_one_le_right (by positivity) hs4
    have h₂ : S^4 ≤ (R*S)^4 := by
      rw [mul_pow]
      exact le_mul_of_one_le_left (by positivity) hr4
    have h₃ : R^2*S^2 ≤ (R*S)^4 := by nlinarith only [hbig]
    nlinarith only [hh,h₁,h₂,h₃,hq]
  have choose : ∃ a b : ℤ, b ≠ 0 ∧
      (R^2-S^2)*a^2 - 8*R*S*a*b - (5*R^2+3*S^2)*b^2 = 0 ∧
      a^2+7*b^2 < (R*S)^4 := by
    have hvz' : v*z ≠ 0 := hvz.symm ▸ sub_ne_zero.mpr hne
    rcases lt_or_ge (u^2+7*v^2) ((R*S)^4) with hl | hg
    · refine ⟨u,v,left_ne_zero_of_mul hvz',?_,hl⟩
      linear_combination -u^2*hvz + u*v*huz - v^2*huw
    · refine ⟨w,z,right_ne_zero_of_mul hvz',?_,?_⟩
      · linear_combination -w^2*hvz + w*z*huz - z^2*huw
      · by_contra! h
        exact (not_le.mpr hbig') (mul_le_mul hg h (by positivity) (by positivity))
  obtain ⟨a,b,hb,h,hlt⟩ := choose
  have ha : a ≠ 0 := by
    intro e
    rw [e] at h
    have hg : 0 < (5*R^2+3*S^2)*b^2 := by positivity
    linarith only [h,hg]
  have hne' : a^2 ≠ b^2 := by
    intro heq
    have hf : ((R^2+S^2)^2 - 4*R^2*S^2)*b^4 = 0 := by
      have h' : (R^2+S^2)*b^2 = -2*R*S*a*b := by rw [heq] at h; linarith only [h]
      have h'' : ((R^2+S^2)*b^2)^2 = (-2*R*S*a*b)^2 := congrArg (fun x : ℤ => x^2) h'
      simp only [mul_pow, heq] at h''
      linarith only [h'']
    have hp : 0 < (R^2-S^2)^2*b^4 :=
      mul_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr hne)) (by positivity)
    linarith only [hf,hp]
  obtain ⟨D,hD⟩ := rat_root ((((a:ℚ)^2-5*b^2)*R - 4*a*b*S)/S)
    ((a^2+7*b^2)^2-64*b^4) (by
      rw [div_pow, div_eq_iff (pow_ne_zero _ (by exact_mod_cast hs : (S:ℚ) ≠ 0))]
      have hi : ((a^2-5*b^2)*R-4*a*b*S)^2 = ((a^2+7*b^2)^2-64*b^4)*S^2 := by
        linear_combination (a^2-5*b^2)*h
      exact_mod_cast hi)
  obtain ⟨m,n,W,hn,hc,hW,hq,hh'⟩ := descend_scale a b D ha hb hD
  exact ⟨m,n,W,hn,hc,hW,lt_of_le_of_lt hq hlt,fun h => hne' (hh' h)⟩

private theorem no_three (p : ℤ) : p^2 ≠ 132 := by
  intro h
  rcases le_or_gt p (-12) with hl | hl
  · nlinarith
  rcases le_or_gt 12 p with hr | hr
  · nlinarith
  have h₁ : -11 ≤ p := by omega
  have h₂ : p ≤ 11 := by omega
  nlinarith

private theorem small_odd (x : ℤ) (ho : x%2 = 1) (hs : x^2 < 25) :
    x^2=1 ∨ x^2=9 := by
  have hl : -4 ≤ x := by by_contra! h; have : x ≤ -5 := (by omega); nlinarith
  have hr : x ≤ 4 := by by_contra! h; have : 5 ≤ x := (by omega); nlinarith
  interval_cases x <;> norm_num at *

private theorem odd_four (x : ℤ) (ho : x%2=1) :
    ∃ r : ℤ, x^2=1+8*r := by
  have hx : x = 2*(x/2)+1 := by omega
  let y := x/2
  have hh : y*(y+1)%2=0 := by
    rw [Int.mul_emod]
    have hy : y%2 = 0 ∨ y%2 = 1 := by omega
    rcases hy with h | h <;> have h' : (y+1)%2 = 1-y%2 := by omega
    all_goals rw [h',h]; norm_num
  refine ⟨(y*(y+1))/2,?_⟩
  have he : y*(y+1)=2*(y*(y+1)/2) := by omega
  change x = 2*y+1 at hx
  rw [hx]
  linear_combination 4*he

private theorem primitive_odd (x y : ℤ) (h : IsCoprime x y) :
    x%2=1 ∨ y%2=1 := by
  by_contra! hh
  obtain ⟨a,b,h⟩ := h
  have h₁ : x=2*(x/2) := by omega
  have h₂ : y=2*(y/2) := by omega
  have : 2*(a*(x/2)+b*(y/2))=1 := by
    linear_combination h - a*h₁ - b*h₂
  omega

private theorem odd_coprime (x : ℤ) (h : x%2 = 1) : IsCoprime 2 x := by
  exact ⟨-(x/2),1,by omega⟩

private theorem no_d3 (p R S d e : ℤ) (hR : R%2=1) (hS : S%2=1)
    (hd : (d=3 ∧ e= -5) ∨ (d=15 ∧ e= -1))
    (he : 4*p^2 = d*R^4 + 14*R^2*S^2 + e*S^4) : False := by
  obtain ⟨x,hx⟩ := odd_four R hR
  obtain ⟨y,hy⟩ := odd_four S hS
  rw [show R^4 = (R^2)^2 by ring, show S^4 = (S^2)^2 by ring, hx,hy] at he
  have hm : p^2%4 = 0 ∨ p^2%4 = 1 := by
    rw [sq,Int.mul_emod]
    have hl : 0 ≤ p%4 := by omega
    have hr : p%4 < 4 := by omega
    generalize p%4=t at *
    interval_cases t <;> decide
  rcases hd with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> ring_nf at he <;> omega

private theorem first_split (p q m d : ℤ)
    (hq : q ≠ 0) (hc : IsCoprime p q) (ho : q%2=1)
    (he : (d*m)^2 = p^4 - 7*p^2*q^2 + 16*q^4) :
    ∃ R S : ℤ, R*S=q ∧ IsCoprime R S ∧ R%2=1 ∧ S%2=1 ∧
      (4*p^2 = R^4+14*R^2*S^2-15*S^4 ∨ 4*p^2 = 5*R^4+14*R^2*S^2-3*S^4) := by
  obtain ⟨X,Y,h₁,_,h₂⟩ := roots (4*p^2-14*q^2) (4*(d*m)) (-15*q^4)
    (by linarith only [he])
  have hc' : IsCoprime (X+Y) q := by
    rw [h₁,show 4*p^2-14*q^2=(2:ℤ)^2*p^2+(-14*q)*q by ring]
    exact ((odd_coprime q ho).pow_left.mul_left hc.pow_left).add_mul_right_left _
  obtain ⟨R,S,i,j,rfl,hco,hi,hx,hy⟩ := split_fourth X Y q (-15) hq h₂ hc'
  have hR : R%2=1 := by
    by_contra h
    have hx : R=2*(R/2) := by omega
    have : R*S=2*((R/2)*S) := by linear_combination S*hx
    omega
  have hS : S%2=1 := by
    by_contra h
    have hx : S=2*(S/2) := by omega
    have : R*S=2*(R*(S/2)) := by linear_combination R*hx
    omega
  have cases (R S i j : ℤ) (hr : R%2=1) (hs : S%2=1)
      (hi : 0 < i) (hi' : i*j = -15) (h : 4*p^2=i*R^4+14*R^2*S^2+j*S^4) :
      4*p^2 = R^4+14*R^2*S^2-15*S^4 ∨ 4*p^2 = 5*R^4+14*R^2*S^2-3*S^4 := by
    have hdiv : i ∣ 15 := by exact ⟨-j, by linarith only [hi']⟩
    have hmax := Int.le_of_dvd (by decide : (0:ℤ) < 15) hdiv
    have hset : i=1 ∨ i=3 ∨ i=5 ∨ i=15 := by
      interval_cases i <;> first | decide | norm_num at hdiv
    rcases hset with rfl|rfl|rfl|rfl
    · have : j= -15 := by omega
      rw [this] at h
      left
      linarith only [h]
    · exact (no_d3 p R S 3 j hr hs (.inl ⟨rfl, by omega⟩) h).elim
    · have : j= -3 := by omega
      rw [this] at h
      right
      linarith only [h]
    · exact (no_d3 p R S 15 j hr hs (.inr ⟨rfl,by omega⟩) h).elim
  rw [hx,hy] at h₁
  by_cases h : 0 < i
  · exact ⟨R,S,rfl,hco,hR,hS,cases R S i j hR hS h hi (by linarith only [h₁])⟩
  · have hj : 0 < j := by by_contra! h'; linarith [mul_nonneg_of_nonpos_of_nonpos (not_lt.mp h) h']
    exact ⟨S,R,mul_comm _ _,hco.symm,hS,hR,cases S R j i hS hR hj
      (by rw [mul_comm,hi]) (by linarith only [h₁])⟩

private theorem no_two (r s m : ℤ) (hc : IsCoprime r s)
    (he : m^2 = 2*r^4-7*r^2*s^2+8*s^4) : False := by
  have sq3 (x : ℤ) : (x^2%3=0 ∧ x%3=0) ∨ x^2%3=1 := by
    rw [sq,Int.mul_emod]
    have hl : 0 ≤ x%3 := by omega
    have hr : x%3 < 3 := by omega
    generalize x%3=t at *
    interval_cases t <;> decide
  have sq9 : m^2%9 = 0 ∨ m^2%3 = 1 := by
    rcases sq3 m with h|h
    · left
      have e : m=3*(m/3) := by omega
      have : m^2=9*(m/3)^2 := by linear_combination (m+3*(m/3))*e
      omega
    · exact Or.inr h
  rw [show r^4=(r^2)^2 by ring,show s^4=(s^2)^2 by ring] at he
  rcases sq3 r with hr|hr <;> rcases sq3 s with hs|hs
  · obtain ⟨a,b,h⟩ := hc
    have h₁ : r=3*(r/3) := by omega
    have h₂ : s=3*(s/3) := by omega
    have : 3*(a*(r/3)+b*(s/3))=1 := by linear_combination h - a*h₁ - b*h₂
    omega
  · rw [show r^2=3*(r^2/3) by omega, show s^2=3*(s^2/3)+1 by omega] at he
    ring_nf at he
    omega
  · rw [show r^2=3*(r^2/3)+1 by omega, show s^2=3*(s^2/3) by omega] at he
    ring_nf at he
    omega
  · rw [show r^2=3*(r^2/3)+1 by omega, show s^2=3*(s^2/3)+1 by omega] at he
    ring_nf at he
    omega

private theorem second_split (m n W : ℤ) (hn : n ≠ 0) (hc : IsCoprime m n)
    (h : Relation m n W) :
    ∃ p q d : ℤ, p ≠ 0 ∧ q ≠ 0 ∧ IsCoprime p q ∧ q%2=1 ∧
      (d*m)^2 = p^4-7*p^2*q^2+16*q^4 ∧
      q^4 ≤ m^2+7*n^2 ∧ (p^2=4*q^2 → m^2=n^2) := by
  obtain ⟨X,Y,h₁,_,h₂⟩ := roots (m^2+7*n^2) W (16*n^4) (by unfold Relation at h; linarith)
  have hc' : IsCoprime (X+Y) n := by
    rw [h₁, show m^2+7*n^2 = m^2 + (7*n)*n by ring]
    exact hc.pow_left.add_mul_right_left _
  obtain ⟨r,s,i,j,hrs,hco,hi,hx,hy⟩ := split_fourth X Y n 16 hn h₂ hc'
  have pos : 0 < i ∧ 0 < j := by
    have hij : 0 < i*j := by omega
    rcases mul_pos_iff.mp hij with h|h
    · exact h
    · have hneg : i*r^4+j*s^4 ≤ 0 := add_nonpos
        (mul_nonpos_of_nonpos_of_nonneg h.1.le (by positivity))
        (mul_nonpos_of_nonpos_of_nonneg h.2.le (by positivity))
      rw [hx,hy] at h₁
      linarith only [h₁, hneg, sq_nonneg m, sq_pos_of_ne_zero hn]
  have hh (r s i j : ℤ) (hn : r*s ≠ 0) (hco : IsCoprime r s) (ho : s%2=1)
      (hi : 0 < i) (hj : 0 < j) (hij : i*j=16)
      (he : i*r^4+j*s^4=m^2+7*n^2) (hn' : r*s=n) :
      ∃ p q d : ℤ, p ≠ 0 ∧ q ≠ 0 ∧ IsCoprime p q ∧ q%2=1 ∧
        (d*m)^2 = p^4-7*p^2*q^2+16*q^4 ∧
        q^4 ≤ m^2+7*n^2 ∧ (p^2=4*q^2 → m^2=n^2) := by
    have hdiv : i ∣ 16 := ⟨j,hij.symm⟩
    have hmax := Int.le_of_dvd (by decide : (0:ℤ) < 16) hdiv
    have hset : i=1 ∨ i=2 ∨ i=4 ∨ i=8 ∨ i=16 := by
      interval_cases i <;> first | decide | norm_num at hdiv
    have hi' : ∃ d : ℤ, d ≠ 0 ∧ d^2=i ∧ IsCoprime d s := by
      have h₂ := odd_coprime s ho
      rw [← hn'] at he
      rcases hset with rfl|rfl|rfl|rfl|rfl
      · exact ⟨1, by decide, by decide, isCoprime_one_left⟩
      · have : j = 8 := by omega
        rw [this] at he
        exact (no_two r s m hco (by linarith only [he])).elim
      · exact ⟨2, by decide, by decide, h₂⟩
      · have : j = 2 := by omega
        rw [this] at he
        exact (no_two s r m hco.symm (by linarith only [he])).elim
      · exact ⟨2^2, by decide, by decide, h₂.pow_left⟩
    obtain ⟨d,hd,hi',hc'⟩ := hi'
    refine ⟨d*r,s,d,mul_ne_zero hd (left_ne_zero_of_mul hn),right_ne_zero_of_mul hn,
      hc'.mul_left hco,ho,?_,?_,?_⟩
    · rw [← hn'] at he
      rw [← hi'] at he hij
      linear_combination -d^2*he + s^4*hij
    · have : s^4 ≤ j*s^4 := le_mul_of_one_le_left (by positivity) (by omega)
      linarith only [this, he, show 0 ≤ i*r^4 by positivity]
    · intro hsq
      have hf : (i*r^2 - 4*s^2)^2 = 0 := by rw [mul_pow, hi'] at hsq; rw [hsq]; ring
      have hg : i*(m^2-n^2)=0 := by
        rw [← hn'] at he ⊢
        linear_combination hf - i*he + s^4*hij
      exact sub_eq_zero.mp ((mul_eq_zero.mp hg).resolve_left hi.ne')
  have hnrs : r*s ≠ 0 := by rwa [hrs]
  rw [hx,hy] at h₁
  rcases primitive_odd r s hco with h|h
  · exact hh s r j i (by rw [mul_comm]; exact hnrs) hco.symm h pos.2 pos.1
      (by rw [mul_comm,hi]) (by rw [add_comm,h₁]) ((mul_comm _ _).trans hrs)
  · exact hh r s i j hnrs hco h pos.1 pos.2 hi h₁ hrs

private theorem next_pair (m n W : ℤ) (hn : n ≠ 0) (hc : IsCoprime m n)
    (h : Relation m n W) (hne : m^2 ≠ n^2) :
    ∃ a b D : ℤ, b ≠ 0 ∧ IsCoprime a b ∧ Relation a b D ∧
      a^2+7*b^2 < m^2+7*n^2 ∧ a^2 ≠ b^2 := by
  obtain ⟨p,q,d,hp,hq,hco,ho,he,hlt,himp⟩ := second_split m n W hn hc h
  obtain ⟨R,S,rfl,hRS,hR,hS,hcase⟩ := first_split p q m d hq hco ho he
  have hr := left_ne_zero_of_mul hq
  have hs := right_ne_zero_of_mul hq
  have hR' : R^2 ≤ R^2*S^2 := le_mul_of_one_le_right (sq_nonneg _) (unit_sq S hs)
  have hS' : S^2 ≤ R^2*S^2 := le_mul_of_one_le_left (sq_nonneg _) (unit_sq R hr)
  have hne' : R^2 ≠ S^2 := by
    intro he
    rcases hcase with h|h
    · rw [show R^4=(R^2)^2 by ring,he] at h
      linarith only [h,sq_pos_of_ne_zero hp]
    · apply hne
      apply himp
      rw [show R^4=(R^2)^2 by ring,he] at h
      rw [mul_pow,he]
      linarith only [h]
  rcases hcase with h₁|h₅
  · have hbig : 9 ≤ R^2*S^2 := by
      by_contra! h
      have hl := small_odd R hR (by omega)
      have hr := small_odd S hS (by omega)
      omega
    refine ⟨R,S,2*p,hs,hRS,?_,lt_of_lt_of_le ?_ hlt,hne'⟩
    · unfold Relation
      linarith only [h₁]
    · nlinarith only [hbig,hR',hS']
  · have hbig : 25 ≤ R^2*S^2 := by
      by_contra! h
      rw [show R^4=(R^2)^2 by ring, show S^4=(S^2)^2 by ring] at h₅
      rcases small_odd R hR (by omega) with h₁ | h₁ <;>
        rcases small_odd S hS (by omega) with h₂ | h₂ <;> rw [h₁,h₂] at h₅
      · exact hne' (h₁.trans h₂.symm)
      · linarith only [h₅, sq_nonneg p]
      · exact no_three p (by linarith only [h₅])
      · exact hne' (h₁.trans h₂.symm)
    obtain ⟨a,b,D,hb,hc',hD,hlt',hne''⟩ := next_five R S p hr hs hne' hbig h₅
    exact ⟨a,b,D,hb,hc',hD,lt_of_lt_of_le hlt' hlt,hne''⟩

/-- Descent on a positive integral height, without using finite generation. -/
theorem quartic (m n W : ℤ) (hn : n ≠ 0) (hc : IsCoprime m n)
    (h : Relation m n W) : m^2 = n^2 := by
  by_contra he
  obtain ⟨a,b,D,hb,hc',hD,hlt,hne⟩ := next_pair m n W hn hc h he
  exact hne (quartic a b D hb hc' hD)
termination_by (m^2+7*n^2).toNat
decreasing_by
  have := sq_nonneg a
  have := sq_nonneg b
  omega

end FW.Ezero

namespace FW

/-- The only affine rational abscissas on E₀ are 0 and 4. -/
theorem E0_points (x y : ℚ) (h : y^2 = x*(x^2-7*x+16)) : x=0 ∨ x=4 := by
  by_cases hx : x = 0
  · exact Or.inl hx
  right
  have hp : 0 < x^2-7*x+16 := by nlinarith only [sq_nonneg (2*x-7)]
  have hy : y ≠ 0 := by
    intro e
    rw [e] at h
    exact (mul_ne_zero hx hp.ne') (by linarith only [h])
  obtain ⟨m,n,_,hn,hc,hm⟩ := Descent.rat_pair (y/x) (div_ne_zero hy hx)
  rw [div_mul_eq_mul_div, eq_div_iff hx] at hm
  have hn' : (n:ℚ) ≠ 0 := by exact_mod_cast hn
  have hs : ((m:ℚ)^2+7*n^2)*x = (x^2+16)*n^2 := by
    apply mul_right_cancel₀ hx
    linear_combination ((m:ℚ)*x+y*n)*hm + (n:ℚ)^2*h
  obtain ⟨W,hW⟩ := Descent.rat_root (2*x*n^2-((m:ℚ)^2+7*n^2))
    ((m^2+7*n^2)^2-64*n^4) (by
      push_cast
      linear_combination -4*(n:ℚ)^2*hs)
  have ht : (m:ℚ)^2 = (n:ℚ)^2 := by exact_mod_cast Ezero.quartic m n W hn hc hW
  rw [ht] at hs
  have hz : (x-4)^2 * (n:ℚ)^2 = 0 := by linarith only [hs]
  have he := (mul_eq_zero.mp hz).resolve_right (pow_ne_zero _ hn')
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp he)

end FW
