import Proofs.Descent

/-!
An elementary descent on W² = m⁴ + 22 m² n² + 25 n⁴.
First select a square among the four possible lifts on the curve
y² = x(x-3)(x-8), allowing torsion translations. The reverse map
gives a new solution with smaller |W| above an explicit threshold.
No elliptic-curve rank or torsion theorem is used.
-/

noncomputable section
namespace FW
namespace Descent

private theorem small_square_class (d e : ℤ) (hd : 0 < d) (he : d*e=24) :
    IsSquare d ∨ IsSquare (2*d) ∨ IsSquare (3*d) ∨ IsSquare (6*d) := by
  have hu := Int.le_of_dvd (show (0:ℤ)<24 by decide) (show d∣24 from ⟨e,he.symm⟩)
  have hh : d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 6 ∨ d = 8 ∨ d = 12 ∨ d = 24 := by
    interval_cases d <;> omega
  rcases hh with h|h|h|h|h|h|h|h <;> subst d
  · exact .inl ⟨1,rfl⟩
  · exact .inr (.inl ⟨2,rfl⟩)
  · exact .inr (.inr (.inl ⟨3,rfl⟩))
  · exact .inl ⟨2,rfl⟩
  · exact .inr (.inr (.inr ⟨6,rfl⟩))
  · exact .inr (.inl ⟨4,rfl⟩)
  · exact .inr (.inr (.inl ⟨6,rfl⟩))
  · exact .inr (.inr (.inr ⟨12,rfl⟩))

private theorem choose_square (m n X Y Z V : ℤ) (hn : n ≠ 0) (hc : IsCoprime m n)
    (hxy : X+Y=m^2+11*n^2) (hprod : X*Y=24*n^4)
    (hz : Z+V=11*m^2+25*n^2) (hdis : Z-V=5*(X-Y)) (hp : 0<X) :
    IsSquare X ∨ IsSquare Y ∨ IsSquare Z ∨ IsSquare V := by
  have hcop : IsCoprime (X+Y) n := by
    rw [hxy, show 11*n^2=11*n*n by ring]
    exact hc.pow_left.add_mul_right_left _
  obtain ⟨r,s,d,e,hrs,_,hde,hx,_⟩ := split_fourth X Y n 24 hn hprod hcop
  have hdp : 0 < d := by
    rw [hx] at hp
    exact pos_of_mul_pos_left hp (by positivity)
  have hr : IsSquare (r^4) := ⟨r^2, by ring⟩
  have lift (a : ℤ) (ha : IsSquare (a*d)) : IsSquare (a*X) := by
    rw [hx, ← mul_assoc]
    exact ha.mul hr
  rcases small_square_class d e hdp hde with h|h|h|h
  · exact .inl (hx.symm ▸ h.mul hr)
  · right; right; left
    apply IsSquare.of_mul_right (by positivity : 2*X ≠ 0) _ (lift 2 h)
    refine ⟨4*(X-3*n^2), ?_⟩
    linear_combination X*hz + X*hdis - 11*X*hxy + 6*hprod
  · right; right; right
    apply IsSquare.of_mul_right (by positivity : 3*X ≠ 0) _ (lift 3 h)
    refine ⟨3*(X-8*n^2), ?_⟩
    apply mul_left_cancel₀ (show (2:ℤ)≠0 by decide)
    linear_combination 3*X*hz - 3*X*hdis - 33*X*hxy + 48*hprod
  · right; left
    apply IsSquare.of_mul_right (by positivity : 6*X ≠ 0) _ (lift 6 h)
    exact ⟨12*n^2, by linear_combination 6*hprod⟩

private theorem sq3 (x : ℤ) : (x^2%3=0 ∧ x%3=0) ∨ x^2%3=1 := by
  have h : x^2%3=(x%3)^2%3 := by rw [sq, Int.mul_emod, sq]
  rw [h]
  have hn := Int.emod_nonneg x (show (3:ℤ) ≠ 0 by decide)
  have ht := Int.emod_lt_of_pos x (show (0:ℤ) < 3 by decide)
  generalize x%3=r at *
  interval_cases r <;> decide

private theorem sq16 (x : ℤ) :
    (x^2%16=0 ∧ x%4=0) ∨ (x^2%16=4 ∧ x%4=2) ∨ x^2%16=1 ∨ x^2%16=9 := by
  have h : x^2%16=(x%16)^2%16 := by rw [sq, Int.mul_emod, sq]
  have h' : x%4=(x%16)%4 := by omega
  rw [h,h']
  have hn := Int.emod_nonneg x (show (16:ℤ) ≠ 0 by decide)
  have ht := Int.emod_lt_of_pos x (show (0:ℤ) < 16 by decide)
  generalize x%16=r at *
  interval_cases r <;> decide

private theorem local_classes (r s d e L : ℤ) (hc : IsCoprime r s) (hde : d*e=25)
    (he : L^2 = d*r^4 + 22*r^2*s^2 + e*s^4) :
    (d=1 ∧ e=25) ∨ (d=25 ∧ e=1) := by
  have hd : d ∣ (25:ℤ) := ⟨e,hde.symm⟩
  have hu := Int.le_of_dvd (show (0:ℤ)<25 by decide) hd
  have hl := Int.le_of_dvd (show (0:ℤ)<25 by decide) (neg_dvd.mpr hd)
  have hc' (p : ℤ) (hp : 1 < p) (hr : r%p=0) (hs : s%p=0) : False := by
    obtain ⟨a,b,h⟩ := hc
    have h1 : p ∣ 1 := h ▸ dvd_add (dvd_mul_of_dvd_right (Int.dvd_of_emod_eq_zero hr) a)
      (dvd_mul_of_dvd_right (Int.dvd_of_emod_eq_zero hs) b)
    exact hp.not_ge (Int.le_of_dvd (by decide) h1)
  have hcases : d= -25 ∨ d= -5 ∨ d= -1 ∨ d=1 ∨ d=5 ∨ d=25 := by
    have hll : -25 ≤ d := by omega
    interval_cases d <;> omega
  have bad3 (h : 3 ∣ L^2 + (r^2+s^2)^2) : False := by
    have ha := sq3 r
    have hb := sq3 s
    have hL := sq3 L
    have ht := sq3 (r^2+s^2)
    apply hc' 3 (by decide) <;> omega
  rcases hcases with h|h|h|h|h|h <;> subst d
  · have he' : e= -1 := by omega
    subst e
    exfalso
    apply bad3
    exact ⟨-8*r^4+8*r^2*s^2, by linear_combination he⟩
  · have he' : e= -5 := by omega
    subst e
    exfalso
    have hx : L^2 + 5*(r^2+s^2)^2 = 32*(r^2*s^2) := by linear_combination he
    have ha := sq16 r
    have hb := sq16 s
    have hL := sq16 L
    have ht := sq16 (r^2+s^2)
    have hz : (r^2+s^2)%4=0 := by omega
    apply hc' 2 (by decide) <;> omega
  · have he' : e= -25 := by omega
    subst e
    exfalso
    apply bad3
    exact ⟨-8*s^4+8*r^2*s^2, by linear_combination he⟩
  · omega
  · have he' : e=5 := by omega
    subst e
    exfalso
    apply bad3
    exact ⟨2*r^4+8*r^2*s^2+2*s^4, by linear_combination he⟩
  · omega

private theorem positive_pair (X Y : ℤ) (hs : 0<X+Y) (hp : 0<X*Y) :
    0<X ∧ 0<Y := by
  rcases mul_pos_iff.mp hp with h|h
  · exact h
  · linarith [h.1,h.2]

private theorem lift_square (m n W : ℤ) (hm : m ≠ 0) (hn : n ≠ 0)
    (hc : IsCoprime m n) (he : W^2 = m^4 + 22*m^2*n^2 + 25*n^4) :
    ∃ L A B : ℤ, B ≠ 0 ∧ L ≠ 0 ∧ L^2 ≤ 11*|W| ∧
      L^4 - (A^2+11*B^2)*L^2 + 24*B^4 = 0 := by
  obtain ⟨X,Y,hxy,hdis,hprod⟩ := roots (m^2+11*n^2) W (24*n^4) (by linear_combination he)
  obtain ⟨Z,V,hz,hdis',hp'⟩ := roots (11*m^2+25*n^2) (5*W) (24*m^4)
    (by linear_combination 25*he)
  have hpos := positive_pair X Y (by rw [hxy]; positivity) (by rw [hprod]; positivity)
  have hpos' := positive_pair Z V (by rw [hz]; positivity) (by rw [hp']; positivity)
  have hlow : m^2+5*n^2 ≤ |W| := by
    apply le_of_sq_le_sq _ (abs_nonneg _)
    rw [sq_abs, he]
    nlinarith only [mul_nonneg (sq_nonneg m) (sq_nonneg n)]
  have lift (U T A B : ℤ) (hp : 0<U) (hb : B ≠ 0) (hu : U ≤ 11*|W|)
      (hs : U+T = A^2+11*B^2) (hmul : U*T=24*B^4) (h : IsSquare U) :
      ∃ L A B : ℤ, B ≠ 0 ∧ L ≠ 0 ∧ L^2 ≤ 11*|W| ∧
        L^4 - (A^2+11*B^2)*L^2 + 24*B^4 = 0 := by
    obtain ⟨L,hL⟩ := (isSquare_iff_exists_sq _).mp h
    subst U
    exact ⟨L,A,B,hb,fun h₀ => by simp [h₀] at hp,hu,by linear_combination L^2*hs - hmul⟩
  rcases choose_square m n X Y Z V hn hc hxy hprod hz
      (by rw [hdis,hdis']) hpos.1 with h|h|h|h
  · exact lift X Y m n hpos.1 hn (by linarith [hpos.2,sq_nonneg n]) hxy hprod h
  · exact lift Y X m n hpos.2 hn (by linarith [hpos.1,sq_nonneg n])
      (by rw [add_comm,hxy]) (by rw [mul_comm,hprod]) h
  · exact lift Z V (5*n) m hpos'.1 hm (by linarith [hpos'.2,sq_nonneg n])
      (by linarith only [hz]) hp' h
  · exact lift V Z (5*n) m hpos'.2 hm (by linarith [hpos'.1,sq_nonneg n])
      (by linarith only [hz]) (by rw [mul_comm,hp']) h

private theorem lift_back (L A B : ℤ) (hb : B ≠ 0) (hl : L ≠ 0)
    (he : L^4 - (A^2+11*B^2)*L^2 + 24*B^4 = 0) :
    ∃ r s p : ℤ, r ≠ 0 ∧ s ≠ 0 ∧ IsCoprime r s ∧ p^2 ≤ 4*L^2 ∧
      p^2 = r^4 + 22*r^2*s^2 + 25*s^4 := by
  have hB : (B:ℚ) ≠ 0 := by exact_mod_cast hb
  have hL : (L:ℚ) ≠ 0 := by exact_mod_cast hl
  obtain ⟨p,q,hp,hq,hc,hpq⟩ := rat_pair (2*(L:ℚ)/B) (by positivity)
  have hpq' : p*B=2*L*q := by
    rw [div_mul_eq_mul_div, eq_div_iff hB] at hpq
    exact_mod_cast hpq
  have hpp : p^2 ≤ 4*L^2 := by
    have hd : p ∣ 2*L := hc.dvd_of_dvd_mul_right ⟨B,hpq'.symm⟩
    have hz : 0 < (2*L)^2 := sq_pos_of_ne_zero (by positivity)
    have hle := Int.le_of_dvd hz (pow_dvd_pow_of_dvd hd 2)
    linarith only [hle]
  have hi : ((4*q^2*L*A:ℤ):ℚ)^2 =
      (((p^2-22*q^2)^2-4*(25*q^4):ℤ):ℚ)*(B:ℚ)^4 := by
    have hg : (4*q^2*L*A)^2 = ((p^2-22*q^2)^2-4*(25*q^4))*B^4 := by
      linear_combination
        -(p*B+2*L*q)*(p^2*B^2+4*L^2*q^2-44*q^2*B^2)*hpq' - 16*q^4*he
    exact_mod_cast hg
  obtain ⟨W,hW⟩ := rat_root (((4*q^2*L*A:ℤ):ℚ)/(B:ℚ)^2)
    ((p^2-22*q^2)^2-4*(25*q^4)) (by rw [div_pow, div_eq_iff (by positivity), hi]; ring)
  obtain ⟨X,Y,hxy,_,hprod⟩ := roots (p^2-22*q^2) W (25*q^4) hW
  have hx : IsCoprime (X+Y) q := by
    rw [hxy, show p^2-22*q^2 = p^2 + (-22*q)*q by ring]
    exact hc.pow_left.add_mul_right_left _
  obtain ⟨r,s,d,e,hrs,hrsc,hde,h₁,h₂⟩ := split_fourth X Y q 25 hq hprod hx
  have hrs₀ : r*s ≠ 0 := by rwa [hrs]
  have hr := left_ne_zero_of_mul hrs₀
  have hs := right_ne_zero_of_mul hrs₀
  have hrel : p^2=d*r^4 + 22*r^2*s^2 + e*s^4 := by
    rw [h₁,h₂,← hrs] at hxy
    linarith only [hxy]
  rcases local_classes r s d e p hrsc hde hrel with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact ⟨r,s,p,hr,hs,hrsc,hpp,by linarith only [hrel]⟩
  · exact ⟨s,r,p,hs,hr,hrsc.symm,hpp,by linarith only [hrel]⟩

private theorem tiny (m n W : ℤ) (hm : m ≠ 0) (hn : n ≠ 0)
    (h : m^2+5*n^2 ≤ 44) (he : W^2 = m^4 + 22*m^2*n^2 + 25*n^4) : False := by
  have ha : 1 ≤ |m| := by have := abs_pos.mpr hm; omega
  have hb : 1 ≤ |n| := by have := abs_pos.mpr hn; omega
  have hma : |m| ≤ 6 := by
    by_contra! hz
    have h₀ : 7 ≤ |m| := by omega
    nlinarith only [ha,hb,h₀,h,sq_abs m,sq_abs n]
  have hnb : |n| ≤ 2 := by
    by_contra! hz
    have h₀ : 3 ≤ |n| := by omega
    nlinarith only [h₀,h,sq_abs n,sq_nonneg m]
  have hgap : ∃ t : ℤ, 0 ≤ t ∧ t^2 < W^2 ∧ W^2 < (t+1)^2 := by
    rw [he, show m^4=(m^2)^2 by ring, show n^4=(n^2)^2 by ring, ← sq_abs m, ← sq_abs n]
    generalize |m|=M, |n|=N at *
    interval_cases M <;> interval_cases N
    · exact ⟨6,by decide⟩
    · exact ⟨22,by decide⟩
    · exact ⟨11,by decide⟩
    · exact ⟨27,by decide⟩
    · exact ⟨17,by decide⟩
    · exact ⟨35,by decide⟩
    · exact ⟨25,by decide⟩
    · exact ⟨45,by decide⟩
    · exact ⟨34,by decide⟩
    · exact ⟨56,by decide⟩
    · exact ⟨45,by decide⟩
    · exact ⟨69,by decide⟩
  obtain ⟨t,ht,hl,hu⟩ := hgap
  rcases le_or_gt |W| t with h|h
  · nlinarith only [h,hl,abs_nonneg W,sq_abs W]
  · have h' : t+1 ≤ |W| := by omega
    nlinarith only [h',hu,ht,sq_abs W]

theorem no_integral_solution (m n W : ℤ) (hm : m ≠ 0) (hn : n ≠ 0)
    (hc : IsCoprime m n) (he : W^2 = m^4 + 22*m^2*n^2 + 25*n^4) : False := by
  by_cases h : |W| ≤ 44
  · apply tiny m n W hm hn _ he
    apply le_trans _ h
    apply le_of_sq_le_sq _ (abs_nonneg _)
    rw [sq_abs, he]
    nlinarith only [mul_nonneg (sq_nonneg m) (sq_nonneg n)]
  obtain ⟨L,A,B,hb,hl,hle,hpoly⟩ := lift_square m n W hm hn hc he
  obtain ⟨r,s,p,hr,hs,hrs,hp,hnew⟩ := lift_back L A B hb hl hpoly
  have hlt : p^2 < W^2 := by
    have hpos : 44 < |W| := by omega
    nlinarith only [hp,hle,hpos,sq_abs W]
  have hsmall : p.natAbs < W.natAbs := by
    rw [← Int.natAbs_sq, ← Int.natAbs_sq W] at hlt
    have h₁ : (p.natAbs:ℤ)<(W.natAbs:ℤ) := by
      apply lt_of_not_ge
      intro h'
      nlinarith only [h', hlt, Int.natCast_nonneg W.natAbs, Int.natCast_nonneg p.natAbs]
    exact_mod_cast h₁
  exact no_integral_solution r s p hr hs hrs hnew
termination_by W.natAbs
decreasing_by exact hsmall

end Descent

theorem quartic_E1 (u W : ℚ) (h : W^2 = 1+22*u^2+25*u^4) : u=0 := by
  by_contra hu
  obtain ⟨n,m,hn,hm,hc,hp⟩ := Descent.rat_pair u hu
  obtain ⟨Z,hz⟩ := Descent.rat_root (W*(m:ℚ)^2) (m^4+22*m^2*n^2+25*n^4) (by
    push_cast
    rw [hp]
    linear_combination (m:ℚ)^4*h)
  exact Descent.no_integral_solution m n Z hm hn hc.symm hz

end FW

