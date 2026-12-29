import Proofs.Geometry

/-!
Choose the first axis coordinate parallel to (-q,p) and the second
parallel to (p,q). The midpoint and difference of a moved pair are
rational even when the originally supplied axis data are real.
-/

noncomputable section
namespace FW

section Coordinates
variable {K : Type*} [Field K]

def cartesian (a c p q : K) (Y : K × K) : K × K :=
  (a - q * Y.1 + p * Y.2, c + p * Y.1 + q * Y.2)

def coords (a c p q : K) (X : K × K) : K × K :=
  ((-q * (X.1-a) + p * (X.2-c)) / (p^2 + q^2),
   (p * (X.1-a) + q * (X.2-c)) / (p^2 + q^2))

theorem cartesian_coords (a c p q : K) (hn : p^2 + q^2 ≠ 0) (X : K × K) :
    cartesian a c p q (coords a c p q X) = X := by
  apply Prod.ext <;> simp only [cartesian, coords] <;> field_simp <;> ring

theorem coords_cartesian (a c p q : K) (hn : p^2 + q^2 ≠ 0) (Y : K × K) :
    coords a c p q (cartesian a c p q Y) = Y := by
  apply Prod.ext <;> simp only [cartesian, coords] <;> field_simp <;> ring

end Coordinates

theorem cartesian_dist (a c p q : ℝ) (X Y : Plane) :
    ed (cartesian a c p q X) (cartesian a c p q Y) =
      Real.sqrt (p^2 + q^2) * ed X Y := by
  unfold ed
  rw [← Real.sqrt_mul (by positivity : 0 ≤ p^2 + q^2)]
  congr 1
  simp only [cartesian]
  ring

theorem coords_cast (a c p q : ℚ) (P : Sites) (i : Fin 5) :
    pt (fun j => coords a c p q (P j)) i =
      coords (a : ℝ) c p q (pt P i) := by
  simp [pt, coords]

theorem cartesian_loss (a c p q : ℚ) (hn : (p:ℝ)^2 + (q:ℝ)^2 ≠ 0)
    (P : Sites) (Y : Plane) :
    loss P (cartesian (a:ℝ) c p q Y) =
      Real.sqrt ((p:ℝ)^2 + (q:ℝ)^2) * loss (fun j => coords a c p q (P j)) Y := by
  unfold loss
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [coords_cast, ← cartesian_dist, cartesian_coords _ _ _ _ hn]

private theorem moved_pair (P : Sites) (h : Spans P) (A : Plane)
    (u v d : ℝ) (hn : 0 < u^2 + v^2) (ha : u*A.1 + v*A.2 = d)
    (σ : Equiv.Perm (Fin 5))
    (hs : ∀ i, Mirrors u v d (pt P i) (pt P (σ i))) :
    ∃ i, pt P i ≠ pt P (σ i) := by
  let B : Plane := (A.1-v,A.2+u)
  have hne : A ≠ B := by
    intro he
    have hv : v = 0 := by
      have hh : A.1 = A.1-v := congrArg Prod.fst he
      linarith
    have hu : u = 0 := by
      have hh : A.2 = A.2+u := congrArg Prod.snd he
      linarith
    simp [hu, hv] at hn
  obtain ⟨i,hi⟩ := h A B hne
  refine ⟨i, fun he => hi ?_⟩
  have hm := (hs i).2
  rw [← he] at hm
  simp only [cross, B]
  linarith only [ha, hm]

private theorem scaled_normal {p q u v : ℝ}
    (hn : 0 < u^2 + v^2) (he : v*p = u*q) :
    ∃ r : ℝ, p = r*u ∧ q = r*v := by
  refine ⟨(p*u+q*v)/(u^2+v^2), ?_, ?_⟩
  · field_simp
    linarith only [congrArg (fun x => x*v) he]
  · field_simp
    linarith only [congrArg (fun x => x*u) he]

private theorem coords_mirror {u v d a c p q r : ℝ} {X Y : Plane}
    (hm : u*a + v*c = d) (hp : p = r*u) (hq : q = r*v)
    (he : Mirrors u v d X Y) :
    coords a c p q Y = ((coords a c p q X).1, -(coords a c p q X).2) := by
  subst p q
  apply Prod.ext
  · simp only [coords]
    congr 1
    linarith only [congrArg (fun z => r*z) he.1]
  · simp only [coords, ← neg_div]
    congr 1
    linarith only [congrArg (fun z => r*z) he.2, congrArg (fun z => r*z) hm]

theorem normalize_sites (P : Sites) (h : Valid P) (A : Plane) (ha : Best P A) :
    ∃ (Q : Sites) (t : ℝ) (a b c d : ℚ), Function.Injective Q ∧
      (∀ i, ∃ j, Q j = ((Q i).1, -(Q i).2)) ∧ (∃ i, (Q i).2 ≠ 0) ∧
      Best Q (t,0) ∧ A = ((a : ℝ)+b*t, (c : ℝ)+d*t) ∧ (b ≠ 0 ∨ d ≠ 0) := by
  obtain ⟨u,v,d,hn,σ,hs⟩ := h.2.2
  have hA := on_axis P h A ha u v d hn σ hs
  obtain ⟨i, hi⟩ := moved_pair P h.2.1 A u v d hn hA σ hs
  let a := ((P i).1 + (P (σ i)).1) / 2
  let c := ((P i).2 + (P (σ i)).2) / 2
  let p := (P (σ i)).1 - (P i).1
  let q := (P (σ i)).2 - (P i).2
  let Q : Sites := fun j => coords a c p q (P j)
  have hmid : u*(a:ℝ) + v*(c:ℝ) = d := by
    simp only [a,c,Rat.cast_div,Rat.cast_add,Rat.cast_ofNat]
    have h' := (hs i).2
    simp only [pt] at h'
    linarith only [h']
  have hpar : v*(p:ℝ) = u*(q:ℝ) := by
    simpa only [p,q,pt,Rat.cast_sub] using (hs i).1
  obtain ⟨r,hp,hq⟩ := scaled_normal hn hpar
  have hpq : -q ≠ 0 ∨ p ≠ 0 := by
    by_contra! hz
    apply hi
    have hq' := neg_eq_zero.mp hz.1
    have hx := sub_eq_zero.mp hz.2
    have hy := sub_eq_zero.mp hq'
    exact Prod.ext (congrArg Rat.cast hx.symm) (congrArg Rat.cast hy.symm)
  have hnorm : 0 < p^2 + q^2 := by
    rcases hpq with hq' | hp'
    · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero (neg_ne_zero.mp hq'))
    · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hp') (sq_nonneg _)
  have hreal : 0 < (p:ℝ)^2 + (q:ℝ)^2 := by exact_mod_cast hnorm
  have hinj : Function.Injective Q := by
    intro j k hjk
    apply h.1
    have he := congrArg (cartesian a c p q) hjk
    simpa only [Q, cartesian_coords _ _ _ _ hnorm.ne'] using he
  have hσ (j : Fin 5) : Q (σ j) = ((Q j).1, -(Q j).2) := by
    have hr := coords_mirror hmid hp hq (hs j)
    rw [← coords_cast, ← coords_cast] at hr
    apply Prod.ext
    · have h1 : ((Q (σ j)).1 : ℝ) = (Q j).1 := congrArg Prod.fst hr
      exact_mod_cast h1
    · have h2 : ((Q (σ j)).2 : ℝ) = -((Q j).2 : ℝ) := congrArg Prod.snd hr
      exact_mod_cast h2
  let t := (coords (a:ℝ) c p q A).1
  have hx : coords (a:ℝ) c p q A = (t,0) := by
    refine Prod.ext rfl ?_
    simp only [coords, hp, hq]
    apply div_eq_zero_iff.mpr
    left
    linarith only [congrArg (fun z => r*z) hA, congrArg (fun z => r*z) hmid]
  have hback : cartesian (a:ℝ) c p q (t,0) = A := by
    rw [← hx, cartesian_coords _ _ _ _ hreal.ne']
  refine ⟨Q, t, a, -q, c, p, hinj, fun j => ⟨σ j, hσ j⟩, ⟨i,?_⟩, ?_, ?_, hpq⟩
  · intro hz
    have he : Q (σ i) = Q i := by
      rw [hσ i]
      exact Prod.ext rfl (by simp [hz])
    exact hi (congrArg (pt P) (hinj he).symm)
  · intro Y
    apply le_of_mul_le_mul_left _ (Real.sqrt_pos.mpr hreal)
    dsimp only [Q]
    rw [← cartesian_loss _ _ _ _ hreal.ne', ← cartesian_loss _ _ _ _ hreal.ne', hback]
    exact ha _
  · simpa only [cartesian, mul_zero, add_zero, Rat.cast_neg, neg_mul, sub_eq_add_neg]
      using hback.symm

end FW

