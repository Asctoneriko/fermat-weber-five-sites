import Definitions
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.Algebra.CharP.Algebra

/-!
# An odd-degree obstruction
Adding the two circle equations gives a single anisotropic quadratic form.
We prove the relevant odd-degree descent directly over the polynomial ring.
-/
noncomputable section
namespace FW
open Polynomial
set_option maxHeartbeats 1200000

private theorem sq_residue (x : ℤ) :
    (x ^ 2 % 16 = 0 ∨ x ^ 2 % 16 = 4) ∧ x % 2 = 0 ∨
    x ^ 2 % 16 = 1 ∨ x ^ 2 % 16 = 9 := by
  have h : x ^ 2 % 16 = (x % 16) ^ 2 % 16 := by rw [sq, Int.mul_emod, sq]
  have h' : x % 2 = (x % 16) % 2 := by omega
  rw [h, h']
  have h₁ := Int.emod_nonneg x (by decide : (16 : ℤ) ≠ 0)
  have h₂ := Int.emod_lt_of_pos x (by decide : (0 : ℤ) < 16)
  generalize x % 16 = r at *
  interval_cases r <;> decide

private theorem even_coords (a b c d : ℤ)
    (he : a^2 + b^2 + 2 * c^2 - 30 * d^2 = 0) :
    a % 2 = 0 ∧ b % 2 = 0 ∧ c % 2 = 0 ∧ d % 2 = 0 := by
  have h := sq_residue a
  have h' := sq_residue b
  have g := sq_residue c
  have g' := sq_residue d
  omega

private theorem anisotropic_int (a b c d : ℤ)
    (he : a^2 + b^2 + 2 * c^2 - 30 * d^2 = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 := by
  by_cases hd : d = 0
  · rw [hd] at he
    refine ⟨?_, ?_, ?_, hd⟩ <;> nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg c]
  have ⟨ha,hb,hc,hd'⟩ := even_coords a b c d he
  have h₁ : 2 * (a/2) = a := by omega
  have h₂ : 2 * (b/2) = b := by omega
  have h₃ : 2 * (c/2) = c := by omega
  have h₄ : 2 * (d/2) = d := by omega
  have he' : (a/2)^2 + (b/2)^2 + 2 * (c/2)^2 - 30 * (d/2)^2 = 0 := by
    rw [← h₁, ← h₂, ← h₃, ← h₄] at he
    linarith
  have ⟨ha₀,hb₀,hc₀,hd₀⟩ := anisotropic_int (a/2) (b/2) (c/2) (d/2) he'
  omega
termination_by d.natAbs
decreasing_by omega

theorem anisotropic_rat (a b c d : ℚ)
    (he : a^2 + b^2 + 2 * c^2 - 30 * d^2 = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 := by
  let D : ℚ := a.den * (b.den : ℚ) * c.den * d.den
  have hD : D ≠ 0 := by
    unfold D
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by exact_mod_cast a.den_ne_zero)
      (by exact_mod_cast b.den_ne_zero)) (by exact_mod_cast c.den_ne_zero))
      (by exact_mod_cast d.den_ne_zero)
  have mul_den (x : ℚ) : (x.num : ℚ) = x * x.den :=
    (div_eq_iff (by exact_mod_cast x.den_ne_zero : (x.den : ℚ) ≠ 0)).mp x.num_div_den
  let A : ℤ := a.num * b.den * c.den * d.den
  let B : ℤ := b.num * a.den * c.den * d.den
  let C : ℤ := c.num * a.den * b.den * d.den
  let E : ℤ := d.num * a.den * b.den * c.den
  have ha : (A : ℚ) = a * D := by unfold A D; push_cast; rw [mul_den]; ring
  have hb : (B : ℚ) = b * D := by unfold B D; push_cast; rw [mul_den]; ring
  have hc : (C : ℚ) = c * D := by unfold C D; push_cast; rw [mul_den]; ring
  have hd : (E : ℚ) = d * D := by unfold E D; push_cast; rw [mul_den]; ring
  have hz : (A : ℚ)^2 + (B : ℚ)^2 + 2 * (C : ℚ)^2 - 30 * (E : ℚ)^2 = 0 := by
    rw [ha,hb,hc,hd]
    linear_combination D^2 * he
  have ⟨ha₀,hb₀,hc₀,hd₀⟩ := anisotropic_int A B C E (by exact_mod_cast hz)
  simp [ha₀, hb₀, hc₀, hd₀, eq_comm, hD] at ha hb hc hd
  exact ⟨ha,hb,hc,hd⟩

private def Qp (a b c d : ℚ[X]) : ℚ[X] :=
  a^2 + b^2 + C 2 * c^2 - C 30 * d^2

private def height4 (a b c d : ℚ[X]) : ℕ :=
  max (max a.natDegree b.natDegree) (max c.natDegree d.natDegree)

private theorem degree_Qp (a b c d : ℚ[X]) (hu : a = 1 ∨ b = 1 ∨ c = 1 ∨ d = 1) :
    Qp a b c d ≠ 0 ∧ (Qp a b c d).natDegree = 2 * height4 a b c d := by
  let n := height4 a b c d
  have ha : a.natDegree ≤ n := by unfold n height4; omega
  have hb : b.natDegree ≤ n := by unfold n height4; omega
  have hc : c.natDegree ≤ n := by unfold n height4; omega
  have hd : d.natDegree ≤ n := by unfold n height4; omega
  have hle : (Qp a b c d).natDegree ≤ 2 * n := by
    refine (natDegree_sub_le _ _).trans (max_le ?_ ?_)
    · apply natDegree_add_le_of_degree_le
      · exact natDegree_add_le_of_degree_le (natDegree_pow_le_of_le 2 ha) (natDegree_pow_le_of_le 2 hb)
      · exact (natDegree_C_mul_le ..).trans (natDegree_pow_le_of_le 2 hc)
    · exact (natDegree_C_mul_le ..).trans (natDegree_pow_le_of_le 2 hd)
  have hne : (Qp a b c d).coeff (2*n) ≠ 0 := by
    rw [Qp, coeff_sub, coeff_add, coeff_add, coeff_C_mul, coeff_C_mul,
      coeff_pow_of_natDegree_le ha, coeff_pow_of_natDegree_le hb,
      coeff_pow_of_natDegree_le hc, coeff_pow_of_natDegree_le hd]
    intro h
    obtain ⟨za, zb, zc, zd⟩ := anisotropic_rat _ _ _ _ h
    by_cases hz : n = 0
    · rw [hz] at za zb zc zd
      rcases hu with rfl|rfl|rfl|rfl <;> simp_all
    have hlt (x : ℚ[X]) (hxn : x.natDegree ≤ n) (hx : x.coeff n = 0) : x.natDegree < n := by
      refine hxn.lt_of_ne fun he => ?_
      rw [← he, coeff_natDegree, leadingCoeff_eq_zero] at hx
      exact hz (he.symm.trans (by rw [hx,natDegree_zero]))
    have h' : height4 a b c d < n :=
      max_lt (max_lt (hlt a ha za) (hlt b hb zb)) (max_lt (hlt c hc zc) (hlt d hd zd))
    exact lt_irrefl n h'
  exact ⟨fun h => hne (by rw [h,coeff_zero]), natDegree_eq_of_le_of_coeff_ne_zero hle hne⟩

private theorem reduce_Qp (p a b c d : ℚ[X]) (hd : p ∣ Qp a b c d) :
    p ∣ Qp (a%p) (b%p) (c%p) (d%p) := by
  have hp : AdjoinRoot.mk p p = 0 := AdjoinRoot.mk_eq_zero.mpr (dvd_refl p)
  have hr (x : ℚ[X]) : AdjoinRoot.mk p (x%p) = AdjoinRoot.mk p x := by
    rw [EuclideanDomain.mod_eq_sub_mul_div, map_sub, map_mul, hp, zero_mul, sub_zero]
  rw [← AdjoinRoot.mk_eq_zero] at hd ⊢
  simpa only [Qp, map_sub, map_add, map_pow, map_mul, hr] using hd

private theorem even_Qp (p a b c d : ℚ[X]) (hu : a = 1 ∨ b = 1 ∨ c = 1 ∨ d = 1)
    (hdiv : p ∣ Qp a b c d) : Even p.natDegree := by
  by_cases hzero : p.natDegree = 0
  · rw [hzero]; exact ⟨0, rfl⟩
  have hp : p ≠ 0 := fun h => hzero (by rw [h,natDegree_zero])
  have h1 : (1 : ℚ[X]) % p = 1 := (Polynomial.mod_eq_self_iff hp).mpr
    (degree_lt_degree (by rw [natDegree_one]; exact Nat.pos_of_ne_zero hzero))
  have huv : a%p = 1 ∨ b%p = 1 ∨ c%p = 1 ∨ d%p = 1 := by
    rcases hu with h|h|h|h
    · exact .inl (h ▸ h1)
    · exact .inr (.inl (h ▸ h1))
    · exact .inr (.inr (.inl (h ▸ h1)))
    · exact .inr (.inr (.inr (h ▸ h1)))
  obtain ⟨hne,hdeg⟩ := degree_Qp _ _ _ _ huv
  have hlt : height4 (a%p) (b%p) (c%p) (d%p) < p.natDegree :=
    max_lt (max_lt (natDegree_mod_lt _ hzero) (natDegree_mod_lt _ hzero))
      (max_lt (natDegree_mod_lt _ hzero) (natDegree_mod_lt _ hzero))
  obtain ⟨q, hq⟩ := reduce_Qp p a b c d hdiv
  have hqne : q ≠ 0 := fun h => hne (by rw [hq,h,mul_zero])
  rw [hq,natDegree_mul hp hqne] at hdeg
  have hsmall : q.natDegree < p.natDegree := by omega
  have hqdiv : q ∣ Qp (a%p) (b%p) (c%p) (d%p) := ⟨p, hq.trans (mul_comm ..)⟩
  obtain ⟨k,hk⟩ := even_Qp q _ _ _ _ huv hqdiv
  exact ⟨height4 (a%p) (b%p) (c%p) (d%p) - k, by omega⟩
termination_by p.natDegree
decreasing_by exact hsmall


private theorem lift_circle {K : Type*} [Field K] (t b u : K)
    (h : u^2 * (t^2 + b^2) = 16 * t^2) (hq : t^2 + b^2 ≠ 0) :
    ∃ s, s^2 + u^2 = 16 := by
  by_cases ht : t = 0
  · have hz := (mul_eq_zero.mp (h.trans (by rw [ht]; ring))).resolve_right hq
    exact ⟨4, by rw [hz]; ring⟩
  refine ⟨b * u / t, ?_⟩
  field_simp
  linear_combination h

private theorem conic {K : Type*} [Field K] (x y b c : K)
    (hb : b ≠ 0) (hc : c ≠ 0)
    (hf : (4 * x^2 * (y^2 + c^2) + 4 * y^2 * (x^2 + b^2) -
      (x^2 + b^2) * (y^2 + c^2))^2 -
      4 * (4 * x^2 * (y^2 + c^2)) * (4 * y^2 * (x^2 + b^2)) = 0) :
    ∃ s r w h : K, (r = 1 ∨ h = 1) ∧ s^2 + r^2 + 2 * w^2 - 30 * h^2 = 0 := by
  by_cases hq : x^2 + b^2 = 0
  · refine ⟨x/b,1,0,0,.inl rfl, ?_⟩
    field_simp
    linear_combination hq
  by_cases hr : y^2 + c^2 = 0
  · refine ⟨y/c,1,0,0,.inl rfl, ?_⟩
    field_simp
    linear_combination hr
  let U := 4 * x^2 * (y^2 + c^2)
  let V := 4 * y^2 * (x^2 + b^2)
  let W := (x^2 + b^2) * (y^2 + c^2)
  have hw : W ≠ 0 := mul_ne_zero hq hr
  change (U + V - W)^2 - 4 * U * V = 0 at hf
  let w := (U - V) / W
  have he : (1 + w)^2 * W = 4 * U := by
    unfold w
    field_simp
    linear_combination hf
  have he' : (1 - w)^2 * W = 4 * V := by
    unfold w
    field_simp
    linear_combination hf
  have hu : (1+w)^2 * (x^2+b^2) = 16 * x^2 := by
    apply mul_right_cancel₀ hr
    rw [mul_assoc, he]
    unfold U
    ring
  have hv : (1-w)^2 * (y^2+c^2) = 16 * y^2 := by
    apply mul_right_cancel₀ hq
    rw [mul_assoc, mul_comm (y^2+c^2), he']
    unfold V
    ring
  obtain ⟨s,hs⟩ := lift_circle _ _ _ hu hq
  obtain ⟨r,hr'⟩ := lift_circle _ _ _ hv hr
  exact ⟨s,r,w,1,.inr rfl,by linear_combination hs + hr'⟩

/-- A single anisotropic quadratic form excludes all odd-degree factors.
No multiplicity or smoothness hypothesis is needed. -/
theorem even_factor (k b c : ℚ) (h : Params k b c) (p : ℚ[X]) (hp : Irreducible p)
    (hdiv : p ∣ F k b c) : Even p.natDegree := by
  let _ : Fact (Irreducible p) := ⟨hp⟩
  let φ := AdjoinRoot.mk p
  have hb : φ (C b) ≠ 0 :=
    (map_ne_zero_iff (φ.comp C) (φ.comp C).injective).mpr h.1.ne'
  have hc : φ (C c) ≠ 0 :=
    (map_ne_zero_iff (φ.comp C) (φ.comp C).injective).mpr h.2.1.ne'
  have hf : φ (F k b c) = 0 := AdjoinRoot.mk_eq_zero.mpr hdiv
  simp only [F, map_add, map_mul, map_sub, map_pow, map_ofNat] at hf
  obtain ⟨s,r,w,d,hu,he⟩ := conic (φ X) (φ X - φ (C k)) _ _ hb hc hf
  obtain ⟨a,rfl⟩ := AdjoinRoot.mk_surjective s
  obtain ⟨u,rfl⟩ := AdjoinRoot.mk_surjective w
  rcases hu with rfl|rfl
  · obtain ⟨v,rfl⟩ := AdjoinRoot.mk_surjective d
    apply even_Qp p a 1 u v (.inr (.inl rfl))
    rw [← AdjoinRoot.mk_eq_zero]
    simpa only [Qp, map_add, map_mul, map_sub, map_pow, map_one, map_ofNat] using he
  · obtain ⟨v,rfl⟩ := AdjoinRoot.mk_surjective r
    apply even_Qp p a v u 1 (.inr (.inr (.inr rfl)))
    rw [← AdjoinRoot.mk_eq_zero]
    simpa only [Qp, map_add, map_mul, map_sub, map_pow, map_one, map_ofNat] using he


end FW
