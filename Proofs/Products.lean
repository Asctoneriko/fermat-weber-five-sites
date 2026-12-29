import Proofs.E1
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.IntervalCases

/-! The first two possible types of section products. The hypotheses are
identities of coefficients, independent of the geometric reduction. -/

noncomputable section
namespace FW

private theorem sq_mod8 (m : ℤ) :
    ((m^2 % 8 = 0 ∨ m^2 % 8 = 4) ∧ m % 2 = 0) ∨ m^2 % 8 = 1 := by
  have h : m^2 % 8 = (m%8)^2 % 8 := by rw [sq, Int.mul_emod, sq]
  have h' : m % 2 = (m%8)%2 := by omega
  rw [h, h']
  have hn := Int.emod_nonneg m (show (8:ℤ) ≠ 0 by decide)
  have ht := Int.emod_lt_of_pos m (show (0:ℤ) < 8 by decide)
  generalize m%8 = r at *
  interval_cases r <;> decide

private theorem anisotropic_1337 (a x y d : ℤ)
    (he : a^2 - 3*x^2 - 3*y^2 - 7*d^2 = 0) : d = 0 := by
  by_cases hz : d = 0
  · exact hz
  have hh : a%2=0 ∧ x%2=0 ∧ y%2=0 ∧ d%2=0 := by
    have ha := sq_mod8 a
    have hx := sq_mod8 x
    have hy := sq_mod8 y
    have hd := sq_mod8 d
    omega
  have ha : 2*(a/2) = a := by omega
  have hx : 2*(x/2) = x := by omega
  have hy : 2*(y/2) = y := by omega
  have hd : 2*(d/2) = d := by omega
  have he' : (a/2)^2 - 3*(x/2)^2 - 3*(y/2)^2 - 7*(d/2)^2 = 0 := by
    rw [← ha, ← hx, ← hy, ← hd] at he
    linarith
  have := anisotropic_1337 (a/2) (x/2) (y/2) (d/2) he'
  omega
termination_by d.natAbs
decreasing_by omega

/-- Homogenization gives an anisotropic form modulo 8. -/
theorem no_pair_squares (x y : ℚ) (h : (x^2-3)*(y^2-3) = 16) : False := by
  have mul_den (z : ℚ) : (z.num : ℚ) = z * z.den :=
    (div_eq_iff (by exact_mod_cast z.den_ne_zero : (z.den : ℚ) ≠ 0)).mp z.num_div_den
  have he : ((x.num:ℚ)*y.num)^2 - 3*((x.num:ℚ)*y.den)^2 -
      3*((x.den:ℚ)*y.num)^2 - 7*((x.den:ℚ)*y.den)^2 = 0 := by
    rw [mul_den, mul_den]
    linear_combination (x.den:ℚ)^2*(y.den:ℚ)^2*h
  have hz := anisotropic_1337 (x.num*y.num) (x.num*y.den) (x.den*y.num)
    (x.den*y.den) (by exact_mod_cast he)
  exact mul_ne_zero (by exact_mod_cast x.den_ne_zero : (x.den:ℤ) ≠ 0)
    (by exact_mod_cast y.den_ne_zero) hz

private theorem both_zero (m M a b u v w : ℚ)
    (h : m*v + M*u = 0) (ht : u*v + 12*m*M + 16*a*b = 0)
    (hn : m*w ≠ 0 ∨ M ≠ 0) (hz : m*M = 0) : a*b = 0 := by
  rcases mul_eq_zero.mp hz with h₁|h₁
  · subst m
    simp at hn h
    rw [h.resolve_left hn] at ht
    linarith
  · subst M
    simp at hn h
    rw [h.resolve_left hn.1] at ht
    linarith

/-- Equation (15), taking coefficients in the basis 1,s,r,sr.
The first three components already contradict positivity. -/
theorem exclude_plain_product (b c m M n N u v u' v' : ℚ)
    (hb : 0 < b) (hc : 0 < c)
    (he : ∀ w : ℚ,
      (u + u'*w)*(v + v'*w) + m*M*(15-2*w-w^2) + n*N*(15+2*w-w^2) = 0 ∧
      m*(v+v'*w) + M*(u+u'*w) = -c*(1-w) ∧
      n*(v+v'*w) + N*(u+u'*w) = b*(1+w)) : False := by
  let U := u+u'
  let V := v+v'
  let X := u-u'
  let Y := v-v'
  have hp : U*V + 12*m*M + 16*n*N = 0 := by unfold U V; linarith only [(he 1).1]
  have hm : X*Y + 12*n*N + 16*m*M = 0 := by unfold X Y; linarith only [(he (-1)).1]
  have h₁ : m*V + M*U = 0 := by unfold U V; linarith only [(he 1).2.1]
  have h₂ : n*Y + N*X = 0 := by unfold X Y; linarith only [(he (-1)).2.2]
  have h₃ : m*Y + M*X = -2*c := by unfold X Y; linarith only [(he (-1)).2.1]
  have h₄ : n*V + N*U = 2*b := by unfold U V; linarith only [(he 1).2.2]
  have hx : U*Y + X*V + 32*m*M + 32*n*N = 0 := by
    unfold U Y X V
    linarith only [(he 0).1, (he 1).1, (he (-1)).1]
  have det : (m*N-n*M)*(V*X-U*Y) = 4*b*c := by
    linear_combination (n*Y+N*X)*h₁ - (n*V+N*U)*h₃ + 2*c*h₄
  have hz (hmz : m*M=0) (hnz : n*N=0) : False := by
    have hv : U*V=0 := by linarith only [hp,hmz,hnz]
    have hy : X*Y=0 := by linarith only [hm,hmz,hnz]
    have hh : U*Y + X*V=0 := by linarith only [hx,hmz,hnz]
    have hd : V*X-U*Y=0 := by
      rcases mul_eq_zero.mp hv with h|h <;> rcases mul_eq_zero.mp hy with g|g <;>
        rw [h,g] at hh ⊢ <;> linarith only [hh]
    rw [hd,mul_zero] at det
    exact (by positivity : 0 < 4*b*c).ne det
  have hM : m*M ≠ 0 := by
    intro h
    exact hz h (both_zero m M n N U V Y h₁ hp (by by_contra! hf; rw [hf.1,hf.2] at h₃; linarith) h)
  have hN : n*N ≠ 0 := by
    intro h
    exact hz (both_zero n N m M X Y V h₂ hm (by by_contra! hf; rw [hf.1,hf.2] at h₄; linarith) h) h
  have hm' := left_ne_zero_of_mul hM
  have hn' := left_ne_zero_of_mul hN
  have hr : ((U/(2*m))^2-3)*(m*M) = 4*n*N := by
    field_simp
    linear_combination U*h₁ - m*hp
  have hs : ((X/(2*n))^2-3)*(n*N) = 4*m*M := by
    field_simp
    linear_combination X*h₂ - n*hm
  apply no_pair_squares (U/(2*m)) (X/(2*n))
  apply mul_right_cancel₀ (mul_ne_zero hM hN)
  linear_combination ((X/(2*n))^2-3)*(n*N)*hr + 4*n*N*hs


/-- Only the zero corner case is needed in this lemma. After choosing
an order for the two factors, the first has zero constant term. -/
private theorem zero_case (k b c a₁ a₂ a₃ d₀ d₁ d₂ d₃ : ℚ) (hp : Params k b c)
    (h₁ : a₁*d₁=0) (h₂ : a₂*d₂=0) (h₃ : a₃*d₃=0)
    (e₁ : a₁*d₀=c/2) (e₂ : a₂*d₀= -b/2)
    (e₃ : a₁*d₃ + a₃*d₁=b/2) (e₄ : a₂*d₃ + a₃*d₂= -c/2)
    (e₅ : a₁*d₂ + a₂*d₁ + a₃*d₀= -k) : False := by
  obtain ⟨hb,hc,hbc⟩ := hp
  have ha₁ : a₁ ≠ 0 := by intro hz; rw [hz] at e₁; linarith
  have ha₂ : a₂ ≠ 0 := by intro hz; rw [hz] at e₂; linarith
  have hd₁ := (mul_eq_zero.mp h₁).resolve_left ha₁
  have hd₂ := (mul_eq_zero.mp h₂).resolve_left ha₂
  subst d₁ d₂
  have hd₃ : d₃ ≠ 0 := by intro hz; rw [hz] at e₃; linarith
  have ha₃ := (mul_eq_zero.mp h₃).resolve_right hd₃
  subst a₃
  have hs : b^2 = c^2 := by
    linear_combination -4*(a₂*d₃)*e₁ + 4*(a₁*d₃)*e₂ - 2*b*e₃ - 2*c*e₄
  rcases hbc with h|h
  · exact h (by linarith only [e₅])
  · exact h (by nlinarith)

private theorem edge_square (A B H D : ℚ) (ha : A ≠ 0) (hb : B ≠ 0)
    (hd : D ≠ 0) (hh : H ≠ 0)
    (h₁ : D*H*(A^2+5*B^2) - 3*A*B*D^2 + A*B*H^2 = 0)
    (h₂ : B*H*(A^2+5*D^2) - 3*A*D*B^2 + A*D*H^2 = 0) :
    ∃ u W : ℚ, u ≠ 0 ∧ W^2 = 1+22*u^2+25*u^4 := by
  have hc : (D^2-B^2)*H*(5*B*D+A*H) = 0 := by
    linear_combination D*h₂ - B*h₁
  have hd' : 5*B*D + A*H ≠ 0 := by
    intro h
    have hz : 8*A^2*B*D^2 = 0 := by
      linear_combination (-A)*h₁ + (D*A^2 + B*A*H)*h
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ ha)) hb)
      (pow_ne_zero _ hd) hz
  have he := (mul_eq_zero.mp ((mul_eq_zero.mp hc).resolve_right hd')).resolve_right hh
  have aux (J : ℚ) (hJ : J*(A^2+5*B^2) - 3*A*B^2 + A*J^2 = 0) :
      ∃ u W : ℚ, u ≠ 0 ∧ W^2 = 1+22*u^2+25*u^4 := by
    refine ⟨B/A, (A^2+5*B^2+2*A*J)/A^2, div_ne_zero hb ha, ?_⟩
    field_simp
    linear_combination 4*A*hJ
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (sub_eq_zero.mp he) with he|he
  · subst D
    apply aux H
    apply mul_left_cancel₀ hb
    linear_combination h₁
  · subst D
    apply aux (-H)
    apply mul_left_cancel₀ hb
    linear_combination h₁

/-- Equation (16), in the order of the four corners, four edges and
center. A product with these coefficients gives a nontrivial square
on a fixed quartic, with no additional genericity assumptions. -/
theorem product_quartic (k b c l a₀ a₁ a₂ a₃ d₀ d₁ d₂ d₃ : ℚ) (hp : Params k b c)
    (h₀ : a₀*d₀= -5*l) (h₁ : a₁*d₁= -l) (h₂ : a₂*d₂= -l) (h₃ : a₃*d₃=3*l)
    (e₁ : a₀*d₁ + a₁*d₀=c/2) (e₂ : a₀*d₂ + a₂*d₀= -b/2)
    (e₃ : a₁*d₃ + a₃*d₁=b/2) (e₄ : a₂*d₃ + a₃*d₂= -c/2)
    (e₅ : a₀*d₃ + a₁*d₂ + a₂*d₁ + a₃*d₀= -k) :
    ∃ u W : ℚ, u ≠ 0 ∧ W^2 = 1+22*u^2+25*u^4 := by
  by_cases hl : l=0
  · subst l
    exfalso
    rcases mul_eq_zero.mp (show a₀*d₀=0 by linarith) with h|h
    · subst a₀
      apply zero_case k b c a₁ a₂ a₃ d₀ d₁ d₂ d₃ hp <;> linarith
    · subst d₀
      apply zero_case k b c d₁ d₂ d₃ a₀ a₁ a₂ a₃ hp <;> linarith
  have hu₀ : a₀ ≠ 0 := by intro hz; rw [hz] at h₀; apply hl; linarith
  have hu₁ : a₁ ≠ 0 := by intro hz; rw [hz] at h₁; apply hl; linarith
  have hu₂ : a₂ ≠ 0 := by intro hz; rw [hz] at h₂; apply hl; linarith
  have hu₃ : a₃ ≠ 0 := by intro hz; rw [hz] at h₃; apply hl; linarith
  apply edge_square a₀ a₁ a₃ a₂ hu₀ hu₁ hu₂ hu₃
  · apply mul_left_cancel₀ hl
    linear_combination
      a₁^2*a₂*a₃*h₀ + a₀^2*a₂*a₃*h₁ + a₀*a₁*a₃^2*h₂ + a₀*a₁*a₂^2*h₃ -
      a₀*a₁*a₂*a₃*(e₁+e₄)
  · apply mul_left_cancel₀ hl
    linear_combination
      a₂^2*a₁*a₃*h₀ + a₀^2*a₁*a₃*h₂ + a₀*a₂*a₃^2*h₁ + a₀*a₂*a₁^2*h₃ -
      a₀*a₁*a₂*a₃*(e₂+e₃)

theorem exclude_twist_product (k b c l a₀ a₁ a₂ a₃ d₀ d₁ d₂ d₃ : ℚ) (hp : Params k b c)
    (h₀ : a₀*d₀= -5*l) (h₁ : a₁*d₁= -l) (h₂ : a₂*d₂= -l) (h₃ : a₃*d₃=3*l)
    (e₁ : a₀*d₁ + a₁*d₀=c/2) (e₂ : a₀*d₂ + a₂*d₀= -b/2)
    (e₃ : a₁*d₃ + a₃*d₁=b/2) (e₄ : a₂*d₃ + a₃*d₂= -c/2)
    (e₅ : a₀*d₃ + a₁*d₂ + a₂*d₁ + a₃*d₀= -k) : False := by
  obtain ⟨u,W,hu,he⟩ := product_quartic k b c l a₀ a₁ a₂ a₃ d₀ d₁ d₂ d₃ hp
    h₀ h₁ h₂ h₃ e₁ e₂ e₃ e₄ e₅
  exact hu (quartic_E1 u W he)

end FW


