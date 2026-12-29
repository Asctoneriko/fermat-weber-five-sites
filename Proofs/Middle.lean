import Proofs.Force
import Proofs.Products

/-! The middle pair of sections in a commutative algebra of dimension four.
No division by 3±AB or by a section is needed. The only cancellation
in the algebra uses the unit 1+A². -/

noncomputable section
namespace FW.Pencil
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096
open Module

/-- Expand the nine monomials in C,D after multiplication by 9-(AB)²,
then subtract j times the given cut. -/
private def expandMid (k p q j a b c d e f g h i : ℚ) : Fin 8 → ℚ :=
  ![-6*a+30*e+30*f+10*i, 3*b+3*c+5*g+5*h-j*(p-q),
    -3*b+3*c+5*g-5*h-j*(p+q), 8*e-8*f,
    a+d-e-f+i+j*k, a-d-e-f+i-j*k,
    b-c+g-h-j*(p+q), -b-c+g+h-j*(p-q)]

private def midVec (k p q a b c d e f g h j : ℚ) : Fin 8 → ℚ :=
  expandMid k p q j (a*e) (a*f+b*e) (a*g+c*e) (a*h+b*g+c*f+d*e)
    (b*f) (c*g) (b*h+d*f) (c*h+d*g) (d*h)

private def midMap (k p q a b c d : ℚ) : (Fin 5 → ℚ) →ₗ[ℚ] (Fin 8 → ℚ) where
  toFun x := midVec k p q a b c d (x 0) (x 1) (x 2) (x 3) (x 4)
  map_add' x y := by
    funext i
    fin_cases i <;> simp [midVec,expandMid] <;> ring
  map_smul' z x := by
    funext i
    fin_cases i <;> simp [midVec,expandMid] <;> ring

variable {K : Type} [CommRing K] [Algebra ℚ K]
local notation "ι" => algebraMap ℚ K

private theorem mid_eval (A B : K) (hj : (1+A^2)*(1+B^2)=16)
    (k p q a b c d e f g h j : ℚ) :
    middle A B a b c d * middle A B e f g h -
      (1+A^2) * (ev A B (midVec k p q a b c d e f g h j) + ι j * cut A B k p q) = 0 := by
  unfold middle midVec expandMid cut
  rw [ev8]
  simp only [map_add,map_neg,map_sub,map_mul,map_ofNat]
  linear_combination
    ((1+A^2)*(ι b-ι c)*(ι f-ι g) -
     (ι a*ι e - (ι a*ι h+ι b*ι g+ι c*ι f+ι d*ι e) - ι b*ι f - ι c*ι g + ι d*ι h +
       A*(-(ι a*ι f+ι b*ι e)-(ι a*ι g+ι c*ι e)+(ι b*ι h+ι d*ι f)+(ι c*ι h+ι d*ι g)))) * hj

private theorem mid_relations (k p q j a b c d e f g h i : ℚ)
    (he : expandMid k p q j a b c d e f g h i = 0) :
    ∃ l : ℚ, a= -5*l ∧ e= -l ∧ f= -l ∧ i=3*l ∧
      b=j*q/2 ∧ c= -(j*p)/2 ∧ g=j*p/2 ∧ h= -(j*q)/2 ∧ d= -(j*k) := by
  obtain ⟨h₀,h₁,h₂,h₃,h₄,h₅,h₆,h₇⟩ := components _ _ _ _ _ _ _ _ he
  refine ⟨-e,?_⟩
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> linarith

private theorem mid_zero (a b c d e f g h l : ℚ) (hn : nz a b c d)
    (ha : a*e= -5*l) (hb : b*f= -l) (hc : c*g= -l) (hd : d*h=3*l)
    (h₁ : a*f+b*e=0) (h₂ : a*g+c*e=0) (h₃ : b*h+d*f=0) (h₄ : c*h+d*g=0)
    (h₅ : a*h+b*g+c*f+d*e=0) : e=0 ∧ f=0 ∧ g=0 ∧ h=0 := by
  have hl : l=0 := by
    by_contra hne
    have hnz : a ≠ 0 := by intro h₀; rw [h₀] at ha; apply hne; linarith
    have he : l*(a^2+5*b^2)=0 := by
      linear_combination b^2*ha + a^2*hb - a*b*h₁
    exact mul_ne_zero hne (by positivity) he
  subst l
  norm_num at ha hb hc hd
  by_cases hA : a=0
  · subst a
    by_cases hB : b=0
    · subst b
      by_cases hC : c=0
      · subst c
        have hD : d≠0 := by intro h; exact hn ⟨rfl,rfl,rfl,h⟩
        simp [hD] at hd h₃ h₄ h₅
        exact ⟨h₅,h₃,h₄,hd⟩
      have hg := hc.resolve_left hC
      simp [hg,hC] at h₂ h₄
      simp [h₂,hC] at h₅
      exact ⟨h₂,h₅,hg,h₄⟩
    have hf := hb.resolve_left hB
    simp [hf,hB] at h₁ h₃
    simp [h₁,hf,hB] at h₅
    exact ⟨h₁,hf,h₅,h₃⟩
  have he := ha.resolve_left hA
  simp [he,hA] at h₁ h₂
  simp [h₁,h₂,he,hA] at h₅
  exact ⟨he,h₁,h₂,h₅⟩

private theorem mid_impossible (k p q a b c d e f g h j : ℚ) (hp : Params k p q)
    (hn : nz a b c d) (hv : midVec k p q a b c d e f g h j = 0) :
    e=0 ∧ f=0 ∧ g=0 ∧ h=0 ∧ j=0 := by
  obtain ⟨l,ha,hb,hc,hd,h₁,h₂,h₃,h₄,h₅⟩ := mid_relations _ _ _ _ _ _ _ _ _ _ _ _ _ hv
  by_cases hz : j=0
  · subst j
    simp only [zero_mul,zero_div,neg_zero] at h₁ h₂ h₃ h₄ h₅
    obtain ⟨he,hf,hg,hh⟩ := mid_zero a b c d e f g h l hn ha hb hc hd h₁ h₂ h₃ h₄ h₅
    exact ⟨he,hf,hg,hh,rfl⟩
  exfalso
  apply exclude_twist_product k p q (l/j) a b c d (e/j) (f/j) (g/j) (h/j) hp
  all_goals field_simp; linarith only [ha,hb,hc,hd,h₁,h₂,h₃,h₄,h₅]

theorem no_middle [Module.Finite ℚ K] (hr : Module.finrank ℚ K = 4)
    (A B : K) (hj : (1+A^2)*(1+B^2)=16)
    (hs : Submodule.span ℚ (Set.range (word A B)) = ⊤)
    (k b c : ℚ) (hp : Params k b c) (ht : cut A B k b c = 0) :
    ¬ Dep (middle A B) := by
  rintro ⟨a,f,g,d,hn,he⟩
  have hu : IsUnit (1+A^2) := by
    apply isUnit_of_mul_isUnit_left (y := 1+B^2)
    rw [hj]
    simpa only [map_ofNat] using (isUnit_iff_ne_zero.mpr (by norm_num : (16:ℚ) ≠ 0)).map ι
  have hh (x : Fin 5 → ℚ) : ev A B (midMap k b c a f g d x) = 0 := by
    have h := mid_eval A B hj k b c a f g d (x 0) (x 1) (x 2) (x 3) (x 4)
    rw [he,ht,zero_mul,mul_zero,add_zero,zero_sub,neg_eq_zero] at h
    apply hu.mul_left_cancel
    rw [mul_zero]
    exact h
  obtain ⟨x,hx,h₀⟩ := force hr A B hs (midMap k b c a f g d) hh
  obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ :=
    mid_impossible k b c a f g d (x 0) (x 1) (x 2) (x 3) (x 4) hp hn h₀
  exact hx (vector_zero x h₁ h₂ h₃ h₄ h₅)

end FW.Pencil
