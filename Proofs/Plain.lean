import Proofs.Force
import Proofs.Products

/-!
# The untwisted product
Multiplication by a vanishing linear section produces four vectors in the
kernel of evaluation. Append the cut as a fifth. If its coefficient is zero,
the two highest pairs of equations already force a zero factor. Otherwise
changing to the circle coordinates yields the excluded product identity.
-/
noncomputable section
namespace FW.Pencil
set_option maxHeartbeats 2500000
set_option maxRecDepth 4096
open Module
variable {K : Type} [CommRing K] [Algebra ℚ K]
local notation "ι" => algebraMap ℚ K

private def plainRows (k b c u l r v U L R V j : ℚ) : Fin 8 → ℚ :=
  ![u*U+15*v*V,
    l*U+u*L-j*(b-c),
    r*U+u*R-j*(b+c),
    u*V+v*U+l*R+r*L,
    l*L-v*V+j*k,
    r*R-v*V-j*k,
    l*V+v*L-j*(b+c),
    r*V+v*R-j*(b-c)]

private def plainMap (k b c u l r v : ℚ) : (Fin 5 → ℚ) →ₗ[ℚ] (Fin 8 → ℚ) where
  toFun x := plainRows k b c u l r v (x 0) (x 1) (x 2) (x 3) (x 4)
  map_add' x y := by
    funext i
    fin_cases i <;> simp [plainRows] <;> ring
  map_smul' t x := by
    funext i
    fin_cases i <;> simp [plainRows] <;> ring

private theorem plain_eval (A B : K) (hj : (1+A^2)*(1+B^2)=16) (k b c : ℚ)
    (ht : cut A B k b c = 0) (u l r v U L R V j : ℚ) (hd : lin A B u l r v = 0) :
    ev A B (plainRows k b c u l r v U L R V j) = 0 := by
  rw [plainRows,ev8]
  unfold lin at hd
  unfold cut at ht
  simp only [map_add,map_sub,map_mul,map_ofNat] at ht ⊢
  linear_combination
    (ι U+ι L*A+ι R*B+ι V*A*B)*hd - ι j*ht - ι v*ι V*hj

private theorem paired (l v L V : ℚ) (h : l*L-v*V=0) (h' : l*V+v*L=0) :
    (l=0 ∧ v=0) ∨ (L=0 ∧ V=0) := by
  by_cases hz : l^2+v^2 = 0
  · exact .inl ⟨by nlinarith [sq_nonneg v],by nlinarith [sq_nonneg l]⟩
  right
  constructor
  · apply mul_left_cancel₀ hz
    linear_combination l*h + v*h'
  · apply mul_left_cancel₀ hz
    linear_combination l*h' - v*h

private theorem plain_bad (k b c : ℚ) (hp : Params k b c)
    (u l r v U L R V j : ℚ) (hn : nz u l r v) (hn' : ¬ (U=0 ∧ L=0 ∧ R=0 ∧ V=0 ∧ j=0))
    (he : plainRows k b c u l r v U L R V j = 0) : False := by
  unfold plainRows at he
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7⟩ := components _ _ _ _ _ _ _ _ he
  by_cases hz : j=0
  · subst j
    simp only [zero_mul,add_zero,sub_zero] at h4 h5 h6 h7
    unfold nz at hn
    rcases paired l v L V h4 h6 with ⟨hl,hv⟩|⟨hl,hv⟩ <;>
      rcases paired r v R V h5 h7 with ⟨hr,hw⟩|⟨hr,hw⟩ <;>
      simp_all [mul_eq_zero] <;> tauto
  have hj := mul_inv_cancel₀ hz
  apply FW.exclude_plain_product b c ((l-r)/2) ((L-R)/2*j⁻¹) ((l+r)/2) ((L+R)/2*j⁻¹)
    u (U*j⁻¹) v (V*j⁻¹) hp.1 hp.2.1
  intro w
  refine ⟨?_,?_,?_⟩
  · linear_combination j⁻¹*(h0 + w*h3 + (15-w^2)/2*(h4+h5))
  · linear_combination j⁻¹/2*(h1 - h2 + w*(h6 - h7)) - c*(1-w)*hj
  · linear_combination j⁻¹/2*(h1 + h2 + w*(h6 + h7)) + b*(1+w)*hj

theorem no_plain [Module.Finite ℚ K] (hr : Module.finrank ℚ K = 4)
    (A B : K) (hj : (1+A^2)*(1+B^2)=16) (hs : Submodule.span ℚ (Set.range (word A B)) = ⊤)
    (k b c : ℚ) (hp : Params k b c) (ht : cut A B k b c = 0) : ¬ Dep (lin A B) := by
  rintro ⟨u,l,r,v,hn,hd⟩
  obtain ⟨x,hx,he⟩ := force hr A B hs (plainMap k b c u l r v)
    (fun x => plain_eval A B hj k b c ht u l r v (x 0) (x 1) (x 2) (x 3) (x 4) hd)
  apply plain_bad k b c hp u l r v (x 0) (x 1) (x 2) (x 3) (x 4) hn _ he
  rintro ⟨h0,h1,h2,h3,h4⟩
  exact hx (vector_zero x h0 h1 h2 h3 h4)

end FW.Pencil
