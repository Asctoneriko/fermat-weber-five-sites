import Proofs.Relations

noncomputable section
namespace FW.Pencil
set_option maxHeartbeats 2000000
open Module
variable {K : Type} [CommRing K] [Algebra ℚ K]
local notation "ι" => algebraMap ℚ K

def word (A B : K) : Fin 8 → K := ![1,A,B,A*B,A^2,B^2,A^2*B,A*B^2]
def ev (A B : K) := Fintype.linearCombination ℚ (word A B)
def cut (A B : K) (k b c : ℚ) : K :=
  -ι k * (A^2-B^2) + ι (b-c) * A * (1+B^2) + ι (b+c) * B * (1+A^2)

theorem ev8 (A B : K) (a b c d e f g h : ℚ) :
    ev A B ![a,b,c,d,e,f,g,h] =
    ι a + ι b*A + ι c*B + ι d*A*B + ι e*A^2 + ι f*B^2 + ι g*A^2*B + ι h*A*B^2 := by
  simp [ev, word, Fintype.linearCombination_apply, Fin.sum_univ_succ, Algebra.smul_def]
  ring

/-- The five vectors are the four products by a fixed section and the cut.
They lie in a four-dimensional kernel. The dependence is nontrivial even
if the fifth coordinate happens to be zero. -/
theorem force [Module.Finite ℚ K] (hr : finrank ℚ K = 4) (A B : K)
    (hs : Submodule.span ℚ (Set.range (word A B)) = ⊤)
    (Φ : (Fin 5 → ℚ) →ₗ[ℚ] (Fin 8 → ℚ)) (h : ∀ x, ev A B (Φ x) = 0) :
    ∃ x, x ≠ 0 ∧ Φ x = 0 := by
  have hev : LinearMap.range (ev A B) = ⊤ := by
    rw [ev,Fintype.range_linearCombination,hs]
  have hdim := (ev A B).finrank_range_add_finrank_ker
  rw [hev,finrank_top,hr,finrank_fin_fun] at hdim
  have hle : LinearMap.range Φ ≤ LinearMap.ker (ev A B) := by
    rintro _ ⟨x,rfl⟩
    exact h x
  have hle' := Submodule.finrank_mono hle
  by_contra! he
  have hi : Function.Injective Φ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    exact fun x hx => by_contradiction fun hn => he x hn hx
  rw [LinearMap.finrank_range_of_inj hi,finrank_fin_fun] at hle'
  omega

theorem vector_zero (x : Fin 5 → ℚ) (a : x 0 = 0) (b : x 1 = 0) (c : x 2 = 0)
    (d : x 3 = 0) (e : x 4 = 0) : x = 0 := by
  funext i
  fin_cases i <;> simp [a,b,c,d,e]

theorem components (a b c d e f g h : ℚ)
    (he : (![a,b,c,d,e,f,g,h] : Fin 8 → ℚ) = 0) :
    a=0 ∧ b=0 ∧ c=0 ∧ d=0 ∧ e=0 ∧ f=0 ∧ g=0 ∧ h=0 := by
  exact ⟨congrFun he 0,congrFun he 1,congrFun he 2,congrFun he 3,congrFun he 4,
    congrFun he 5,congrFun he 6,congrFun he 7⟩

end FW.Pencil
