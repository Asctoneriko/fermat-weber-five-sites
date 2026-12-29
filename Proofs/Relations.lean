import Proofs.Pencil
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.FinCases

noncomputable section
namespace FW.Pencil
set_option maxHeartbeats 2000000
open Module

def nz (a b c d : ℚ) : Prop := ¬ (a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0)

theorem kernel_two (a b c d : ℚ) (hd : a*d-b*c = 0) :
    ∃ x y : ℚ, (x ≠ 0 ∨ y ≠ 0) ∧ x*a+y*b = 0 ∧ x*c+y*d = 0 := by
  by_cases h : a = 0 ∧ b = 0
  · obtain ⟨rfl,rfl⟩ := h
    by_cases e : c = 0 ∧ d = 0
    · exact ⟨1,0,by simp [e.1]⟩
    exact ⟨d,-c,by simp only [ne_eq,neg_eq_zero]; tauto, by ring, by ring⟩
  refine ⟨b,-a,?_,by ring,by linarith⟩
  simp only [ne_eq,neg_eq_zero]
  tauto

variable {K : Type} [CommRing K] [Algebra ℚ K]
local notation "ι" => algebraMap ℚ K

def lin (A B : K) (a b c d : ℚ) : K := ι a + ι b*A + ι c*B + ι d*A*B
def twisted (A B : K) (a b c d : ℚ) : K :=
  (3-A*B)*(ι a+ι b*A)+(A-B)*(ι c+ι d*A)
def middle (A B : K) (a b c d : ℚ) : K :=
  ι a*(A^2-3)+ι b*(4*A+(1+A^2)*B)+ι c*(4*A-(1+A^2)*B)+ι d*(A^2+5)

def Dep (L : ℚ → ℚ → ℚ → ℚ → K) : Prop := ∃ a b c d, nz a b c d ∧ L a b c d = 0

theorem pick_twist (A B : K) (a b c d e f g h : ℚ)
    (hu : lin A B a b c d = A^2) (hv : lin A B e f g h = A^2*B)
    (hd : (3-a-3*d)*(3-f-g)-(b+c)*(e+3*h) = 0) : Dep (twisted A B) := by
  obtain ⟨x,y,hn,h1,h2⟩ := kernel_two (3-a-3*d) (-e-3*h) (-b-c) (3-f-g) (by linarith)
  refine ⟨x*d+y*h-x,-y, x*c+y*g,x,?_,?_⟩
  · simp only [nz,neg_eq_zero]; tauto
  have h1' := congrArg (algebraMap ℚ K) h1
  have h2' := congrArg (algebraMap ℚ K) h2
  unfold lin at hu hv
  unfold twisted
  simp only [map_add,map_neg,map_sub,map_zero,map_mul,map_ofNat] at h1' h2' ⊢
  linear_combination -ι x*hu - ι y*hv - h1' - A*h2'

theorem pick_mid (A B : K) (a b c d e f g h : ℚ)
    (hu : lin A B a b c d = A^2) (hv : lin A B e f g h = A^2*B)
    (hd : c*h-d*(g+1) = 0) : Dep (middle A B) := by
  obtain ⟨x,y,hn,h1,h2⟩ := kernel_two c (g+1) d h (by linarith)
  let v := -x*a-y*e
  let z := -x*b-y*f
  refine ⟨5*x-v, z+4*y, z-4*y, 3*x+v, ?_, ?_⟩
  · intro he
    rcases he with ⟨r,s,t,u⟩
    rcases hn with hx|hy
    · apply hx; linarith
    · apply hy; linarith
  have h1' := congrArg (algebraMap ℚ K) h1
  have h2' := congrArg (algebraMap ℚ K) h2
  unfold lin at hu hv
  unfold middle v z
  simp only [map_add,map_neg,map_sub,map_zero,map_mul,map_one,map_ofNat] at h1' h2' ⊢
  linear_combination -8*ι x*hu - 8*ι y*hv + 8*B*h1' + 8*A*B*h2'

theorem represent [Module.Finite ℚ K] (hr : finrank ℚ K = 4) (A B : K)
    (hind : ¬ Dep (lin A B)) (x : K) : ∃ a b c d, lin A B a b c d = x := by
  let φ := Fintype.linearCombination ℚ (![1,A,B,A*B] : Fin 4 → K)
  have ev (u : Fin 4 → ℚ) : φ u = lin A B (u 0) (u 1) (u 2) (u 3) := by
    simp [φ, Fintype.linearCombination_apply, Fin.sum_univ_succ, Algebra.smul_def, lin]
    ring
  have hin : Function.Injective φ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro u hu
    rw [ev] at hu
    have hx : u 0 = 0 ∧ u 1 = 0 ∧ u 2 = 0 ∧ u 3 = 0 :=
      by_contradiction fun he => hind ⟨_,_,_,_,he,hu⟩
    funext i
    fin_cases i <;> simp [hx.1,hx.2.1,hx.2.2.1,hx.2.2.2]
  obtain ⟨u,he⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (show finrank ℚ (Fin 4 → ℚ) = finrank ℚ K by rw [hr, finrank_fin_fun])).mp hin x
  exact ⟨_,_,_,_,(ev u).symm.trans he⟩

theorem dependencies [Module.Finite ℚ K] (hr : finrank ℚ K = 4) (HE : EZero)
    (A B : K) (hj : (1+A^2)*(1+B^2)=16) :
    Dep (lin A B) ∨ Dep (middle A B) ∨ Dep (twisted A B) ∨ Dep (twisted A (-B)) := by
  by_cases hi : Dep (lin A B)
  · exact Or.inl hi
  right
  have coef (a b c d : ℚ) (hl : lin A B a b c d = 0) :
      a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 := by_contradiction fun hn => hi ⟨a,b,c,d,hn,hl⟩
  obtain ⟨a,b,c,d,hu⟩ := represent hr A B hi (A^2)
  obtain ⟨e,f,g,h,hv⟩ := represent hr A B hi (A^2*B)
  let p := f+d
  let q := h-b
  let r := e+c+p*b+q*f
  let s := 1+g-a+p*d+q*h
  let t := 15+g-a+q*b-p*f
  have x1 := coef (a*r+e*s-15*c) (b*r+f*s+a*p+e*q-15*d)
    (c*r+g*s-a) (d*r+h*s+c*p+g*q-b) (by
      unfold lin at hu hv ⊢
      dsimp only [r,s,p,q]
      simp only [map_add,map_mul,map_sub,map_one,map_ofNat]
      linear_combination (norm := (simp only [p,q,r,s,map_add,map_mul,map_sub,map_one,map_ofNat]; ring)) (ι p*A+ι r-(1+A^2)*B)*hu + (A^2+ι q*A+ι s)*hv + (ι c+ι d*A)*hj)
  have x2 := coef (a*t-e*r-15*g) (b*t-f*r+a*q-e*p-15*h)
    (c*t-g*r-e) (d*t-h*r+c*q-g*p-f) (by
      unfold lin at hu hv ⊢
      dsimp only [r,t,p,q]
      simp only [map_add,map_mul,map_sub,map_one,map_ofNat]
      linear_combination (norm := (simp only [p,q,r,t,map_add,map_mul,map_sub,map_one,map_ofNat]; ring)) (-A^2+ι q*A+ι t)*hu + (-ι p*A-ι r-(1+A^2)*B)*hv +
        (-A^2+ι g+ι h*A)*hj)
  obtain ⟨h5,h9,h6,h10⟩ := x1
  obtain ⟨h7,h11,h8,h12⟩ := x2
  rcases pencil_cases HE a b c d e f g h p q r s t rfl rfl rfl rfl rfl
    h5 h6 h7 h8 h9 h10 h11 h12 with H | H | H
  · exact Or.inl (pick_mid A B a b c d e f g h hu hv H)
  · exact Or.inr (Or.inl (pick_twist A B a b c d e f g h hu hv H))
  right; right
  apply pick_twist A (-B) a b (-c) (-d) (-e) (-f) g h
  · simpa [lin] using hu
  · unfold lin at hv ⊢
    simp only [map_neg]
    linear_combination -hv
  · linear_combination -H

end FW.Pencil
