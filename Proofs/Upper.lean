import Proofs.Split
import Proofs.Parity
import Proofs.Fields
import Proofs.Normalize
import Proofs.Orbits
import Proofs.RealAxis
import Proofs.OnePair
import Proofs.Examples

noncomputable section
namespace FW
open Polynomial IntermediateField

/-- All divisors including products and squares are quantified here. -/
def NoQuartic : Prop :=
  ∀ k b c : ℚ, Params k b c → ∀ p : ℚ[X], p ∣ F k b c → p.natDegree ≠ 4

theorem split_if (H : NoQuartic) (k b c : ℚ) (h : Params k b c) : Shape (F k b c) :=
  split_octic (octic k b c).1 (even_factor k b c h) (H k b c h)

theorem squarefree_if (H : NoQuartic) (k b c : ℚ) (h : Params k b c) : Squarefree (F k b c) :=
  shape_squarefree (split_if H k b c h)

theorem root_facts (k b c : ℚ) (hp : Params k b c) (t : ℝ) (hf : aeval t (F k b c) = 0) :
    IsAlgebraic ℚ t ∧ Even (single t) ∧ 0 < single t ∧ single t ≤ 8 ∧
      (NoQuartic → single t ≠ 4) := by
  have ha : IsAlgebraic ℚ t := ⟨_, octic_ne k b c, hf⟩
  have hm := minpoly.irreducible ha.isIntegral
  have hd := minpoly.dvd ℚ t hf
  refine ⟨ha, even_factor k b c hp _ hm hd,
    natDegree_pos_iff_degree_pos.mpr (degree_pos_of_irreducible hm), ?_, fun H => H k b c hp _ hd⟩
  exact (natDegree_le_of_dvd hd (octic_ne k b c)).trans_eq (octic k b c).1

private def AxisResult (s : ℝ) : Prop :=
  IsAlgebraic ℚ s ∧ single s ∈ ({1,2,4,6,8} : Set ℕ) ∧ (NoQuartic → single s ≠ 4)

private theorem at_focus (x : ℚ) (s : ℝ) (h : s = (x : ℝ)) : AxisResult s := by
  rw [h]
  exact ⟨rat_alg x, by simp [rat_single], by simp [rat_single]⟩

theorem parameter_facts (P : Sites) (h : Valid P) (A : Plane) (ha : Best P A) :
    ∃ (s : ℝ) (u v w y : ℚ), (v ≠ 0 ∨ y ≠ 0) ∧ A = ((u : ℝ)+v*s,(w : ℝ)+y*s) ∧
      joint A = ℚ⟮s⟯ ∧ IsAlgebraic ℚ s ∧ single s ∈ ({1,2,4,6,8} : Set ℕ) ∧
      (NoQuartic → single s ≠ 4) := by
  obtain ⟨Q,t,u,v,w,y,hi,hs,ho,hb,hA,hv⟩ := normalize_sites P h A ha
  obtain ⟨a,b,hb',hcases⟩ := orbits Q t hi hs ho hb
  let s := t - a
  have he : A = (((u+v*a : ℚ) : ℝ) + v*s, ((w+y*a : ℚ) : ℝ) + y*s) := by
    rw [hA]
    dsimp [s]
    push_cast
    congr 1 <;> ring
  refine ⟨s,u+v*a,v,w+y*a,y,hv,he,by rw [he]; exact affine_joint _ _ _ _ _ hv, ?_⟩
  change AxisResult s
  rcases hcases with ⟨x,y',z,hm⟩ | ⟨k,c,z,hp,hm⟩
  · by_cases hx : s = x
    · exact at_focus x s hx
    by_cases hy : s = y'
    · exact at_focus y' s hy
    by_cases hz : s = z
    · exact at_focus z s hz
    obtain ⟨hal,hdeg⟩ := one_pair b x y' z hb' s hx hy hz hm
    exact ⟨hal, by simp [hdeg], by simp [hdeg]⟩
  · by_cases hz : s = z
    · exact at_focus z s hz
    obtain ⟨hal,⟨n,hn⟩,hpos,hle,hex⟩ := root_facts k b c hp s (eliminate k b c hp z s hz hm)
    refine ⟨hal, ?_, hex⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    omega

theorem algebraic (P : Sites) (h : Valid P) (A : Plane) (ha : Best P A) :
    IsAlgebraic ℚ A.1 ∧ IsAlgebraic ℚ A.2 ∧ FiniteDimensional ℚ (joint A) := by
  obtain ⟨s,u,v,w,y,_,he,hj,hal,_⟩ := parameter_facts P h A ha
  exact ⟨by rw [he]; exact affine_alg _ _ _ hal, by rw [he]; exact affine_alg _ _ _ hal,
    (joint_facts A s hal hj).1⟩

theorem restriction (P : Sites) (h : Valid P) (A : Plane) (ha : Best P A) :
    degree A ∈ ({1,2,4,6,8} : Set ℕ) ∧ (NoQuartic → degree A ≠ 4) := by
  obtain ⟨s,_,_,_,_,_,_,hj,hal,hd,hex⟩ := parameter_facts P h A ha
  rw [(joint_facts A s hal hj).2]
  exact ⟨hd,hex⟩

theorem coordinate_dichotomy (P : Sites) (h : Valid P) (A : Plane) (ha : Best P A) :
    (single A.1 = 1 ∨ single A.1 = degree A) ∧
    (single A.2 = 1 ∨ single A.2 = degree A) := by
  obtain ⟨s,u,v,w,y,_,he,hj,hal,_⟩ := parameter_facts P h A ha
  have dich (a b : ℚ) : single ((a:ℝ)+b*s) = 1 ∨ single ((a:ℝ)+b*s) = single s := by
    by_cases hb : b = 0
    · left; simp [hb,rat_single]
    · exact Or.inr (affine_single a b s hal hb)
  rw [(joint_facts A s hal hj).2, he]
  exact ⟨dich u v, dich w y⟩

theorem bound_if (H : NoQuartic) (P : Sites) (h : Valid P) (A : Plane) (ha : Best P A) :
    degree A ∈ ({1,2,6,8} : Set ℕ) := by
  obtain ⟨h1,h2⟩ := restriction P h A ha
  specialize h2 H
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h1 ⊢
  omega

theorem no_four_if (H : NoQuartic) (P : Sites) (h : Valid P) (A : Plane) (ha : Best P A) :
    single A.1 ≠ 4 ∧ single A.2 ≠ 4 := by
  obtain ⟨hx,hy⟩ := coordinate_dichotomy P h A ha
  have hn := (restriction P h A ha).2 H
  omega

theorem classification_if (H : NoQuartic) : spectrum = ({1,2,6,8} : Set ℕ) := by
  refine Set.Subset.antisymm ?_ lower
  rintro _ ⟨P,A,h,ha,rfl⟩
  exact bound_if H P h A ha

end FW
