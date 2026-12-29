import Definitions
import Mathlib.Tactic.ComputeDegree
import Mathlib.Algebra.Squarefree.Basic

noncomputable section
namespace FW
open Polynomial

set_option maxHeartbeats 1500000 in
theorem octic (k b c : ℚ) : (F k b c).natDegree = 8 ∧ (F k b c).leadingCoeff = -15 := by
  have hc : (F k b c).coeff 8 = -15 := by
    dsimp only [F]
    compute_degree!
  have hn : (F k b c).natDegree = 8 :=
    natDegree_eq_of_le_of_coeff_ne_zero (by dsimp only [F]; compute_degree!) (by rw [hc]; norm_num)
  exact ⟨hn, by rwa [leadingCoeff, hn]⟩

theorem octic_ne (k b c : ℚ) : F k b c ≠ 0 := by
  intro he
  have H := (octic k b c).1
  simp [he] at H

theorem shape_squarefree {f : ℚ[X]} (h : Shape f) : Squarefree f := by
  rcases h with ⟨hi, _⟩ | ⟨g,p,rfl,hg,hp,gd,pd⟩
  · exact hi.squarefree
  refine squarefree_mul_iff.mpr ⟨hg.isRelPrime_iff_not_dvd.mpr ?_, hg.squarefree, hp.squarefree⟩
  intro hd
  have he := natDegree_le_of_dvd (hg.dvd_symm hp hd) hg.ne_zero
  omega

theorem divisor_even {f : ℚ[X]} (he : ∀ p : ℚ[X], Irreducible p → p ∣ f → Even p.natDegree)
    (d : ℚ[X]) : d ∣ f → Even d.natDegree := by
  induction d using WfDvdMonoid.induction_on_irreducible with
  | zero => simp
  | unit u hu => simp [natDegree_eq_zero_of_isUnit hu]
  | mul a i ha hi ih =>
    intro hd
    rw [natDegree_mul hi.ne_zero ha]
    exact (he i hi (dvd_of_mul_right_dvd hd)).add (ih (dvd_of_mul_left_dvd hd))

private theorem dichotomy {f : ℚ[X]} (he : ∀ p : ℚ[X], p ∣ f → Even p.natDegree)
    (hn : ∀ p : ℚ[X], p ∣ f → p.natDegree ≠ 4)
    (g : ℚ[X]) (gd : g ∣ f) (hg : g ≠ 0) (nu : ¬ IsUnit g) :
    g.natDegree = 2 ∨ 6 ≤ g.natDegree := by
  obtain ⟨m,hm⟩ := he g gd
  have h := hn g gd
  by_cases h0 : g.natDegree = 0
  · obtain ⟨x, rfl⟩ := natDegree_eq_zero.mp h0
    exact (nu (isUnit_C.mpr (isUnit_iff_ne_zero.mpr (fun hx => hg (by simp [hx]))))).elim
  omega

theorem divisor_small {f : ℚ[X]} (he : ∀ p : ℚ[X], p ∣ f → Even p.natDegree)
    (hn : ∀ p : ℚ[X], p ∣ f → p.natDegree ≠ 4)
    (d : ℚ[X]) (hd : d ∣ f) (hd0 : d ≠ 0) (hu : ¬ IsUnit d) (hs : d.natDegree ≤ 6) :
    Irreducible d := by
  refine ⟨hu, ?_⟩
  rintro a b hab
  by_contra! H
  subst d
  have ha := left_ne_zero_of_mul hd0
  have hb := right_ne_zero_of_mul hd0
  have hi := dichotomy he hn a (dvd_of_mul_right_dvd hd) ha H.1
  have hj := dichotomy he hn b (dvd_of_mul_left_dvd hd) hb H.2
  have h := hn _ hd
  rw [natDegree_mul ha hb] at hs h
  omega

theorem split_octic {f : ℚ[X]} (hf : f.natDegree = 8)
    (he : ∀ p : ℚ[X], Irreducible p → p ∣ f → Even p.natDegree)
    (hn : ∀ p : ℚ[X], p ∣ f → p.natDegree ≠ 4) : Shape f := by
  by_cases hi : Irreducible f
  · exact Or.inl ⟨hi,hf⟩
  have nz : f ≠ 0 := by intro h; simp [h] at hf
  have nu : ¬ IsUnit f := fun h => by have := natDegree_eq_zero_of_isUnit h; omega
  rw [irreducible_iff] at hi
  push Not at hi
  obtain ⟨a,b,hab,na,nb⟩ := hi nu
  have hz : a*b ≠ 0 := hab ▸ nz
  have ha := left_ne_zero_of_mul hz
  have hb := right_ne_zero_of_mul hz
  have da : a ∣ f := ⟨b, hab⟩
  have db : b ∣ f := ⟨a, hab.trans (mul_comm _ _)⟩
  have ep := divisor_even he
  have h1 := dichotomy ep hn a da ha na
  have h2 := dichotomy ep hn b db hb nb
  rw [hab,natDegree_mul ha hb] at hf
  have ia := divisor_small ep hn a da ha na (by omega)
  have ib := divisor_small ep hn b db hb nb (by omega)
  right
  by_cases h : a.natDegree = 2
  · exact ⟨a,b,hab,ia,ib,h,by omega⟩
  · exact ⟨b,a,hab.trans (mul_comm _ _),ib,ia,by omega,by omega⟩
end FW
