import Proofs.Upper
import Proofs.Ezero
import Proofs.Mixed
import Proofs.Curve
import Proofs.SpanEight
import Proofs.Plain
import Proofs.Middle

noncomputable section
namespace FW
open Pencil Polynomial

/-- Reversing the sign of B exchanges the two mixed cases. The cut has
signed parameters in this step. No positivity claim is made for them. -/
theorem reflected_branch {K : Type} [CommRing K] [Algebra ℚ K] [Module.Finite ℚ K]
    (hr : Module.finrank ℚ K = 4) (A B : K) (hj : (1+A^2)*(1+B^2) = 16)
    (hg : Algebra.adjoin ℚ ({A,B} : Set K) = ⊤)
    (k b c : ℚ) (hp : Params k b c) (ht : cut A B k b c = 0) :
    ¬ Dep (twisted A (-B)) := by
  have hj' : (1+A^2)*(1+(-B)^2) = 16 := by simpa using hj
  have hg' : Algebra.adjoin ℚ ({A,-B} : Set K) = ⊤ := by
    apply top_unique
    conv_lhs => rw [← hg]
    apply Algebra.adjoin_le
    intro x hx
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hx
    rcases hx with rfl|rfl
    · exact Algebra.subset_adjoin (by simp)
    · simpa using (Algebra.adjoin ℚ ({A,-x} : Set K)).neg_mem
        (Algebra.subset_adjoin (show -x ∈ ({A,-x} : Set K) by simp))
  apply no_twisted hr A (-B) hj' (span_eight hr A (-B) hj' hg') k (-c) (-b)
    (neg_ne_zero.mpr hp.2.1.ne')
  unfold cut at ht ⊢
  simp only [map_add,map_sub,map_neg] at ht ⊢
  linear_combination ht

/-- Work in the whole quotient by an arbitrary quartic divisor.
Neither primality nor reducedness of the quotient is used. -/
theorem no_quartic : NoQuartic := by
  intro k b c hp p hd h4
  obtain ⟨hfin,hr,A,B,hj,ht,hg⟩ := quartic_curve k b c hp p h4 hd
  letI : Module.Finite ℚ (AdjoinRoot p) := hfin
  have hs := span_eight hr A B hj hg
  rcases dependencies hr E0_points A B hj with h | h | h | h
  · exact no_plain hr A B hj hs k b c hp ht h
  · exact no_middle hr A B hj hs k b c hp ht h
  · exact no_twisted hr A B hj hs k b c hp.1.ne' ht h
  · exact reflected_branch hr A B hj hg k b c hp ht h

theorem factorization (k b c : ℚ) (h : Params k b c) : Shape (F k b c) :=
  split_if no_quartic k b c h

theorem bound (P : Sites) (h : Valid P) (A : Plane) (ha : Best P A) :
    degree A ∈ ({1,2,6,8} : Set ℕ) :=
  bound_if no_quartic P h A ha

theorem no_four (P : Sites) (h : Valid P) (A : Plane) (ha : Best P A) :
    single A.1 ≠ 4 ∧ single A.2 ≠ 4 :=
  no_four_if no_quartic P h A ha

theorem classification : spectrum = ({1,2,6,8} : Set ℕ) :=
  classification_if no_quartic

end FW
