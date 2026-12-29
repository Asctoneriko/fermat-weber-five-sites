import Proofs.Pent
import Proofs.Selections
import Proofs.Fields
import Proofs.Cases

noncomputable section
namespace FW
open Polynomial

theorem realize (b : ℚ) (n : ℕ) (I : ℝ → Prop) (hb : 0 < b)
    (hz : IntegralSites (pent b)) (t : ℝ) (hi : I t)
    (hm : ∀ r, axisLoss 8 b b (-1) t ≤ axisLoss 8 b b (-1) r)
    (hd : IsAlgebraic ℚ t ∧ single t = n) : Realizes b n I := by
  obtain ⟨hfin, hj⟩ := joint_facts _ t hd.1 (axis_joint t)
  exact ⟨pent_valid b hb, pent_ccw b hb, hz, t, hi, pent_best b hb t hm, hfin, hd.1,
    hj.trans hd.2, hd.2⟩

theorem example1 : Realizes 20 1 (fun t => t = -1) := by
  obtain ⟨t, ht, hm⟩ := select1
  refine realize _ _ _ (by norm_num) (by simpa using pent_integer 20) t ht (by simpa using hm) ?_
  rw [ht]
  exact ⟨by simpa using rat_alg (-1), by simpa using rat_single (-1)⟩

theorem example2 : Realizes 3 2 (fun t => t = 4 - Real.sqrt 7 ∧ 1 < t ∧ t < 2) := by
  obtain ⟨t, ht, hm⟩ := select2
  exact realize _ _ _ (by norm_num) (by simpa using pent_integer 3) t ht
    (by simpa using hm) (case2 t ht.1)

theorem example6 : Realizes 7 6 (fun t => 1 < t ∧ t < 2) := by
  obtain ⟨t, ht, hm⟩ := select6
  have hr := eliminate 8 7 7 (by norm_num [Params]) (-1) t (by linarith [ht.1]) (by simpa using hm)
  exact realize _ _ _ (by norm_num) (by simpa using pent_integer 7) t ht
    (by simpa using hm) (case6 t ht.1 ht.2 hr)

theorem octic_pentagon : Realizes 1 8 (fun t => 0 < t ∧ t < 1) := by
  obtain ⟨t, ht, hm⟩ := select8
  have hr := eliminate 8 1 1 (by norm_num [Params]) (-1) t (by linarith [ht.1]) (by simpa using hm)
  exact realize _ _ _ (by norm_num) (by simpa using pent_integer 1) t ht
    (by simpa using hm) (case8 t hr)

theorem realized_mem {b : ℚ} {n : ℕ} {I : ℝ → Prop} (h : Realizes b n I) :
    n ∈ spectrum := by
  obtain ⟨hv, _, _, t, _, hm, _, _, hd, _⟩ := h
  exact ⟨_, _, hv, hm, hd⟩

theorem lower : ({1,2,6,8} : Set ℕ) ⊆ spectrum := by
  intro n hn
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hn
  rcases hn with rfl | rfl | rfl | rfl
  · exact realized_mem example1
  · exact realized_mem example2
  · exact realized_mem example6
  · exact realized_mem octic_pentagon

end FW
