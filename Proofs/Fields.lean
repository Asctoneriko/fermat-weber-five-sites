import Definitions
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic

noncomputable section
namespace FW
open IntermediateField

theorem rat_alg (a : ℚ) : IsAlgebraic ℚ (a : ℝ) := by
  simpa using (isAlgebraic_algebraMap (A := ℝ) a)

theorem rat_single (a : ℚ) : single (a : ℝ) = 1 := by
  rw [single, ← adjoin.finrank (rat_alg a).isIntegral, IntermediateField.finrank_eq_one_iff]
  exact le_bot_iff.mp (adjoin_simple_le_iff.mpr (by simpa using
    ((⊥ : IntermediateField ℚ ℝ).algebraMap_mem a)))

theorem affine_alg (a b : ℚ) (t : ℝ) (ht : IsAlgebraic ℚ t) :
    IsAlgebraic ℚ ((a : ℝ) + b*t) :=
  (rat_alg a).add ((rat_alg b).mul ht)

private theorem rmem (K : IntermediateField ℚ ℝ) (a : ℚ) : (a : ℝ) ∈ K := by
  simpa using K.algebraMap_mem a

theorem affine_mem (K : IntermediateField ℚ ℝ) (a b : ℚ) (t : ℝ) (ht : t ∈ K) :
    (a : ℝ) + b*t ∈ K :=
  K.add_mem (rmem K a) (K.mul_mem (rmem K b) ht)

theorem recover (K : IntermediateField ℚ ℝ) (a b : ℚ) (t : ℝ) (hb : b ≠ 0)
    (ht : (a : ℝ) + b*t ∈ K) : t ∈ K := by
  have hb' : (b : ℝ) ≠ 0 := by exact_mod_cast hb
  have h := K.div_mem (K.sub_mem ht (rmem K a)) (rmem K b)
  simpa [hb', mul_comm (b : ℝ) t] using h

theorem affine_field (a b : ℚ) (t : ℝ) (hb : b ≠ 0) :
    ℚ⟮(a : ℝ) + b*t⟯ = ℚ⟮t⟯ :=
  le_antisymm (adjoin_simple_le_iff.mpr (affine_mem _ a b t (mem_adjoin_simple_self ℚ t)))
    (adjoin_simple_le_iff.mpr (recover _ a b t hb (mem_adjoin_simple_self ℚ _)))

theorem affine_single (a b : ℚ) (t : ℝ) (ht : IsAlgebraic ℚ t) (hb : b ≠ 0) :
    single ((a : ℝ) + b*t) = single t := by
  rw [single, single, ← adjoin.finrank (affine_alg a b t ht).isIntegral,
    ← adjoin.finrank ht.isIntegral, affine_field a b t hb]

theorem affine_joint (a b c d : ℚ) (t : ℝ) (h : b ≠ 0 ∨ d ≠ 0) :
    joint ((a : ℝ)+b*t,(c : ℝ)+d*t) = ℚ⟮t⟯ := by
  apply le_antisymm
  · apply adjoin_le_iff.mpr
    intro x hx
    change x ∈ ({(a : ℝ)+b*t,(c : ℝ)+d*t} : Set ℝ) at hx
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl
    · exact affine_mem _ a b t (mem_adjoin_simple_self ℚ t)
    · exact affine_mem _ c d t (mem_adjoin_simple_self ℚ t)
  · apply adjoin_simple_le_iff.mpr
    rcases h with hb | hd
    · exact recover _ a b t hb (subset_adjoin ℚ _ (by simp))
    · exact recover _ c d t hd (subset_adjoin ℚ _ (by simp))

theorem axis_joint (t : ℝ) : joint (t,0) = ℚ⟮t⟯ := by
  simpa using affine_joint 0 1 0 0 t (by norm_num)

theorem joint_facts (A : Plane) (t : ℝ) (ht : IsAlgebraic ℚ t) (hj : joint A = ℚ⟮t⟯) :
    FiniteDimensional ℚ (joint A) ∧ degree A = single t := by
  unfold degree single
  rw [hj]
  exact ⟨adjoin.finiteDimensional ht.isIntegral, adjoin.finrank ht.isIntegral⟩

end FW
