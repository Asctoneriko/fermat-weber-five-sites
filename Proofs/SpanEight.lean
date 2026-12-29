import Definitions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Eight sections span the quartic algebra
Multiplication by either generator takes the first four sections into the
proposed span. If their span has dimension at most two, the curve equation
forces the whole algebra into that same span.
-/
noncomputable section
namespace FW
open Submodule Module
namespace Eight
variable {K : Type} [CommRing K] [Algebra ℚ K] {A B : K}

private theorem generates (M : Submodule ℚ K) (h1 : 1 ∈ M)
    (htop : Algebra.adjoin ℚ ({A,B} : Set K) = ⊤)
    (ha : ∀ x ∈ M, A*x ∈ M) (hb : ∀ x ∈ M, B*x ∈ M) : M = ⊤ := by
  apply top_unique
  intro x hx₀
  clear hx₀
  have hx : x ∈ Algebra.adjoin ℚ ({A,B} : Set K) := by rw [htop]; trivial
  have hmul : ∀ y ∈ M, x*y ∈ M := by
    induction hx using Algebra.adjoin_induction with
    | mem x hx =>
      simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hx
      rcases hx with rfl|rfl
      · exact ha
      · exact hb
    | algebraMap r =>
      intro y hy
      rw [← Algebra.smul_def]
      exact M.smul_mem _ hy
    | add x z _ _ ix iz =>
      intro y hy
      rw [add_mul]
      exact M.add_mem (ix y hy) (iz y hy)
    | mul x z _ _ ix iz =>
      intro y hy
      rw [mul_assoc]
      exact ix _ (iz y hy)
  simpa only [mul_one] using hmul 1 h1

private theorem scalar (M : Submodule ℚ K) (h1 : 1 ∈ M) (hb : B ∈ M)
    (htop : Algebra.adjoin ℚ ({A,B} : Set K) = ⊤)
    (hj : (1+A^2)*(1+B^2)=16) (ha : A ∈ span ℚ ({1} : Set K)) :
    M = ⊤ := by
  obtain ⟨r,hr⟩ := mem_span_singleton.mp ha
  rw [← Algebra.algebraMap_eq_smul_one] at hr
  let N := span ℚ ({1,B} : Set K)
  have ho : 1 ∈ N := subset_span (by simp)
  have hn : B ∈ N := subset_span (by simp)
  have hbb : B*B ∈ N := by
    let t : ℚ := 1+r^2
    have ht : t ≠ 0 := by unfold t; positivity
    have hs : t • (1+B^2) = (16:K) := by
      rw [Algebra.smul_def]
      unfold t
      rw [map_add,map_one,map_pow,hr]
      exact hj
    have h16 : (16:K) ∈ N := by
      simpa only [Algebra.smul_def,map_ofNat,mul_one] using N.smul_mem (16:ℚ) ho
    have hmem := N.smul_mem t⁻¹ (hs.symm ▸ h16 : t • (1+B^2) ∈ N)
    rw [inv_smul_smul₀ ht] at hmem
    simpa only [add_sub_cancel_left,sq] using N.sub_mem hmem ho
  have hnTop : N = ⊤ := by
    apply generates N ho htop
    · intro x hx
      rw [← hr,← Algebra.smul_def]
      exact N.smul_mem r hx
    · intro x hx
      obtain ⟨u,v,rfl⟩ := mem_span_pair.mp hx
      rw [mul_add,mul_smul_comm,mul_smul_comm,mul_one]
      exact N.add_mem (N.smul_mem u hn) (N.smul_mem v hbb)
  apply top_unique
  rw [← hnTop]
  exact span_le.mpr (by rintro x (rfl|hx); exact h1; rw [Set.mem_singleton_iff] at hx; exact hx ▸ hb)

variable [Module.Finite ℚ K]

private theorem two_generators (M : Submodule ℚ K) (h1 : 1 ∈ M)
    (ha : A ∈ M) (hb : B ∈ M) (hab : A*B ∈ M)
    (hA : A ∉ span ℚ ({1} : Set K)) (hd : finrank ℚ M ≤ 2) :
    ∀ x ∈ M, B*x ∈ M := by
  have hn : (1:K) ≠ 0 := by
    intro he
    have h0 : A = 0 := by rw [←one_mul A,he,zero_mul]
    exact hA (by rw [h0]; exact zero_mem _)
  have hlt : span ℚ ({1} : Set K) < span ℚ ({1,A} : Set K) := by
    refine lt_of_le_not_ge (span_mono (by simp)) ?_
    intro h
    exact hA (h (subset_span (by simp)))
  have hdim := Submodule.finrank_lt_finrank_of_lt hlt
  rw [finrank_span_singleton hn] at hdim
  have heq : span ℚ ({1,A} : Set K) = M :=
    Submodule.eq_of_le_of_finrank_le (span_le.mpr (by rintro x (rfl|hx); exact h1; rw [Set.mem_singleton_iff] at hx; exact hx ▸ ha)) (by omega)
  intro x hx
  rw [← heq] at hx
  obtain ⟨u,v,rfl⟩ := mem_span_pair.mp hx
  rw [mul_add,mul_smul_comm,mul_smul_comm,mul_one,mul_comm B A]
  exact M.add_mem (M.smul_mem u hb) (M.smul_mem v hab)

omit [Module.Finite ℚ K] in
private theorem closed (M : Submodule ℚ K)
    (ha : A ∈ M) (hab : A*B ∈ M)
    (haa : A^2 ∈ M) (haab : A^2*B ∈ M) :
    ∀ x ∈ span ℚ ({1,A,B,A*B} : Set K), A*x ∈ M := by
  intro x hx
  induction hx using Submodule.span_induction with
  | mem y hy =>
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hy
    rcases hy with rfl|rfl|rfl|rfl
    · rwa [mul_one]
    · rwa [← sq]
    · exact hab
    · rwa [← mul_assoc,← sq]
  | zero => rw [mul_zero]; exact zero_mem _
  | add x y _ _ hx hy => rw [mul_add]; exact M.add_mem hx hy
  | smul a x _ hx => rw [mul_smul_comm]; exact M.smul_mem a hx
end Eight

open Eight

theorem span_eight {K : Type} [CommRing K] [Algebra ℚ K] [Module.Finite ℚ K]
    (h4 : Module.finrank ℚ K = 4) (A B : K) (hj : (1+A^2)*(1+B^2)=16)
    (htop : Algebra.adjoin ℚ ({A,B} : Set K) = ⊤) :
    Submodule.span ℚ (Set.range (![1,A,B,A*B,A^2,B^2,A^2*B,A*B^2] : Fin 8 → K)) = ⊤ := by
  let v := (![1,A,B,A*B,A^2,B^2,A^2*B,A*B^2] : Fin 8 → K)
  let E := span ℚ (Set.range v)
  have hv (i : Fin 8) : v i ∈ E := subset_span ⟨i,rfl⟩
  let M := span ℚ ({1,A,B,A*B} : Set K)
  have h1 : 1 ∈ M := subset_span (by simp)
  have ha : A ∈ M := subset_span (by simp)
  have hb : B ∈ M := subset_span (by simp)
  have hab : A*B ∈ M := subset_span (by simp)
  have hle : M ≤ E := by
    apply span_le.mpr
    intro x hx
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hx
    rcases hx with rfl|rfl|rfl|rfl
    · exact hv 0
    · exact hv 1
    · exact hv 2
    · exact hv 3
  change E = ⊤
  by_contra hne
  have hcontra (he : M = ⊤) : False := hne (top_unique (by rwa [he] at hle))
  have hlt : M < E := by
    refine lt_of_le_not_ge hle fun hem => hcontra ?_
    apply generates M h1 htop
    · exact closed M ha hab (hem (hv 4)) (hem (hv 6))
    · have h' : M = span ℚ ({1,B,A,B*A} : Set K) := by
        unfold M
        rw [mul_comm B A, Set.insert_comm B A]
      intro x hx
      rw [h'] at hx
      exact closed M hb (by rwa [mul_comm]) (hem (hv 5))
        (by rw [mul_comm]; exact hem (hv 7)) x hx
  have ht := Submodule.finrank_lt_finrank_of_lt (lt_top_iff_ne_top.mpr hne)
  rw [finrank_top,h4] at ht
  have hd : finrank ℚ M ≤ 2 := by
    have := Submodule.finrank_lt_finrank_of_lt hlt
    omega
  by_cases hA : A ∈ span ℚ ({1} : Set K)
  · exact hcontra (scalar M h1 hb htop hj hA)
  by_cases hB : B ∈ span ℚ ({1} : Set K)
  · exact hcontra (scalar M h1 ha (by rwa [Set.pair_comm]) (by rwa [mul_comm]) hB)
  exact hcontra (generates M h1 htop
    (two_generators M h1 hb ha (by rwa [mul_comm]) hB hd)
    (two_generators M h1 ha hb hab hA hd))
end FW
