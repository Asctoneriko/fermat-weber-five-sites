import Definitions
noncomputable section
namespace FW
open Polynomial

theorem unique (P : Sites) (h : Valid P) : ∃! A, Best P A := by sorry

theorem on_axis (P : Sites) (h : Valid P) (A : Plane) (ha : Best P A)
    (u v d : ℝ) (hn : 0 < u^2 + v^2) (σ : Equiv.Perm (Fin 5))
    (hs : ∀ i, Mirrors u v d (pt P i) (pt P (σ i))) :
    u * A.1 + v * A.2 = d := by sorry

theorem algebraic (P : Sites) (h : Valid P) (A : Plane) (ha : Best P A) :
    IsAlgebraic ℚ A.1 ∧ IsAlgebraic ℚ A.2 ∧ FiniteDimensional ℚ (joint A) := by sorry

theorem bound (P : Sites) (h : Valid P) (A : Plane) (ha : Best P A) :
    degree A ∈ ({1,2,6,8} : Set ℕ) := by sorry

theorem no_four (P : Sites) (h : Valid P) (A : Plane) (ha : Best P A) :
    single A.1 ≠ 4 ∧ single A.2 ≠ 4 := by sorry

theorem example1 : Realizes 20 1 (fun t => t = -1) := by sorry

theorem example2 : Realizes 3 2 (fun t => t = 4 - Real.sqrt 7 ∧ 1 < t ∧ t < 2) := by sorry

theorem example6 : Realizes 7 6 (fun t => 1 < t ∧ t < 2) := by sorry

theorem example8 : Realizes 1 8 (fun t => 0 < t ∧ t < 1) := by sorry

theorem lower : ({1,2,6,8} : Set ℕ) ⊆ spectrum := by sorry

theorem classification : spectrum = ({1,2,6,8} : Set ℕ) := by sorry

theorem octic (k b c : ℚ) : (F k b c).natDegree = 8 ∧ (F k b c).leadingCoeff = -15 := by sorry

theorem factorization (k b c : ℚ) (h : Params k b c) : Shape (F k b c) := by sorry

theorem squarefree (k b c : ℚ) (h : Params k b c) : Squarefree (F k b c) := by sorry

theorem focal (k b c z : ℝ) (hb : 0 < b) (hc : 0 < c) :
    (∀ x, axisLoss k b c z z ≤ axisLoss k b c z x) ↔ |S k b c z| ≤ 1/2 := by sorry

theorem nonfocal (k b c z t : ℝ) (hb : 0 < b) (hc : 0 < c) (ht : t ≠ z) :
    (∀ x, axisLoss k b c z t ≤ axisLoss k b c z x) ↔
    ((z < t ∧ S k b c t = -1/2) ∨ (t < z ∧ S k b c t = 1/2)) := by sorry

theorem eliminate (k b c : ℚ) (h : Params k b c) (z t : ℝ) (ht : t ≠ z)
    (hm : ∀ x, axisLoss k b c z t ≤ axisLoss k b c z x) :
    aeval t (F k b c) = 0 := by sorry

end FW
