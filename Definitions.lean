import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.FieldTheory.IntermediateField.Adjoin.Defs
import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.IntermediateValue

noncomputable section
namespace FW
open Polynomial

abbrev Plane := ℝ × ℝ
abbrev Sites := Fin 5 → ℚ × ℚ

def pt (P : Sites) (i : Fin 5) : Plane := ((P i).1, (P i).2)
def ed (A B : Plane) : ℝ := Real.sqrt ((A.1 - B.1)^2 + (A.2 - B.2)^2)
def loss (P : Sites) (A : Plane) : ℝ := ∑ i, ed A (pt P i)
def Best (P : Sites) (A : Plane) : Prop := ∀ B : Plane, loss P A ≤ loss P B
def cross (A B D : Plane) : ℝ :=
  (B.1 - A.1) * (D.2 - A.2) - (B.2 - A.2) * (D.1 - A.1)
def Spans (P : Sites) : Prop :=
  ∀ A B : Plane, A ≠ B → ∃ i, cross A B (pt P i) ≠ 0

/-- Reflection in u x + v y = d. The displacement is normal and
the midpoint lies on the line, including when the displacement is zero. -/
def Mirrors (u v d : ℝ) (A B : Plane) : Prop :=
  v * (B.1 - A.1) = u * (B.2 - A.2) ∧
  u * (A.1 + B.1) + v * (A.2 + B.2) = 2 * d
def Symm (P : Sites) : Prop :=
  ∃ u v d : ℝ, 0 < u^2 + v^2 ∧ ∃ σ : Equiv.Perm (Fin 5),
    ∀ i, Mirrors u v d (pt P i) (pt P (σ i))
def Valid (P : Sites) : Prop := Function.Injective P ∧ Spans P ∧ Symm P

def joint (A : Plane) := IntermediateField.adjoin ℚ ({A.1, A.2} : Set ℝ)
def degree (A : Plane) := Module.finrank ℚ (joint A)
def single (t : ℝ) := (minpoly ℚ t).natDegree
def spectrum : Set ℕ := {n | ∃ (P : Sites) (A : Plane), Valid P ∧ Best P A ∧ degree A = n}
def IntegralSites (P : Sites) : Prop :=
  ∀ i, ∃ x y : ℤ, P i = ((x : ℚ), (y : ℚ))
def StrictCCW (P : Sites) : Prop :=
  ∀ i j : Fin 5, j ≠ i → j ≠ i + 1 → 0 < cross (pt P i) (pt P (i + 1)) (pt P j)
def pent (b : ℚ) : Sites := ![(-1,0),(0,-b),(8,-b),(8,b),(0,b)]
def Realizes (b : ℚ) (n : ℕ) (I : ℝ → Prop) : Prop :=
  Valid (pent b) ∧ StrictCCW (pent b) ∧ IntegralSites (pent b) ∧
    ∃ t : ℝ, I t ∧ Best (pent b) (t,0) ∧ FiniteDimensional ℚ (joint (t,0)) ∧
      IsAlgebraic ℚ t ∧ degree (t,0) = n ∧ single t = n

def F (k b c : ℚ) : ℚ[X] :=
  let q := X^2 + C b^2
  let r := (X - C k)^2 + C c^2
  let u := 4 * X^2 * r
  let v := 4 * (X - C k)^2 * q
  let w := q * r
  (u + v - w)^2 - 4 * u * v
def Params (k b c : ℚ) : Prop := 0 < b ∧ 0 < c ∧ (k ≠ 0 ∨ b ≠ c)
def Shape (f : ℚ[X]) : Prop :=
  (Irreducible f ∧ f.natDegree = 8) ∨
  ∃ g h : ℚ[X], f = g * h ∧ Irreducible g ∧ Irreducible h ∧
    g.natDegree = 2 ∧ h.natDegree = 6

def S (k b c t : ℝ) : ℝ :=
  t / Real.sqrt (t^2 + b^2) + (t-k) / Real.sqrt ((t-k)^2 + c^2)
def axisLoss (k b c z t : ℝ) : ℝ :=
  |t-z| + 2 * Real.sqrt (t^2 + b^2) + 2 * Real.sqrt ((t-k)^2 + c^2)
end FW
