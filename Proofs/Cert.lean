/-
Rabin proof construction adapted from Mathlib/Tactic/PolynomialIrred.lean.
Copyright (c) 2026 Rao Xiaojia. Released under Apache 2.0.
Only the term generator for an explicit decimal coefficient list is retained. See THIRD_PARTY.md.
-/
import Proofs.Port.Rabin

open Lean Meta Elab Term Qq Polynomial Mathlib.Tactic.Polynomial Mathlib.Tactic.PolynomialIrred

private def rabinTerm (p : ℕ) (l : List ℤ) : MetaM Expr := do
  let prim : Q(coeffGcd $l = 1) := (q(Eq.refl 1) : Expr)
  match ← proveRabin p l prim with
  | .ok e => return e
  | .error err => throwError "{err}"

/-- Explicit coefficient list and prime. Only generates a proof term, checked by Lean. -/
elab "rabin_proof " p:num coeffs:str : term => do
  let l ← (coeffs.getString.splitOn " ").mapM fun a =>
    match a.toInt? with
    | some z => pure z
    | none => throwError "integer coefficient expected"
  rabinTerm p.getNat l
