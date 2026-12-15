import Mathlib

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace MatrixLinearNs184

open Polynomial

variable {L : Type} [Field L]

noncomputable def polyNatDegDef (G : L[X][X]) : ℕ := (Polynomial.Bivariate.swap G).natDegree

noncomputable def natDegDef_22 (G : L[X][X]) : ℕ := G.natDegree

def box (p q : ℕ) : Set L[X][X] := {G | polyNatDegDef G ≤ p ∧ natDegDef_22 G ≤ q}

def polyAbsDef (G : L[X][X]) : Set (L × L) := {z | Polynomial.evalEval z.1 z.2 G = 0}

def MatrixLinearNs232 (m : ℕ) (towerBound : L[X][X]) : Prop :=
  Irreducible towerBound ∧ 1 ≤ polyNatDegDef towerBound ∧ polyNatDegDef towerBound ≤ m ∧ 1 ≤ natDegDef_22 towerBound ∧ natDegDef_22 towerBound ≤ m

end MatrixLinearNs184
