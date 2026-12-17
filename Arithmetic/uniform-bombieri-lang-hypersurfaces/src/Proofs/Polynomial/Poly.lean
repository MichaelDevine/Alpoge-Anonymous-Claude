import Mathlib

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace AuxNs604

open Polynomial

variable {L : Type} [Field L]

noncomputable def aux_decl_550 (G : L[X][X]) : ℕ := (Polynomial.Bivariate.swap G).natDegree

noncomputable def polyDef_208 (G : L[X][X]) : ℕ := G.natDegree

def box (p q : ℕ) : Set L[X][X] := {G | aux_decl_550 G ≤ p ∧ polyDef_208 G ≤ q}

def auxDef_3113 (G : L[X][X]) : Set (L × L) := {z | Polynomial.evalEval z.1 z.2 G = 0}

def AuxNs699 (m : ℕ) (aux_sym_1797 : L[X][X]) : Prop :=
  Irreducible aux_sym_1797 ∧ 1 ≤ aux_decl_550 aux_sym_1797 ∧ aux_decl_550 aux_sym_1797 ≤ m ∧ 1 ≤ polyDef_208 aux_sym_1797 ∧ polyDef_208 aux_sym_1797 ≤ m

end AuxNs604
