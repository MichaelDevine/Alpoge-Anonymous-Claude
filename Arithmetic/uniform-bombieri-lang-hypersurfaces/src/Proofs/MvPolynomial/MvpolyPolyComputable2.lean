import Proofs.IntermediateField.IntermediateFieldMvpolyMatrix14
set_option autoImplicit false

namespace AuxNs1903
open AuxNs

def AuxNs32 (σ : ℕ) (a : aux_sym_7787) : Prop :=
  ∃ p : Polynomial ℤ, p ≠ 0 ∧ p.natDegree ≤ σ ∧ (∀ i, (p.coeff i).natAbs ≤ σ) ∧ Polynomial.aeval a p = 0

structure AuxStruct29 (σ : ℕ) where
  N : ℕ
  d : ℕ
  f : AuxNs1847 N d
  x : Fin (N + 1) → aux_sym_7787
  W : Set (MvPolynomial (Fin (N + 1)) aux_sym_7787)
  dim : N ≤ σ
  deg : 2 ≤ d ∧ d ≤ σ
  map : ∀ j m, AuxNs32 σ ((f.F j).coeff m)
  point : x ≠ 0 ∧ ∀ j, AuxNs32 σ (x j)
  aux_sym_4531 : mvpolyDef_245 W
  eqns : ∀ A ∈ W, A.totalDegree ≤ σ ∧ ∀ m, AuxNs32 σ (A.coeff m)

def auxDef_186 (G : ℕ → ℕ) : Prop := ∀ (σ : ℕ) (D : AuxStruct29 σ) (n : ℕ), G σ ≤ n →
  (n ∈ D.f.mvpolyEvalDef_15 D.x D.W ↔ n + (G σ).factorial ∈ D.f.mvpolyEvalDef_15 D.x D.W)

def AuxNs2938 : Prop := ∃ G : ℕ → ℕ, Computable G ∧ auxDef_186 G

end AuxNs1903
