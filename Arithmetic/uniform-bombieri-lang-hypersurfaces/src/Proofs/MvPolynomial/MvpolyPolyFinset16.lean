import Proofs.MvPolynomial.MvpolyEval7
set_option autoImplicit false

namespace AuxNs6474
open AuxNs

def AuxNs32 (σ : ℕ) (a : aux_sym_7787) : Prop :=
  ∃ p : Polynomial ℤ, p ≠ 0 ∧ p.natDegree ≤ σ ∧ (∀ i, (p.coeff i).natAbs ≤ σ) ∧ Polynomial.aeval a p = 0

structure AuxStruct29 (σ : ℕ) (ι : Type) [Fintype ι] [DecidableEq ι] where
  d : ι → ℕ
  f : ∀ i, AuxNs1847 1 (d i)
  x : ι → Fin 2 → aux_sym_7787
  W : Set (MvPolynomial (ι × Fin 2) aux_sym_7787)
  card : Fintype.card ι ≤ σ
  deg : ∀ i, 2 ≤ d i ∧ d i ≤ σ
  map : ∀ i j m, AuxNs32 σ (((f i).F j).coeff m)
  point : ∀ i, x i ≠ 0 ∧ ∀ j, AuxNs32 σ (x i j)
  aux_sym_4531 : ∀ A ∈ W, ∀ i, ∃ m : ℕ, A.IsWeightedHomogeneous (fun p => if p.1 = i then 1 else 0) m
  eqns : ∀ A ∈ W, A.totalDegree ≤ σ ∧ ∀ m, AuxNs32 σ (A.coeff m)

def AuxStruct29.mvpolyEvalDef_15 {σ : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] (D : AuxStruct29 σ ι) : Set (ι → ℕ) :=
  {n | ∀ A ∈ D.W, MvPolynomial.eval (fun p => (D.f p.1).aux_decl_327 (D.x p.1) (n p.1) p.2) A = 0}

def AuxStruct11 : Prop := ∀ (σ : ℕ) (ι : Type) [Fintype ι] [DecidableEq ι] (D : AuxStruct29 σ ι) (n : ℕ), ack 20 σ ≤ n →
  ((fun _ => n) ∈ D.mvpolyEvalDef_15 ↔ (fun _ => n + (ack 20 σ).factorial) ∈ D.mvpolyEvalDef_15)

def auxDef_12235 : Prop := ∀ (σ : ℕ) (ι : Type) [Fintype ι] [DecidableEq ι] (D : AuxStruct29 σ ι), ∀ n ∈ D.mvpolyEvalDef_15,
  ∃ (n₀ : ι → ℕ) (V : Finset (ι → ℕ)), (∀ i, n₀ i ≤ ack 30 σ) ∧ (∀ v ∈ V, ∀ i, v i ≤ ack 30 σ) ∧
    (∀ v ∈ V, ∀ v' ∈ V, v ≠ v' → ∀ i, v i = 0 ∨ v' i = 0) ∧ n ∈ AuxNs5292.aux_decl_194 n₀ V ∧ AuxNs5292.aux_decl_194 n₀ V ⊆ D.mvpolyEvalDef_15

end AuxNs6474
