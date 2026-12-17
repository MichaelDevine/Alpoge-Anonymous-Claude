module
public import Proofs.Polynomial.PolyMatrixDet33

@[expose] public section

noncomputable section

namespace aux_sym_5167.AuxNs4236

open Polynomial Real ComplexConjugate

def polyDef_136 : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] (p : ℤ[X]) (n : ℕ) (α : Fin n → K), p.natDegree = n →
    p.discr ≠ 0 → polyProdDef_14 p α → Function.Injective α

def polyComplexDef_3 : Prop :=
  ∀ (p : ℤ[X]) (n : ℕ) (α : Fin n → ℂ), p ≠ 0 → polyProdDef_14 p α → Function.Injective α →
    ∃ σ : Equiv.Perm (Fin n), ∀ i, α (σ i) = conj (α i)

def complexNormExpDef_6 : Prop :=
  ∀ (n : ℕ) (α : Fin n → ℂ) (σ : Equiv.Perm (Fin n)) (M : ℝ), 3 ≤ n → 0 ≤ M →
    Function.Injective α → (∀ i, α (σ i) = conj (α i)) →
    (∀ i j k l : Fin n, i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l →
      ‖auxDef_7984 (α i) (α j) (α k) (α l)‖ ≤ exp M) →
    ∃ (c : Fin n → ℝ) (s : ℝ), 0 < s ∧ (∀ i, 0 < c i) ∧ (∀ i, c (σ i) = c i) ∧
      ∀ i j, i ≠ j → exp (-2 * M) ≤ s * aux_sym_2299 α c i j ∧ s * aux_sym_2299 α c i j ≤ exp (2 * M)

def complexDef_587 : Prop :=
  ∀ (n : ℕ) (α : Fin n → ℂ) (σ : Equiv.Perm (Fin n)) (c : Fin n → ℝ) (E : ℝ),
    (∀ i, α (σ i) = conj (α i)) → (∀ i, 0 < c i) → (∀ i, c (σ i) = c i) → 0 ≤ E →
      (∀ i j, i ≠ j → aux_sym_2299 α c i j ≤ E) → complexNormSumDef_3 α c ≤ (n : ℝ) ^ 2 * E

def polyComplexNormDef_12 : Prop :=
  ∀ (p : ℤ[X]) (n : ℕ) (α : Fin n → ℂ) (M : ℝ), 3 ≤ n → p.natDegree = n → p.discr ≠ 0 →
    polyProdDef_14 p α → 0 ≤ M →
    (∀ i j k l : Fin n, i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l →
      ‖auxDef_7984 (α i) (α j) (α k) (α l)‖ ≤ exp M) →
    ∃ q : ℤ[X], q.natDegree ≤ n ∧ polyMatrixDetDef_3 n p q ∧ (aux_decl_136 q : ℝ) ≤ expDef_16 n M p.discr

def auxDef_2768 : Prop :=
  polyComplexDef_16 → polyDef_136 → polyComplexDef_3 → complexNormExpDef_6 → complexDef_587 → complexDef_226 →
    polyComplexNormDef_12

end aux_sym_5167.AuxNs4236
