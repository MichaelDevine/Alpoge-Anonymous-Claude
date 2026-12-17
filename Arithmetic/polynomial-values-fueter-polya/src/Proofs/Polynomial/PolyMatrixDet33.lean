module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpoly129

@[expose] public section

noncomputable section

namespace aux_sym_5167.AuxNs4236

open Polynomial Real

def polyFinsetProdDef_4 : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] (p : ℤ[X]) (n : ℕ) (α : Fin n → K), p ≠ 0 → polyProdDef_14 p α →
    (p.discr : K) = (p.leadingCoeff : K) ^ (2 * n - 2) * ∏ i, ∏ j ∈ Finset.Ioi i, (α i - α j) ^ 2

def polyMatrixDef_11 : Prop :=
  ∀ (γ : Matrix (Fin 2) (Fin 2) ℤ) (n : ℕ) (p : ℤ[X]), p.natDegree ≤ n →
    ∃ q : ℤ[X], q.natDegree ≤ n ∧ mvpolyPolyMatrixDef γ n p = q.homogenize n

def polyMatrixComplexDef_4 : Prop :=
  ∀ (p : ℤ[X]) (n : ℕ) (α : Fin n → ℂ) (γ : Matrix (Fin 2) (Fin 2) ℤ) (q : ℤ[X]),
    p ≠ 0 → polyProdDef_14 p α → q.natDegree ≤ n → mvpolyPolyMatrixDef γ n p = q.homogenize n →
      (aux_decl_136 q : ℝ) ≤ |(p.leadingCoeff : ℝ)| *
        ∏ i, (‖(γ 0 0 : ℂ) - α i * γ 1 0‖ + ‖(γ 0 1 : ℂ) - α i * γ 1 1‖)

def matrixDetDef_20 : Prop :=
  ∀ A B C : ℝ, 0 < A → 0 < 4 * A * C - B ^ 2 →
    ∃ γ : Matrix (Fin 2) (Fin 2) ℤ, γ.det = 1 ∧
      A * (γ 0 0 : ℝ) ^ 2 + B * γ 0 0 * γ 1 0 + C * (γ 1 0 : ℝ) ^ 2 ≤
        A * (γ 0 1 : ℝ) ^ 2 + B * γ 0 1 * γ 1 1 + C * (γ 1 1 : ℝ) ^ 2 ∧
      (A * (γ 0 0 : ℝ) ^ 2 + B * γ 0 0 * γ 1 0 + C * (γ 1 0 : ℝ) ^ 2) *
          (A * (γ 0 1 : ℝ) ^ 2 + B * γ 0 1 * γ 1 1 + C * (γ 1 1 : ℝ) ^ 2) ≤
        4 / 3 * (A * C - B ^ 2 / 4)

def complexNormSumDef : Prop :=
  ∀ (n : ℕ) (α : Fin n → ℂ) (c : Fin n → ℝ) (x y : ℝ),
    auxDef_1672 α c x y = (∑ i, c i) * x ^ 2 + (-2 * ∑ i, c i * (α i).re) * x * y +
      (∑ i, c i * ‖α i‖ ^ 2) * y ^ 2

def complexDef_226 : Prop :=
  ∀ (n : ℕ) (α : Fin n → ℂ) (c : Fin n → ℝ), 2 ≤ n → Function.Injective α → (∀ i, 0 < c i) →
    0 < complexNormSumDef_3 α c

def polyMatrixDetDef_4 : Prop :=
  ∀ (p : ℤ[X]) (n : ℕ) (α : Fin n → ℂ) (c : Fin n → ℝ) (γ : Matrix (Fin 2) (Fin 2) ℤ),
    2 ≤ n → p.natDegree = n → p.discr ≠ 0 → polyProdDef_14 p α → (∀ i, 0 < c i) → IsUnit γ.det →
      auxDef_1672 α c (γ 0 0) (γ 1 0) ≤ auxDef_1672 α c (γ 0 1) (γ 1 1) →
        1 ≤ (p.leadingCoeff : ℝ) ^ 2 * (∏ i, (c i)⁻¹) * auxDef_1672 α c (γ 0 0) (γ 1 0) ^ (n - 1) *
          auxDef_1672 α c (γ 0 1) (γ 1 1)

def complexNormProdDef : Prop :=
  ∀ (n : ℕ) (α : Fin n → ℂ) (c : Fin n → ℝ) (u₀ u₁ w₀ w₁ : ℝ), 1 ≤ n → (∀ i, 0 < c i) →
    ∏ i, (c i * (‖(u₀ : ℂ) - α i * u₁‖ + ‖(w₀ : ℂ) - α i * w₁‖) ^ 2) ≤
      (2 * (auxDef_1672 α c u₀ u₁ + auxDef_1672 α c w₀ w₁) / n) ^ n

def polyComplexDef_16 : Prop :=
  ∀ (p : ℤ[X]) (n : ℕ) (α : Fin n → ℂ) (c : Fin n → ℝ), 3 ≤ n → p.natDegree = n → p.discr ≠ 0 →
    polyProdDef_14 p α → (∀ i, 0 < c i) →
      ∃ q : ℤ[X], q.natDegree ≤ n ∧ polyMatrixDetDef_3 n p q ∧
        (aux_decl_136 q : ℝ) ≤ 3 ^ n * (|(p.discr : ℝ)| * complexFinsetProdDef_6 α c) ^ (1 / ((n : ℝ) - 2))

def auxDef_5554 : Prop :=
  polyFinsetProdDef_4 → polyMatrixDef_11 → polyMatrixComplexDef_4 → matrixDetDef_20 → complexNormSumDef →
    complexDef_226 → polyMatrixDetDef_4 → complexNormProdDef → polyComplexDef_16

end aux_sym_5167.AuxNs4236
