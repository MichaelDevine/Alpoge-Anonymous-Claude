module
public import Proofs.ArtinGalois.ArtinGaloisNs1944Height2

@[expose] public section

noncomputable section

namespace Arithmetic2.ArtinGaloisNs1944

open Polynomial Real

def DiscrProdStruct : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] (p : ℤ[X]) (n : ℕ) (α : Fin n → K), p ≠ 0 → IsProdEqPred16 p α →
    (p.discr : K) = (p.leadingCoeff : K) ^ (2 * n - 2) * ∏ i, ∏ j ∈ Finset.Ioi i, (α i - α j) ^ 2

def IsMatrixNatDegExistsPred : Prop :=
  ∀ (γ : Matrix (Fin 2) (Fin 2) ℤ) (n : ℕ) (p : ℤ[X]), p.natDegree ≤ n →
    ∃ q : ℤ[X], q.natDegree ≤ n ∧ mvpolyPolyMatrixDef_2 γ n p = q.homogenize n

def IsMatrixNatDegNormNeZeroPred : Prop :=
  ∀ (p : ℤ[X]) (n : ℕ) (α : Fin n → ℂ) (γ : Matrix (Fin 2) (Fin 2) ℤ) (q : ℤ[X]),
    p ≠ 0 → IsProdEqPred16 p α → q.natDegree ≤ n → mvpolyPolyMatrixDef_2 γ n p = q.homogenize n →
      (height_2 q : ℝ) ≤ |(p.leadingCoeff : ℝ)| *
        ∏ i, (‖(γ 0 0 : ℂ) - α i * γ 1 0‖ + ‖(γ 0 1 : ℂ) - α i * γ 1 1‖)

def IsMatrixDetExistsPred36 : Prop :=
  ∀ A B C : ℝ, 0 < A → 0 < 4 * A * C - B ^ 2 →
    ∃ γ : Matrix (Fin 2) (Fin 2) ℤ, γ.det = 1 ∧
      A * (γ 0 0 : ℝ) ^ 2 + B * γ 0 0 * γ 1 0 + C * (γ 1 0 : ℝ) ^ 2 ≤
        A * (γ 0 1 : ℝ) ^ 2 + B * γ 0 1 * γ 1 1 + C * (γ 1 1 : ℝ) ^ 2 ∧
      (A * (γ 0 0 : ℝ) ^ 2 + B * γ 0 0 * γ 1 0 + C * (γ 1 0 : ℝ) ^ 2) *
          (A * (γ 0 1 : ℝ) ^ 2 + B * γ 0 1 * γ 1 1 + C * (γ 1 1 : ℝ) ^ 2) ≤
        4 / 3 * (A * C - B ^ 2 / 4)

def IsNormSumEqPred : Prop :=
  ∀ (n : ℕ) (α : Fin n → ℂ) (c : Fin n → ℝ) (x y : ℝ),
    normSumDef α c x y = (∑ i, c i) * x ^ 2 + (-2 * ∑ i, c i * (α i).re) * x * y +
      (∑ i, c i * ‖α i‖ ^ 2) * y ^ 2

def IsInjLePred2 : Prop :=
  ∀ (n : ℕ) (α : Fin n → ℂ) (c : Fin n → ℝ), 2 ≤ n → Function.Injective α → (∀ i, 0 < c i) →
    0 < normSumDef_8 α c

def IsDiscrMatrixDetNeZeroPred : Prop :=
  ∀ (p : ℤ[X]) (n : ℕ) (α : Fin n → ℂ) (c : Fin n → ℝ) (γ : Matrix (Fin 2) (Fin 2) ℤ),
    2 ≤ n → p.natDegree = n → p.discr ≠ 0 → IsProdEqPred16 p α → (∀ i, 0 < c i) → IsUnit γ.det →
      normSumDef α c (γ 0 0) (γ 1 0) ≤ normSumDef α c (γ 0 1) (γ 1 1) →
        1 ≤ (p.leadingCoeff : ℝ) ^ 2 * (∏ i, (c i)⁻¹) * normSumDef α c (γ 0 0) (γ 1 0) ^ (n - 1) *
          normSumDef α c (γ 0 1) (γ 1 1)

def IsNormProdLePred : Prop :=
  ∀ (n : ℕ) (α : Fin n → ℂ) (c : Fin n → ℝ) (u₀ u₁ w₀ w₁ : ℝ), 1 ≤ n → (∀ i, 0 < c i) →
    ∏ i, (c i * (‖(u₀ : ℂ) - α i * u₁‖ + ‖(w₀ : ℂ) - α i * w₁‖) ^ 2) ≤
      (2 * (normSumDef α c u₀ u₁ + normSumDef α c w₀ w₁) / n) ^ n

def IsDiscrNatDegAbsExistsPred2 : Prop :=
  ∀ (p : ℤ[X]) (n : ℕ) (α : Fin n → ℂ) (c : Fin n → ℝ), 3 ≤ n → p.natDegree = n → p.discr ≠ 0 →
    IsProdEqPred16 p α → (∀ i, 0 < c i) →
      ∃ q : ℤ[X], q.natDegree ≤ n ∧ IsMatrixDetExistsPred4 n p q ∧
        (height_2 q : ℝ) ≤ 3 ^ n * (|(p.discr : ℝ)| * prodDef_82 α c) ^ (1 / ((n : ℝ) - 2))

def IsCoreArithmeticEqPred1176 : Prop :=
  DiscrProdStruct → IsMatrixNatDegExistsPred → IsMatrixNatDegNormNeZeroPred → IsMatrixDetExistsPred36 → IsNormSumEqPred →
    IsInjLePred2 → IsDiscrMatrixDetNeZeroPred → IsNormProdLePred → IsDiscrNatDegAbsExistsPred2

end Arithmetic2.ArtinGaloisNs1944
