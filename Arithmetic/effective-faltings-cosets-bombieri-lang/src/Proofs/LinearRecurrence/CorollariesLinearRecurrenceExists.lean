module
public import Proofs.LinearRecurrence.PolynomialRingsNs910CoprimeSeparableCoeff
public import Proofs.AbelianHeights.CorollariesAbelianHeightsEqPart7

@[expose] public section

noncomputable section

namespace Corollaries

open Real Polynomial AbcStatement

def IsLinearRecurrenceExistsPred20 : Prop :=
  ∃ η > (0 : ℝ), ∃ X₀ : ℝ, ∀ x : ℝ, X₀ ≤ x → ∀ m₁ m₂ m₃ : ℕ, x ≤ m₁ → m₁ < m₂ → m₂ < m₃ →
    (m₃ : ℝ) ≤ x + x ^ η → ¬ (IsPrimeDvdPred22 (m₁ : ℤ) ∧ IsPrimeDvdPred22 (m₂ : ℤ) ∧ IsPrimeDvdPred22 (m₃ : ℤ))

def IsCoprimeSeparableCoeffExistsPred : Prop :=
  ∀ n : ℕ, ∀ ε > (0 : ℝ), ∃ A : ℝ, ∀ f : ℤ[X], (f.map (Int.castRingHom ℚ)).Separable →
    f.natDegree = n → ∀ IsDiffOnDiffNormMemPred : ℝ, 2 ≤ IsDiffOnDiffNormMemPred → (∀ i, |(f.coeff i : ℝ)| ≤ IsDiffOnDiffNormMemPred) → ∀ a b : ℤ, IsCoprime a b →
      coeffNatDegSumDef_18 f a b ≠ 0 →
        max |(a : ℝ)| |(b : ℝ)| ^ ((n : ℝ) - 2 - ε) ≤ IsDiffOnDiffNormMemPred ^ A * |(coeffNatDegSumDef_18 f a b : ℝ)|

def IsLinearRecurrenceEqPred222 : Prop := PolynomialRingsNs910.IsCoprimeSeparableCoeffExistsPred4 → IsLinearRecurrenceExistsPred20

def IsLinearRecurrenceEqPred62 : Prop := PolynomialRingsNs910.IsCoprimeSeparableCoeffExistsPred4 → IsCoprimeSeparableCoeffExistsPred

end Corollaries
