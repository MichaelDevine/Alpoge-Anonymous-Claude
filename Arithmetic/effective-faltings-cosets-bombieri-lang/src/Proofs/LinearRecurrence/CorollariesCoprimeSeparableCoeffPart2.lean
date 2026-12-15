module
public import Proofs.LinearRecurrence.CorollariesLinearRecurrenceExists
public import Proofs.ArtinGalois.CorollariesFieldCoeffSum4

@[expose] public section

noncomputable section

namespace Corollaries

open Real Polynomial AbcStatement

def IsCoprimeSeparableCoeffExistsPred6 : Prop :=
  ∀ n : ℕ, ∀ ε > (0 : ℝ), ∃ A : ℝ, ∀ f : ℤ[X], (f.map (Int.castRingHom ℚ)).Separable →
    f.natDegree ≤ n → n ≤ f.natDegree + 1 → ∀ IsDiffOnDiffNormMemPred : ℝ, 2 ≤ IsDiffOnDiffNormMemPred → (∀ i, |(f.coeff i : ℝ)| ≤ IsDiffOnDiffNormMemPred) →
      ∀ a b : ℤ, IsCoprime a b → coeffSumDef_4 n f a b ≠ 0 →
        max |(a : ℝ)| |(b : ℝ)| ^ ((n : ℝ) - 2 - ε) ≤ IsDiffOnDiffNormMemPred ^ A * |((coeffSumDef_4 n f a b : ℤ) : ℝ)|

def IsLinearRecurrenceEqPred210 : Prop := PolynomialRingsNs910.IsCoprimeSeparableCoeffExistsPred4 → IsCoprimeSeparableCoeffExistsPred6

end Corollaries
