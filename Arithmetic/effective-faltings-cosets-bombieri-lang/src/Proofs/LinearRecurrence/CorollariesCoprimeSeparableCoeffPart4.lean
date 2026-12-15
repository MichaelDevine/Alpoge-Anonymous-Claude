module
public import Proofs.AbelianHeights.CorollariesCoprimeSeparableNat
public import Proofs.LinearRecurrence.CorollariesCoprimeSeparableCoeff
public import Proofs.AbelianHeights.CorollariesSzpiroIndex

@[expose] public section

namespace Corollaries

open Real Polynomial AbcStatement NumberField

def IsCoprimeSeparableCoeffNeZeroPred (M : ℕ → ℕ → ℕ) : Prop :=
  ∀ f : ℤ[X], (f.map (Int.castRingHom ℚ)).Separable → ∀ H n : ℕ, 2 ≤ H → (∀ i, |f.coeff i| ≤ (H : ℤ)) →
    ∀ a b : ℤ, IsCoprime a b → b * coeffNatDegSumDef_18 f a b ≠ 0 →
      max |(a : ℝ)| |(b : ℝ)| ^ ((f.natDegree : ℝ) - 1 - 1 / ((n : ℝ) + 1)) ≤
        (H : ℝ) ^ M f.natDegree n * (naturalRadical (b * coeffNatDegSumDef_18 f a b).natAbs : ℝ)

end Corollaries
