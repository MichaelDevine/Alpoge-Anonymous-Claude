module
public import Proofs.LinearRecurrence.LinearRecurrenceNs154PrimeNeZero

@[expose] public section

namespace Arithmetic2.LinearRecurrenceNs154.ExplicitInequalities
open Polynomial

def IsSeparableCoeffNatDegLePred22 (Cb : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (f : ℤ[X]) (H A : ℕ), (f.map (Int.castRingHom ℚ)).Separable → 1 ≤ f.natDegree → (∀ i, |f.coeff i| ≤ (H : ℤ)) →
    IsLogCoprimeSeparableNeZeroPred (3 * f.natDegree) (1 / 4) A → ∀ X : ℕ,
      (primeSpectrumIdealNormIdealDef_4 f X : ℝ) ≤ (Cb f.natDegree H A : ℝ) * (X : ℝ) ^ (1 - 1 / ((8 * f.natDegree * (A + 1) : ℕ) : ℝ))

def IsSeparableCoeffNatDegLePred16 (S : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (f : ℤ[X]) (H k N Cb : ℕ), (f.map (Int.castRingHom ℚ)).Separable → 1 ≤ f.natDegree → (∀ i, |f.coeff i| ≤ (H : ℤ)) →
    2 ≤ k → 8 ≤ N → (∀ X : ℕ, (primeSpectrumIdealNormIdealDef_4 f X : ℝ) ≤ (Cb : ℝ) * (X : ℝ) ^ (1 - 1 / (N : ℝ))) → ∀ X : ℕ,
      |(cardAbsDef_2 f k X : ℝ) - sumDef_456 f k * X| ≤ (S f.natDegree H k N Cb : ℝ) * (X : ℝ) ^ (1 - 1 / ((2 * N : ℕ) : ℝ))

end Arithmetic2.LinearRecurrenceNs154.ExplicitInequalities
