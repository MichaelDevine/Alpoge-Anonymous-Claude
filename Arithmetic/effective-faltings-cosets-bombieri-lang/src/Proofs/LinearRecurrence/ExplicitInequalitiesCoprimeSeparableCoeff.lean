module
public import Proofs.LinearRecurrence.LinearRecurrenceNs154PrimeNeZero
public import Proofs.CoreArithmetic.ExplicitInequalitiesCoreArithmeticEqPart10
public import Proofs.CoreArithmetic.ExplicitInequalitiesCoreArithmetic736

@[expose] public section

namespace Arithmetic2.LinearRecurrenceNs154.ExplicitInequalities
open Polynomial

def IsCoprimeSeparableCoeffNeZeroPred10 (K : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ f : ℤ[X], (f.map (Int.castRingHom ℚ)).Separable → ∀ H n : ℕ, (∀ i, |f.coeff i| ≤ (H : ℤ)) →
    ∀ a b : ℤ, IsCoprime a b → b * Corollaries.coeffNatDegSumDef_18 f a b ≠ 0 →
      max |(a : ℝ)| |(b : ℝ)| ^ ((f.natDegree : ℝ) - 1 - 1 / ((n : ℝ) + 1)) ≤
        (K f.natDegree H n : ℝ) * (AbcStatement.naturalRadical (b * Corollaries.coeffNatDegSumDef_18 f a b).natAbs : ℝ)

def IsCoprimeSeparableCoeffNeZeroPred (E : ℕ → ℕ → ℕ) : Prop :=
  ∀ q n : ℕ, ∀ f : ℤ[X], (f.map (Int.castRingHom ℚ)).Separable → f.natDegree = q → ∀ H : ℕ, 2 ≤ H →
    (∀ i, |f.coeff i| ≤ (H : ℤ)) → ∀ a b : ℤ, IsCoprime a b → b * Corollaries.coeffNatDegSumDef_18 f a b ≠ 0 →
      max |(a : ℝ)| |(b : ℝ)| ^ ((q : ℝ) - 1 - 1 / ((n : ℝ) + 1)) ≤
        (H : ℝ) ^ E q n * (AbcStatement.naturalRadical (b * Corollaries.coeffNatDegSumDef_18 f a b).natAbs : ℝ)

def linearRecurrenceDef_112 (T : ℕ → ℕ → ℕ) (q n : ℕ) : ℕ := 3 * q * T (q + 1) n

end Arithmetic2.LinearRecurrenceNs154.ExplicitInequalities
