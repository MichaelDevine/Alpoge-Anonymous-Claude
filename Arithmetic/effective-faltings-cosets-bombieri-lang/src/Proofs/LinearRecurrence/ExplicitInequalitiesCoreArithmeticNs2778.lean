module
public import Proofs.LinearRecurrence.ExplicitInequalitiesCoprimeSeparableCoeff

@[expose] public section

namespace Arithmetic2.LinearRecurrenceNs154.ExplicitInequalities
open Polynomial Arithmetic2.CoreArithmeticNs1844.ExplicitInequalities

def CoreArithmeticNs2778 : Prop :=
  ∀ T : ℕ → ℕ → ℕ, IsCoreArithmeticLePred368 T → ∀ f : ℤ[X], (f.map (Int.castRingHom ℚ)).Separable → 2 ≤ f.natDegree →
    ∀ H n : ℕ, (∀ i, |f.coeff i| ≤ (H : ℤ)) → ∀ a b : ℤ, IsCoprime a b → b * Corollaries.coeffNatDegSumDef_18 f a b ≠ 0 →
      max |(a : ℝ)| |(b : ℝ)| ^ ((f.natDegree : ℝ) - 1 - 1 / ((n : ℝ) + 1)) ≤
        Real.exp (((f.natDegree : ℝ) - 1 - 1 / ((n : ℝ) + 1)) * T (f.natDegree + 1) n * (1 + Real.log H)) *
          (AbcStatement.naturalRadical (b * Corollaries.coeffNatDegSumDef_18 f a b).natAbs : ℝ)

def CoreArithmeticNs732 : Prop :=
  ∀ f : ℤ[X], f.natDegree ≤ 1 → ∀ (n : ℕ) (a b : ℤ), b * Corollaries.coeffNatDegSumDef_18 f a b ≠ 0 →
    max |(a : ℝ)| |(b : ℝ)| ^ ((f.natDegree : ℝ) - 1 - 1 / ((n : ℝ) + 1)) ≤
      (AbcStatement.naturalRadical (b * Corollaries.coeffNatDegSumDef_18 f a b).natAbs : ℝ)

def IsLogExpLePred : Prop :=
  ∀ d H A n : ℕ, Real.exp (((d : ℝ) - 1 - 1 / ((n : ℝ) + 1)) * A * (1 + Real.log H)) ≤ ((3 ^ (d * A * (1 + H)) : ℕ) : ℝ)

def CoreArithmeticNs3252 : Prop :=
  ∀ q H A n : ℕ, 2 ≤ H → Real.exp (((q : ℝ) - 1 - 1 / ((n : ℝ) + 1)) * A * (1 + Real.log H)) ≤ (H : ℝ) ^ (3 * q * A)

def IsLinearRecurrenceEqPred212 : Prop := ∀ T : ℕ → ℕ → ℕ, IsCoreArithmeticLePred368 T → IsCoprimeSeparableCoeffNeZeroPred10 (coreArithmeticDef_736 T)

def IsLinearRecurrenceEqPred144 : Prop := ∀ T : ℕ → ℕ → ℕ, IsCoreArithmeticLePred368 T → IsCoprimeSeparableCoeffNeZeroPred (linearRecurrenceDef_112 T)

end Arithmetic2.LinearRecurrenceNs154.ExplicitInequalities
