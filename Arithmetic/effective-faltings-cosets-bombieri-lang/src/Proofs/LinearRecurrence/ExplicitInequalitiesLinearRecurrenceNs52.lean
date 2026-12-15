module
public import Proofs.CoreArithmetic.ExplicitInequalitiesDiscrNatDeg
public import Proofs.LinearRecurrence.LinearRecurrenceNs154AbsLePred88
public import Proofs.LinearRecurrence.ExplicitInequalitiesSeparableCoeffNatPart3

@[expose] public section

namespace Arithmetic2.LinearRecurrenceNs154.ExplicitInequalities
open Polynomial

def LinearRecurrenceNs52 : Prop :=
  ∀ f : ℤ[X], (f.map (Int.castRingHom ℚ)).Separable → 1 ≤ f.natDegree →
    f.resultant (derivative f) f.natDegree (f.natDegree - 1) ≠ 0 ∧
      ∃ u w : ℤ[X], u * f + w * derivative f = C (f.resultant (derivative f) f.natDegree (f.natDegree - 1))

def MatrixLinearNs1350 : Prop :=
  ∀ (f g : ℤ[X]) (m n B : ℕ), f.natDegree ≤ m → g.natDegree ≤ n → (∀ i, |f.coeff i| ≤ (B : ℤ)) →
    (∀ i, |g.coeff i| ≤ (B : ℤ)) → |f.resultant g m n| ≤ (((m + n).factorial * B ^ (m + n) : ℕ) : ℤ)

def CoreArithmeticNs1048 : Prop :=
  ∀ f : ℤ[X], (f.map (Int.castRingHom ℚ)).Separable → 1 ≤ f.natDegree → ∀ H : ℕ, (∀ i, |f.coeff i| ≤ (H : ℤ)) →
    ∃ (u w : ℤ[X]) (D : ℤ), D ≠ 0 ∧ |D| ≤ (discrNatDegAbsDef f.natDegree H : ℤ) ∧ u * f + w * derivative f = C D

def CoreArithmeticNs2364 : Prop :=
  ∀ (f : ℤ[X]) (H k : ℕ), (f.map (Int.castRingHom ℚ)).Separable → 1 ≤ f.natDegree → (∀ i, |f.coeff i| ≤ (H : ℤ)) →
    1 ≤ k → ∀ d : ℕ, Squarefree d →
      abelianHeightsDef_528 f (d ^ k) ≤ coreArithmeticDef_1260 f.natDegree H k * f.natDegree ^ d.primeFactors.card

def CombinatoricsGraphNs808 : Prop :=
  ∀ r M n : ℕ, 1 ≤ M → 1 ≤ n →
    (r : ℝ) ^ n.primeFactors.card ≤ (coreArithmeticDef_2496 r M : ℝ) * (n : ℝ) ^ (1 / (M : ℝ))

def IsSumLePred74 : Prop :=
  ∀ (M : ℕ) (s : ℝ), 1 ≤ M → 1 + 1 / (M : ℝ) ≤ s → ∀ Y Z : ℕ, 1 ≤ Y →
    ∑ d ∈ Finset.Ioc Y Z, (d : ℝ) ^ (-s) ≤ (M : ℝ) * (Y : ℝ) ^ (1 - s)

def IsAbsSumLePred30 : Prop :=
  ∀ (f : ℤ[X]) (k K M : ℕ), 2 ≤ k → 2 ≤ M →
    (∀ d : ℕ, Squarefree d → (abelianHeightsDef_528 f (d ^ k) : ℝ) ≤ (K : ℝ) * (d : ℝ) ^ (1 / (M : ℝ))) →
      ∀ Y : ℕ, 1 ≤ Y →
        |sumDef_456 f k - ∑ d ∈ Finset.Icc 1 Y, (ArithmeticFunction.moebius d : ℝ) * abelianHeightsDef_528 f (d ^ k) / (d : ℝ) ^ k| ≤
          2 * (K : ℝ) * (Y : ℝ) ^ (1 + 1 / (M : ℝ) - k)

def IsSeparableCoeffNatDegLePred12 : Prop :=
  ∀ (f : ℤ[X]) (H k : ℕ), (f.map (Int.castRingHom ℚ)).Separable → 1 ≤ f.natDegree → (∀ i, |f.coeff i| ≤ (H : ℤ)) →
    1 ≤ k → ∀ d : ℕ, Squarefree d →
      (abelianHeightsDef_528 f (d ^ k) : ℝ) ≤ ((coreArithmeticDef_1260 f.natDegree H k * coreArithmeticDef_2496 f.natDegree 100 : ℕ) : ℝ) *
        (d : ℝ) ^ (1 / (100 : ℝ))

def CombinatoricsGraphNs970 : Prop :=
  ∀ (f : ℤ[X]) (H N : ℕ), 1 ≤ f.natDegree → 1 ≤ N → (∀ i, |f.coeff i| ≤ (H : ℤ)) →
    ∀ m X : ℕ, 1 ≤ m → m ≤ X → f.eval ((m : ℕ) : ℤ) ≠ 0 →
      (2 : ℝ) ^ (f.eval ((m : ℕ) : ℤ)).natAbs.primeFactors.card ≤
        (coreArithmeticDef_128 f.natDegree H N : ℝ) * (X : ℝ) ^ (1 / (4 * (N : ℝ)))

def IsLinearRecurrenceEqPred138 : Prop := IsSeparableCoeffNatDegLePred16 coreArithmeticDef_2482

end Arithmetic2.LinearRecurrenceNs154.ExplicitInequalities
