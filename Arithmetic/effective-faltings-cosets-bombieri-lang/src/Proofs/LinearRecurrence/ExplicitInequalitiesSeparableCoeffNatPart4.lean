module
public import Proofs.LinearRecurrence.ExplicitInequalitiesSeparableCoeffNatPart3
public import Proofs.WittSubspace.WittSubspaceNs82TargetCoeffSum4
public import Proofs.LinearRecurrence.LinearRecurrenceNs154Abs56

@[expose] public section

namespace Arithmetic2.LinearRecurrenceNs154.ExplicitInequalities
open Polynomial

def IsSeparableCoeffNatDegLePred (C : ℕ → ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (f : ℤ[X]) (H k A : ℕ), (f.map (Int.castRingHom ℚ)).Separable → 1 ≤ f.natDegree → (∀ i, |f.coeff i| ≤ (H : ℤ)) →
    2 ≤ k → Arithmetic2.WittSubspaceNs82.MvpolyPolyFinrankStruct38 1 (3 * f.natDegree + 1) (1 / 4) A → ∀ X : ℕ,
      |(cardAbsDef_2 f k X : ℝ) - sumDef_456 f k * X| ≤
        (C f.natDegree H k A : ℝ) * (X : ℝ) ^ (1 - absDef_56 f.natDegree A / 2)

def linearRecurrenceDef_184 (Cb : ℕ → ℕ → ℕ → ℕ) (S : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) (r H k A : ℕ) : ℕ :=
  S r H k (8 * r * (A + 1)) (Cb r H A)

def CoreArithmeticNs2134 : Prop :=
  ∀ (Cb : ℕ → ℕ → ℕ → ℕ) (S : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ), IsSeparableCoeffNatDegLePred22 Cb → IsSeparableCoeffNatDegLePred16 S →
    IsSeparableCoeffNatDegLePred (linearRecurrenceDef_184 Cb S)

end Arithmetic2.LinearRecurrenceNs154.ExplicitInequalities
