module
public import Proofs.LinearRecurrence.ExplicitInequalitiesCoprimeSeparableCoeff
public import Proofs.LinearRecurrence.ExplicitInequalitiesSeparableCoeffNatPart4
public import Proofs.LinearRecurrence.ExplicitInequalitiesLinearRecurrence126
public import Proofs.CoreArithmetic.ExplicitInequalitiesDiscrNatDeg
public import Mathlib.Computability.Partrec

@[expose] public section

namespace Arithmetic2.LinearRecurrenceNs154.ExplicitInequalities
open Polynomial

def IsSeparableCoeffNatDegLePred14 (C : ℕ → ℕ → ℕ → ℕ) (A : ℕ → ℕ) : Prop :=
  ∀ (f : ℤ[X]) (H k : ℕ), (f.map (Int.castRingHom ℚ)).Separable → 1 ≤ f.natDegree → (∀ i, |f.coeff i| ≤ (H : ℤ)) →
    2 ≤ k → ∀ X : ℕ, |(cardAbsDef_2 f k X : ℝ) - sumDef_456 f k * X| ≤
      (C f.natDegree H k : ℝ) * (X : ℝ) ^ (1 - absDef_56 f.natDegree (A f.natDegree) / 2)

def linearRecurrenceDef_86 (T : ℕ → ℕ → ℕ) (r : ℕ) : ℕ := T (3 * r + 1) 3

def linearRecurrenceDef_200 (T : ℕ → ℕ → ℕ) (r H k : ℕ) : ℕ :=
  linearRecurrenceDef_184 linearRecurrenceDef_198 coreArithmeticDef_2482 r H k (linearRecurrenceDef_86 T r)

def CoreArithmeticNs590 : Prop :=
  Computable fun x : ℕ × ℕ × ℕ × ℕ × ℕ => coreArithmeticDef_2482 x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2

def IsComputableEqPred86 : Prop := Computable fun x : ℕ × ℕ × ℕ => linearRecurrenceDef_198 x.1 x.2.1 x.2.2

def CoreArithmeticNs2502 : Prop :=
  ∀ T : ℕ → ℕ → ℕ, Computable₂ T → Computable fun x : ℕ × ℕ × ℕ => linearRecurrenceDef_200 T x.1 x.2.1 x.2.2

def CoreArithmeticNs3476 : Prop :=
  ∀ T : ℕ → ℕ → ℕ, Computable₂ T → Computable₂ (linearRecurrenceDef_112 T) ∧ Computable (linearRecurrenceDef_86 T)

end Arithmetic2.LinearRecurrenceNs154.ExplicitInequalities
