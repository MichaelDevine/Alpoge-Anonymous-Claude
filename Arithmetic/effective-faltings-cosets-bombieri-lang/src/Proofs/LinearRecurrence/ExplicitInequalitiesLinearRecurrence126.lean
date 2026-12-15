module
public import Proofs.LinearRecurrence.ExplicitInequalitiesSeparableCoeffNatPart3
public import Proofs.LinearRecurrence.LinearRecurrenceNs154Abs56

@[expose] public section

namespace Arithmetic2.LinearRecurrenceNs154.ExplicitInequalities
open Polynomial Arithmetic2.LinearRecurrenceNs154

def linearRecurrenceDef_126 (r H A : ℕ) : ℕ := (3 * (r + 1) * (H + 1)) ^ (16 * r * (A + 1))

def linearRecurrenceDef_32 (l₀ M : ℕ) : ℕ := 40 * (l₀ + 1) + 4 * M + 4

def linearRecurrenceDef_198 (r H A : ℕ) : ℕ := linearRecurrenceDef_32 (2 * H + 2) (linearRecurrenceDef_126 r H A)

def CoreArithmeticNs456 : Prop :=
  ∀ (f : ℤ[X]) (H : ℕ), f ≠ 0 → (∀ i, |f.coeff i| ≤ (H : ℤ)) → ∀ z : ℂ, aeval z f = 0 → ‖z‖ ≤ (H : ℝ) + 1

def CoreArithmeticNs346 : Prop :=
  ∀ (f : ℤ[X]) (H : ℕ), (f.map (Int.castRingHom ℚ)).Separable → (∀ i, |f.coeff i| ≤ (H : ℤ)) → ∀ S : Finset ℤ,
    (∀ s ∈ S, ∀ t ∈ S, s ≠ t → ((2 * H + 2 : ℕ) : ℤ) < |s - t|) → ((polynomialRingsDef_652 f S).map (Int.castRingHom ℚ)).Separable

def CombinatoricsGraphNs246 : Prop :=
  ∀ (f : ℤ[X]) (H J : ℕ), (∀ i, |f.coeff i| ≤ (H : ℤ)) → ∀ (S : Finset ℤ) (W : ℕ), S.card ≤ J → (∀ s ∈ S, |s| ≤ W) →
    ∀ i, Real.log (max 1 |((polynomialRingsDef_652 f S).coeff i : ℝ)|) ≤
      J * Real.log (((f.natDegree + 1) * (H + 1) : ℕ) : ℝ) + J * f.natDegree * Real.log (1 + W)

def CoreArithmeticNs1422 : Prop :=
  ∀ r H A : ℕ, 1 ≤ r →
    2 * ((A : ℝ) * (1 + 3 * Real.log (((r + 1) * (H + 1) : ℕ) : ℝ) + 3 * r * Real.log 2)) <
        Real.log (linearRecurrenceDef_126 r H A) ∧
      12 * Real.log (((r + 1) * (H + 1) : ℕ) : ℝ) + 12 * r * Real.log 3 + 1 < Real.log (linearRecurrenceDef_126 r H A)

def CombinatoricsGraphNs566 : Prop :=
  ∀ (f : ℤ[X]) (H A l₀ : ℕ), (f.map (Int.castRingHom ℚ)).Separable → 1 ≤ f.natDegree → (∀ i, |f.coeff i| ≤ (H : ℤ)) →
    IsLogCoprimeSeparableNeZeroPred (3 * f.natDegree) (1 / 4) A →
    (∀ S : Finset ℤ, (∀ s ∈ S, ∀ t ∈ S, s ≠ t → (l₀ : ℤ) < |s - t|) →
      ((polynomialRingsDef_652 f S).map (Int.castRingHom ℚ)).Separable) →
    ∀ m s t : ℕ, linearRecurrenceDef_126 f.natDegree H A ≤ m → l₀ < s → s + l₀ < t →
      (t : ℝ) ≤ (m : ℝ) ^ absDef_56 f.natDegree A → ¬ (IsPrimeExistsPred164 f m ∧ IsPrimeExistsPred164 f (m + s) ∧ IsPrimeExistsPred164 f (m + t))

open scoped Classical in
def IsCardAbsLePred4 : Prop :=
  ∀ (P : ℕ → Prop) (η : ℝ) (l₀ M : ℕ), 0 < η → η ≤ 1 / 2 →
    (∀ m s t : ℕ, M ≤ m → l₀ < s → s + l₀ < t → (t : ℝ) ≤ (m : ℝ) ^ η → ¬ (P m ∧ P (m + s) ∧ P (m + t))) →
      ∀ X : ℕ, ({m ∈ Finset.Icc 1 X | P m}.card : ℝ) ≤ (linearRecurrenceDef_32 l₀ M : ℝ) * (X : ℝ) ^ (1 - η)

def CoreArithmeticNs1272 : Prop := IsSeparableCoeffNatDegLePred22 linearRecurrenceDef_198

end Arithmetic2.LinearRecurrenceNs154.ExplicitInequalities
