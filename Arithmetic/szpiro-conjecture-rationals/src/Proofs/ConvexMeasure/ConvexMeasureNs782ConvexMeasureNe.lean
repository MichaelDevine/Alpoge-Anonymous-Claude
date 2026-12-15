module
public import Proofs.CoreArithmetic.ConvexMeasureNs782CardLePred90

@[expose] public section

namespace Corollaries.ConvexMeasureNs782

open AbcStatement MeasureTheory

def IsConvexMeasureNePred4 : Prop :=
  ∀ σ : ℤ, (σ = 1 ∨ σ = -1) →
    volume (IsAbsLePred182 σ 1) ≠ ⊤ ∧ 0 < convexMeasureDef_480 σ ∧ convexMeasureDef_480 σ ≤ 1 ∧
    ∀ X : ℝ, 0 < X → (volume (IsAbsLePred182 σ X)).toReal = convexMeasureDef_480 σ * X ^ ((5 : ℝ) / 6)

def IsAbsLePred158 : Prop :=
  ∀ σ : ℤ, (σ = 1 ∨ σ = -1) → ∀ X Z : ℝ, 0 < X → X ≤ Z →
    volume {p : ℝ × ℝ | p ∈ IsAbsLePred182 σ X ∧ Z < |p.1| ^ 3} ≤
      ENNReal.ofReal (X * Z ^ (-(1 : ℝ) / 6))

def IsNcardAbsLePred2 : Prop :=
  ∀ σ : ℤ, (σ = 1 ∨ σ = -1) → ∀ X : ℝ, 0 ≤ X → ∀ A : ℤ,
    {B : ℤ | 0 < σ * wittSubspaceDef_222 A B ∧ ((σ * wittSubspaceDef_222 A B : ℤ) : ℝ) ≤ X}.Finite ∧
    |(({B : ℤ | 0 < σ * wittSubspaceDef_222 A B ∧ ((σ * wittSubspaceDef_222 A B : ℤ) : ℝ) ≤ X}.ncard : ℕ) : ℝ) -
      absDef_206 σ X A| ≤ 2

def IsAbsSumLePred28 : Prop :=
  ∀ σ : ℤ, (σ = 1 ∨ σ = -1) → ∀ X Z : ℝ, 1 ≤ X → 1 ≤ Z →
    |∑ A ∈ Finset.Icc (-(⌊Z ^ ((1 : ℝ) / 3)⌋₊ : ℤ)) (⌊Z ^ ((1 : ℝ) / 3)⌋₊ : ℤ),
        absDef_206 σ X A - (volume (IsAbsLePred96 σ X Z)).toReal| ≤ 4 * X ^ ((1 : ℝ) / 2)

def IsConvexMeasureEqPred52 : Prop := ∀ (σ : ℤ) (X Z : ℝ), (IsAbsLePred184 σ X Z).Finite

def MatrixLinearNs458 : Prop :=
  ∀ σ : ℤ, (σ = 1 ∨ σ = -1) → ∀ X Z : ℝ, 1 ≤ X → 1 ≤ Z →
    |(((IsAbsLePred184 σ X Z).ncard : ℕ) : ℝ) - (volume (IsAbsLePred96 σ X Z)).toReal| ≤
      8 * (Z ^ ((1 : ℝ) / 3) + X ^ ((1 : ℝ) / 2))

def IsConvexMeasureEqPred110 : Prop := IsNcardAbsLePred2 → IsAbsSumLePred28 → IsConvexMeasureEqPred52 → MatrixLinearNs458

def IsNcardAbsSumLePred4 : Prop :=
  ∀ σ : ℤ, (σ = 1 ∨ σ = -1) → ∀ X Z : ℝ, 0 ≤ Z → ∀ M : ℕ, X < ((M : ℝ) + 1) ^ 12 →
    (({q : ℤ × ℤ | q ∈ IsAbsLePred184 σ X Z ∧ IsPrimeDvdPred4 q.1 q.2}.ncard : ℕ) : ℤ) =
      ∑ d ∈ Finset.Icc 1 M, ArithmeticFunction.moebius d *
        (((IsAbsLePred184 σ (X / (d : ℝ) ^ 12) (Z / (d : ℝ) ^ 12)).ncard : ℕ) : ℤ)

def IsAbsSumLePred14 : Prop :=
  ∀ M : ℕ, 1 ≤ M →
    |∑ d ∈ Finset.Icc 1 M, (ArithmeticFunction.moebius d : ℝ) / (d : ℝ) ^ 10 - 1 / sumDef_466| ≤
      1 / (M : ℝ) ^ 9

def IsNcardAbsLePred : Prop :=
  ∀ σ : ℤ, (σ = 1 ∨ σ = -1) → ∀ X : ℝ, 1 ≤ X →
    |(({q : ℤ × ℤ | q ∈ IsAbsLePred184 σ X (X ^ 2) ∧ IsPrimeDvdPred4 q.1 q.2}.ncard : ℕ) : ℝ) -
        convexMeasureDef_480 σ / sumDef_466 * X ^ ((5 : ℝ) / 6)| ≤
      (512 * convexMeasureDef_480 σ + 20) * X ^ ((2 : ℝ) / 3)

def IsConvexMeasureEqPred76 : Prop :=
  IsConvexMeasureNePred4 → IsAbsLePred158 → MatrixLinearNs458 → IsConvexMeasureEqPred52 → IsNcardAbsSumLePred4 →
    IsAbsSumLePred14 → IsNcardAbsLePred

def IsCardAbsLePred20 (C : ℕ → ℕ) : Prop :=
  ∀ σ : ℤ, (σ = 1 ∨ σ = -1) → ∀ n : ℕ, ∀ X : ℝ, 1 ≤ X → ∀ S : Finset (ℤ × ℤ),
    (∀ q ∈ S, IsPrimeDvdPred4 q.1 q.2 ∧ 0 < σ * wittSubspaceDef_222 q.1 q.2 ∧
      ((σ * wittSubspaceDef_222 q.1 q.2 : ℤ) : ℝ) ≤ X ∧ X ^ 2 < ((|q.1| ^ 3 : ℤ) : ℝ)) →
    (S.card : ℝ) ≤ C n * X ^ ((2 : ℝ) / 3 + 1 / ((n : ℝ) + 1))

def IsConvexMeasureEqPred238 : Prop := ∀ C : ℕ → ℕ, IsCardLePred90 C → IsCardAbsLePred20 C

def IsConvexMeasureEqPred42 : Prop :=
  ∀ C : ℕ → ℕ, IsNcardAbsLePred → IsConvexMeasureNePred4 → IsConvexMeasureEqPred52 → IsCardAbsLePred20 C →
    IsCardAbsIffPred4 (convexMeasureDef_664 C)

end Corollaries.ConvexMeasureNs782
