module
public import Proofs.ConvexMeasure.ConvexMeasureNs782WittSubspace222

@[expose] public section

namespace Corollaries.ConvexMeasureNs782

open AbcStatement

def IsCardLePred90 (C : ℕ → ℕ) : Prop :=
  ∀ n : ℕ, ∀ X Z : ℝ, 1 ≤ X → 1 ≤ Z → ∀ S : Finset (ℤ × ℤ),
    (∀ q ∈ S, IsConvexMeasureNeZeroPred6 X Z q.1 q.2) →
    (S.card : ℝ) ≤ C n * X ^ (1 + 1 / ((n : ℝ) + 1)) * Z ^ (-(1 : ℝ) / 6)

def IsCardExistsPred86 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ X Z : ℝ, 1 ≤ X → 1 ≤ Z → ∀ S : Finset (ℤ × ℤ),
    (∀ q ∈ S, IsConvexMeasureNeZeroPred6 X Z q.1 q.2) → (S.card : ℝ) ≤ C * X ^ (1 + ε) * Z ^ (-(1 : ℝ) / 6)

def IsCoreArithmeticEqPred480 : Prop :=
  ∀ K C : ℕ → ℕ, IsFinPlaceLogHeightDiscrNeZeroPred K → IsCoprimeCardLePred C → IsCardLePred90 (convexMeasureDef_732 K C)

def IsCoreArithmeticEqPred2708 : Prop := IsAbelianHeightsExistsPred226 → IsMvpolyPolyPrimeExistsPred8 → IsCardExistsPred86

def IsCardNeZeroPred18 (C : ℕ → ℕ) : Prop :=
  ∀ n : ℕ, ∀ X : ℝ, 1 ≤ X → ∀ S : Finset (ℤ × ℤ),
    (∀ q ∈ S, IsPrimeDvdPred4 q.1 q.2 ∧ wittSubspaceDef_222 q.1 q.2 ≠ 0 ∧
      (IsProdLePred24 q.1 q.2 : ℝ) ≤ X) →
    (S.card : ℝ) ≤ C n * X ^ ((5 : ℝ) / 6 + 1 / ((n : ℝ) + 1))

def AbelianHeightsRootsNs : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ X : ℝ, 1 ≤ X → ∀ S : Finset (ℤ × ℤ),
    (∀ q ∈ S, IsPrimeDvdPred4 q.1 q.2 ∧ wittSubspaceDef_222 q.1 q.2 ≠ 0 ∧
      (IsProdLePred24 q.1 q.2 : ℝ) ≤ X) →
    (S.card : ℝ) ≤ C * X ^ ((5 : ℝ) / 6 + ε)

def IsCoreArithmeticEqPred1240 : Prop :=
  ∀ K C : ℕ → ℕ, IsFinPlaceLogHeightDiscrNeZeroPred K → IsCoprimeCardLePred C → IsCardNeZeroPred18 (coreArithmeticDef_2294 (convexMeasureDef_732 K C))

def IsCoreArithmeticEqPred1574 : Prop := IsAbelianHeightsExistsPred226 → IsMvpolyPolyPrimeExistsPred8 → AbelianHeightsRootsNs

def IsCardNeZeroPred22 (C : ℕ → ℕ) : Prop :=
  ∀ n : ℕ, ∀ X Z : ℝ, 1 ≤ X → 1 ≤ Z → ∀ S : Finset (ℤ × ℤ),
    (∀ q ∈ S, IsPrimeDvdPred4 q.1 q.2 ∧ wittSubspaceDef_222 q.1 q.2 ≠ 0 ∧
      (IsProdLePred24 q.1 q.2 : ℝ) ≤ X ∧ Z ≤ (convexMeasureDef_410 q.1 q.2 : ℝ)) →
    (S.card : ℝ) ≤ C n * X ^ (1 + 1 / ((n : ℝ) + 1)) * Z ^ (-(1 : ℝ) / 6)

def IsCardExistsPred42 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ X Z : ℝ, 1 ≤ X → 1 ≤ Z → ∀ S : Finset (ℤ × ℤ),
    (∀ q ∈ S, IsPrimeDvdPred4 q.1 q.2 ∧ wittSubspaceDef_222 q.1 q.2 ≠ 0 ∧
      (IsProdLePred24 q.1 q.2 : ℝ) ≤ X ∧ Z ≤ (convexMeasureDef_410 q.1 q.2 : ℝ)) →
    (S.card : ℝ) ≤ C * X ^ (1 + ε) * Z ^ (-(1 : ℝ) / 6)

def IsCoreArithmeticEqPred2594 : Prop :=
  ∀ K C : ℕ → ℕ, IsFinPlaceLogHeightDiscrNeZeroPred K → IsCoprimeCardLePred C →
    IsCardNeZeroPred22 (convexMeasureDef_780 (convexMeasureDef_732 K C) (coreArithmeticDef_2294 (convexMeasureDef_732 K C)))

def IsCoreArithmeticEqPred2924 : Prop := IsAbelianHeightsExistsPred226 → IsMvpolyPolyPrimeExistsPred8 → IsCardExistsPred42

def IsCardAbsIffPred4 (C : ℕ → ℕ) : Prop :=
  ∀ σ : ℤ, (σ = 1 ∨ σ = -1) → ∀ n : ℕ, ∀ X : ℝ, 1 ≤ X → ∃ S : Finset (ℤ × ℤ),
    (∀ q : ℤ × ℤ, q ∈ S ↔ IsPrimeDvdPred4 q.1 q.2 ∧ 0 < σ * wittSubspaceDef_222 q.1 q.2 ∧
      ((σ * wittSubspaceDef_222 q.1 q.2 : ℤ) : ℝ) ≤ X) ∧
    |(S.card : ℝ) - convexMeasureDef_480 σ / sumDef_466 * X ^ ((5 : ℝ) / 6)| ≤
      C n * X ^ ((2 : ℝ) / 3 + 1 / ((n : ℝ) + 1))

def IsCardAbsIffPred : Prop :=
  ∀ σ : ℤ, (σ = 1 ∨ σ = -1) → ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ X : ℝ, 1 ≤ X →
    ∃ S : Finset (ℤ × ℤ),
      (∀ q : ℤ × ℤ, q ∈ S ↔ IsPrimeDvdPred4 q.1 q.2 ∧ 0 < σ * wittSubspaceDef_222 q.1 q.2 ∧
        ((σ * wittSubspaceDef_222 q.1 q.2 : ℤ) : ℝ) ≤ X) ∧
      |(S.card : ℝ) - convexMeasureDef_480 σ / sumDef_466 * X ^ ((5 : ℝ) / 6)| ≤ C * X ^ ((2 : ℝ) / 3 + ε)

def IsCoreArithmeticEqPred2094 : Prop :=
  ∀ K C : ℕ → ℕ, IsFinPlaceLogHeightDiscrNeZeroPred K → IsCoprimeCardLePred C → IsCardAbsIffPred4 (convexMeasureDef_664 (convexMeasureDef_732 K C))

def IsCoreArithmeticEqPred1050 : Prop := IsAbelianHeightsExistsPred226 → IsMvpolyPolyPrimeExistsPred8 → IsCardAbsIffPred

end Corollaries.ConvexMeasureNs782
