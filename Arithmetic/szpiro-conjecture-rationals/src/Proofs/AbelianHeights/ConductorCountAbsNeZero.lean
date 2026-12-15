module
public import Proofs.WittSubspace.ConductorCountSum338
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent

@[expose] public section

namespace Corollaries.ConductorCount

open AbcStatement Corollaries.ConvexMeasureNs782 WeierstrassCurve

def IsAbsNeZeroPred46 (f : ℕ → ℤ → ℤ → ℕ) (X : ℝ) : Set (ℤ × ℤ) :=
  {q | IsPrimeDvdPred4 q.1 q.2 ∧ wittSubspaceDef_222 q.1 q.2 ≠ 0 ∧ (wittSubspaceDef_542 f q.1 q.2 : ℝ) ≤ X}

def IsNcardAbsLePred16 (C : ℕ → ℕ) : Prop :=
  ∀ f : ℕ → ℤ → ℤ → ℕ, IsWittSubspaceNeZeroPred30 f → ∀ n : ℕ, ∀ X : ℝ, 1 ≤ X →
    (IsAbsNeZeroPred46 f X).Finite ∧
    |((IsAbsNeZeroPred46 f X).ncard : ℝ) - IsSeparableAbsEqZeroPred f * X ^ ((5 : ℝ) / 6)| ≤
      C n * X ^ ((5 : ℝ) / 6 - 1 / 3240 + 1 / ((n : ℝ) + 1))

def IsAbelianHeightsEqPred64 : Prop :=
  ∀ K C : ℕ → ℕ, IsFinPlaceLogHeightDiscrNeZeroPred K → IsCoprimeCardLePred C →
    IsNcardAbsLePred16 (wittSubspaceDef_334 (convexMeasureDef_732 K C) (coreArithmeticDef_2294 (convexMeasureDef_732 K C)))

def IsPrimeLtPred8 : Prop :=
  ∀ f : ℕ → ℤ → ℤ → ℕ, IsWittSubspaceNeZeroPred30 f →
    Multipliable (fun p : Nat.Primes => polynomialRingsDef_60 f p) ∧ 0 < IsSeparableAbsEqZeroPred f

def IsNcardAbsLePred12 (C : ℕ → ℕ) : Prop :=
  ∀ n : ℕ, ∀ X : ℝ, 1 ≤ X → (IsAbsExistsPred378 X).Finite ∧
    |((IsAbsExistsPred378 X).ncard : ℝ) - wittSubspaceDef_868 * X ^ ((5 : ℝ) / 6)| ≤
      C n * X ^ ((5 : ℝ) / 6 - 1 / 3240 + 1 / ((n : ℝ) + 1))

def IsNcardAbsExistsPred32 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ X : ℝ, 1 ≤ X → (IsAbsExistsPred378 X).Finite ∧
    |((IsAbsExistsPred378 X).ncard : ℝ) - wittSubspaceDef_868 * X ^ ((5 : ℝ) / 6)| ≤
      C * X ^ ((5 : ℝ) / 6 - 1 / 3240 + ε)

def IsNcardLtPred : Prop :=
  0 < wittSubspaceDef_868 ∧ (∀ X : ℝ, (IsAbsExistsPred378 X).Finite) ∧
    Asymptotics.IsEquivalent Filter.atTop (fun X : ℝ => ((IsAbsExistsPred378 X).ncard : ℝ))
      fun X : ℝ => wittSubspaceDef_868 * X ^ ((5 : ℝ) / 6)

def IsAbelianHeightsEqPred372 : Prop :=
  ∀ K C : ℕ → ℕ, IsFinPlaceLogHeightDiscrNeZeroPred K → IsCoprimeCardLePred C →
    IsNcardAbsLePred12 (wittSubspaceDef_334 (convexMeasureDef_732 K C) (coreArithmeticDef_2294 (convexMeasureDef_732 K C)))

def IsAbelianHeightsEqPred564 : Prop := IsAbelianHeightsExistsPred226 → IsMvpolyPolyPrimeExistsPred8 → IsNcardAbsExistsPred32

def IsAbelianHeightsEqPred304 : Prop := IsAbelianHeightsExistsPred226 → IsMvpolyPolyPrimeExistsPred8 → IsNcardLtPred

def IsComputableEqPred150 : Prop :=
  ∀ K C : ℕ → ℕ, Computable K → Computable C →
    Computable (wittSubspaceDef_334 (convexMeasureDef_732 K C) (coreArithmeticDef_2294 (convexMeasureDef_732 K C)))

def IsPrimeExistsPred14 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (E : WeierstrassCurve ℚ_[p]), E.Δ ≠ 0 →
    ∃ (W : WeierstrassCurve ℤ_[p]) (κ : AbelianHeightsNs354), IsModelOf W E ∧ IsAbsEqZeroPred26 W κ

def IsPrimeValNeZeroPred10 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (E : WeierstrassCurve ℚ_[p]), E.Δ ≠ 0 →
    ∀ (W W' : WeierstrassCurve ℤ_[p]) (κ κ' : AbelianHeightsNs354), IsModelOf W E → IsModelOf W' E →
      IsAbsEqZeroPred26 W κ → IsAbsEqZeroPred26 W' κ' → κ = κ' ∧ W.Δ.valuation = W'.Δ.valuation

def IsPrimeValNeZeroPred8 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (E : WeierstrassCurve ℚ_[p]), E.Δ ≠ 0 →
    ∀ (W : WeierstrassCurve ℤ_[p]) (κ : AbelianHeightsNs354), IsModelOf W E → IsAbsEqZeroPred26 W κ →
      conductorExponent E + κ.IsPrimeAbsPropPred4 = W.Δ.valuation + 1

def IsAbelianHeightsNeZeroPred44 : Prop :=
  ∀ A B : ℤ, IsPrimeDvdPred4 A B → wittSubspaceDef_222 A B ≠ 0 →
    conductor_2 (abelianHeightsDef_798 A B) = wittSubspaceDef_542 primeDef_272 A B

end Corollaries.ConductorCount
