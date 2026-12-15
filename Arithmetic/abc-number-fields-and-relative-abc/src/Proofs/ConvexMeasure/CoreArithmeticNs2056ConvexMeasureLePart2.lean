import Proofs.CoreArithmetic.CoreArithmeticNs134PrimeEqPred42Part2

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.CoreArithmeticNs134.CoreArithmeticNs2056
open PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666 NumberField WittSubspaceNs70 Arithmetic2.AllDegreesForm Arithmetic2.AllDegreesForm.CoreArithmeticNs2854

def IsConvexMeasureLePred40 : Prop :=
  ∀ (A : ConvexMeasureReductionNs) (S S' : A.M.Sub Unit), A.ConvexMeasureNs104 S → A.ConvexMeasureNs104 S' →
    A.deg_ne_lem S + A.deg_ne_lem S' + A.B.logPrimeSumDef S S' - 4 ≤ A.deg_ne_lem (S ⊔ S') + A.deg_ne_lem (S ⊓ S')

def CoreArithmeticNs2180 : Prop :=
  ∀ (A : ConvexMeasureReductionNs) (S S' : A.M.Sub Unit), A.ConvexMeasureNs104 S → A.ConvexMeasureNs104 S' →
    Summable fun ℓ : Nat.Primes => Real.log ℓ * A.B.matrixPrimeDef_8 ℓ S S'

def IsPrimeLePred92 : Prop :=
  ∀ (A : ConvexMeasureReductionNs) (q : Nat.Primes) (S S' : A.M.Sub Unit) (n : A.X q), A.ConvexMeasureNs104 S → A.ConvexMeasureNs104 S' →
    A.B.primePrimeDef_26 q S n + A.B.primePrimeDef_26 q S' n - A.B.matrixPrimeDef_8 q S S' ≤ A.B.primePrimeDef_26 q (S ⊔ S') n + A.B.primePrimeDef_26 q (S ⊓ S') n

def IsSumIntegralEqZeroPred : Prop :=
  ∀ (A : ConvexMeasureReductionNs) (y : A.M.F) (R : ℕ), ConvexMeasureNs2026.ConvexMeasureNs836 y R → ∀ (a : ℤ) (L : ℕ) (χ : A.M.Sub Unit → ℝ), χ ⊥ =
      0 → χ ⊤ = 0 →
    ∫ c, χ (y.step c) = (∫ c, χ ((Heights.ConvexMeasureNs1968.IsCombinatoricsGraphLtPred14 (a : ℝ) (L : ℝ≥0) y).step c)) +
      ∑ i ∈ Finset.Ioc a (a + L), χ (y.step (i : ℝ))

end Arithmetic2.AllDegreesForm.CoreArithmeticNs134.CoreArithmeticNs2056
