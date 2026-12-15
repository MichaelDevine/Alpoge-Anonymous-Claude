module

public import Proofs.CoreArithmetic.CoreArithmeticUnitPart14
public import Proofs.ConvexMeasure.MatrixLinearNs370CoreArithmeticLePart2

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370
open CoreArithmeticNs3666 ConvexMeasureNs2026
variable {K : Type} [Field K] {M : ConvexMeasureNs826.{0} K} (p : ℕ) [Fact p.Prime] [CharP K p]
  [Algebra (ZMod p) K] [IsAlgClosed K]

open Classical in
structure ConvexMeasureNs512 (L : OnePoint K → CoreArithmeticNs2402 M) : Prop where
  matrix_linear_eq_lem_3368 : ∀ s s', s ≠ s' → FilteredRingGrading.ConvexMeasureShiftNs (L (linear_recurrence_le_lem p s)) (L (linear_recurrence_le_lem p s'))
  injDef_56 : ∀ s, convexMeasureDef_844 p {((0 : K) : OnePoint K), ((1 : K) : OnePoint K), OnePoint.infty} L
    (linear_recurrence_le_lem p s) = L (linear_recurrence_le_lem p s)
def IsConvexMeasureEqPred28 (L : OnePoint K → CoreArithmeticNs2402 M) (y : CoreArithmeticNs2402 M) : Prop :=
  FilteredRingGrading.WittSubspacePointsNs4 (L (0 : K)) (L (1 : K)) y ∧ FilteredRingGrading.WittSubspacePointsNs4 (L (0 : K)) (L OnePoint.infty) y ∧
    FilteredRingGrading.WittSubspacePointsNs4 (L (1 : K)) (L OnePoint.infty) y
def IsConvexMeasureEqZeroPred12 (L : OnePoint K → CoreArithmeticNs2402 M) : Prop := ∀ s a, (L (linear_recurrence_le_lem p s)).schemes_curves_eq_lem_2 {a} = 0
end PlacedTensorLiouville.MatrixLinearNs370
