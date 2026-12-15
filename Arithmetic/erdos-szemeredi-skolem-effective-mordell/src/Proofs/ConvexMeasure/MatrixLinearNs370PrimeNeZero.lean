module

public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureNs1594
public import Proofs.ConvexMeasure.MatrixLinearNs370CurveReduction
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureEqPart12

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370
open CoreArithmeticNs3666 CoreArithmeticNs176
open ConvexMeasureNs2026
variable {K : Type} [Field K] {M : ConvexMeasureNs826.{0} K} (p : ℕ) [Fact p.Prime]
theorem prime_ne_zero_lem_14 (j : ℕ) : ((p : ℝ≥0) ^ j)⁻¹ ≠ 0 :=
  inv_ne_zero (pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero))
def convexMeasureDef_230 {n n' : M.F} (h : FilteredRingGrading.ConvexMeasureShiftNs n n') (j : ℕ) (θ : ℝ) (ϱ : ℕ) : ConvexMeasureNs2026.ConvexMeasureNs20 M :=
  (convex_measure_eq_lem_7418 h (prime_ne_zero_lem_14 p j) θ (ϱ * p ^ j)).choose
def abs_exists_lem_108 (e : ConvexMeasureNs2026.ConvexMeasureNs20 M) (m : ℤ) : M.Sub Unit := e.z.step m ⊓ e.z'.step (-m)
structure ConvexMeasureNs876 (e c : ConvexMeasureNs2026.ConvexMeasureNs20 M) (cs : ℤ → ConvexMeasureNs2026.ConvexMeasureNs20 M) : Prop where
  polynomial_rings_prop_lem_2038 : FilteredRingGrading.WittSubspacePointsNs4 e.z e.z' c.z ∧ FilteredRingGrading.WittSubspacePointsNs4 e.z e.z' c.z'
  eq : ∀ m t, c.z.step t ⊓ abs_exists_lem_108 e m = (cs m).z.step t ⊓ abs_exists_lem_108 e m ∧
    c.z'.step t ⊓ abs_exists_lem_108 e m = (cs m).z'.step t ⊓ abs_exists_lem_108 e m
structure ConvexMeasureFlatNs4 (α α' β β' : M.F) : Prop where
  prop_fld_1302 : FilteredRingGrading.ConvexMeasureShiftNs α α'
  val_fld_2618 : FilteredRingGrading.ConvexMeasureShiftNs β β'
  polynomial_rings_prop_lem_2038 : FilteredRingGrading.WittSubspacePointsNs4 α α' β ∧ FilteredRingGrading.WittSubspacePointsNs4 α α' β'

end PlacedTensorLiouville.MatrixLinearNs370
