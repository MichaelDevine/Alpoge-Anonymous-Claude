module

public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureEqPart70
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleMetricConvexMeasureEqPart2
import Proofs.ConvexMeasure.PlacedTensorLiouvilleIntegrableAbsIntegralPart3

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville
universe u

namespace FilteredRingGrading
variable {L : Type*} [CoreArithmeticExtendNs4 L]

theorem convex_measure_mem_lem_2 : CoreArithmeticNs176 (FilteredRingGrading L) := ConvexMeasureNs2082.convex_measure_mem_lem_2

instance : CoreArithmeticNs176 (FilteredRingGrading L) := convex_measure_mem_lem_2

theorem convex_measure_eq_lem_7410 (x : FilteredRingGrading L) : tensorLiouvilleDef_6 1 x = x := ConvexMeasureNs2082.convex_measure_eq_lem_7410 x

theorem core_arithmetic_lt_lem_326 (s t : ℝ≥0) (x : FilteredRingGrading L) : tensorLiouvilleDef_6 (s * t) x = tensorLiouvilleDef_6 s (tensorLiouvilleDef_6 t x) :=
  ConvexMeasureNs2082.core_arithmetic_lt_lem_326 s t x

theorem convex_measure_eq_lem_2218 (x : FilteredRingGrading L) : tensorLiouvilleDef_6 0 x = const 0 := ConvexMeasureNs2082.convex_measure_eq_lem_2218 x

theorem abs_eq_lem_584 (t : ℝ≥0) (x y : FilteredRingGrading L) : dist (tensorLiouvilleDef_6 t x) (tensorLiouvilleDef_6 t y) = t * dist x y :=
  ConvexMeasureNs2082.abs_eq_lem_584 t x y

theorem abs_eq_lem_1146 (s t : ℝ≥0) (x : FilteredRingGrading L) :
    dist (tensorLiouvilleDef_6 s x) (tensorLiouvilleDef_6 t x) = |(s:ℝ) - t| * dist x (const 0) :=
  ConvexMeasureNs2082.abs_eq_lem_1146 s t x

instance : CoreArithmeticNs3666 (FilteredRingGrading L) where
  zero := const 0
  smul := tensorLiouvilleDef_6
  one_smul := convex_measure_eq_lem_7410
  mul_smul := core_arithmetic_lt_lem_326
  zero_smul' := convex_measure_eq_lem_2218
  tensor_liouville_eq_lem_858 := abs_eq_lem_584
  abs_eq_fld := abs_eq_lem_1146

theorem convex_measure_eq_lem_136 : (0 : FilteredRingGrading L) = const 0 := rfl

theorem convex_measure_eq_lem_14 (t : ℝ≥0) (x : FilteredRingGrading L) : t • x = tensorLiouvilleDef_6 t x := rfl

theorem convex_measure_ne_zero_lem_168 (a : ℝ) : (0 : FilteredRingGrading L).step a = if a ≤ 0 then ⊤ else ⊥ := rfl

theorem convex_measure_eq_lem_7182 {t : ℝ≥0} (ht : t ≠ 0) (x : FilteredRingGrading L) (a : ℝ) : (t • x).step a = x.step (a / t) :=
  convex_measure_le_lem_3558 ht x a

open CoreArithmeticNs3666
def ConvexMeasureShiftNs (x x' : FilteredRingGrading L) : Prop := x ⊞₂ x' = 0
def ConvexMeasureShiftNs2 (x x' : FilteredRingGrading L) (S : L) : Prop := tensorLiouvilleDef_126 (propIndicator S) x + tensorLiouvilleDef_126 (propIndicator S) x' = 0
def WittSubspacePointsNs4 (x x' z : FilteredRingGrading L) : Prop := ∀ a, ConvexMeasureShiftNs2 x x' (z.step a)
structure ConvexMeasureNs1104 {J : Type} (x x' : J → FilteredRingGrading L) : Prop where
  matrix_linear_eq_lem_3368 : ∀ j, ConvexMeasureShiftNs (x j) (x' j)
  polynomial_rings_prop_lem_2038 : ∀ i j, WittSubspacePointsNs4 (x i) (x' i) (x j) ∧ WittSubspacePointsNs4 (x i) (x' i) (x' j)
end FilteredRingGrading

end PlacedTensorLiouville
