module

public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureLePart49
import Proofs.ConvexMeasure.ConvexMeasureNs914ConvexMeasureExistsPart3

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville
universe u

namespace FilteredRingGrading
variable {L : Type*} [CoreArithmeticExtendNs4 L]
theorem core_arithmetic_mem_lem_374 (x y : FilteredRingGrading L) : ∃ ν : Measure (ℝ × ℝ), IsFiniteMeasure ν ∧
    ∀ a b, ν.real (Set.Ici a ×ˢ Set.Ici b) = val (x.step a ⊓ y.step b) :=
  ConvexMeasureNs914.core_arithmetic_mem_lem_374 x y
def complex_analytic_eq_lem_698 (x y : FilteredRingGrading L) : Measure (ℝ × ℝ) := (core_arithmetic_mem_lem_374 x y).choose
def schemes_curves_eq_lem_2 (x : FilteredRingGrading L) : Measure ℝ := (complex_analytic_eq_lem_698 x x).map Prod.fst
def integrable_integral_eq_of_tendsto_lem (x : FilteredRingGrading L) : ℝ := ∫ a, a ∂x.schemes_curves_eq_lem_2
def integralDef_30 (deg : L → ℝ) (x : FilteredRingGrading L) : ℝ :=
  (∫ a in Set.Ioi (0:ℝ), deg (x.step a)) + ∫ a in Set.Iic (0:ℝ), (deg (x.step a) - deg ⊤)
end FilteredRingGrading
def FilteredRingGrading.matrix_linear_eq_lem_3254 {L : Type*} [CoreArithmeticExtendNs4 L] (y : FilteredRingGrading L) : FilteredRingGrading L := y.convex_measure_eq_lem_126 (-y.integrable_integral_eq_of_tendsto_lem)

end PlacedTensorLiouville
