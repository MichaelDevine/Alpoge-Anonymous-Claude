import Proofs.CoreArithmetic.CoreArithmeticNs134LogLePred24Part2

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.CoreArithmeticNs134
open PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666 NumberField WittSubspaceNs70 Arithmetic2.AllDegreesForm Arithmetic2.AllDegreesForm.CoreArithmeticNs2854

namespace ConvexMeasureNs330

variable (A : ConvexMeasureReductionNs)

theorem convex_measure_eq_lem_862 (y : A.A₀.M.F) (a : ℝ) : (A.B.prodDef_38 y).step a = A.B.ext (y.step a) := rfl

theorem convex_measure_eq_lem_1406 {y : A.A₀.M.F} (hy : A.A₀.ConvexMeasureReductionNs2 y) : A.ConvexMeasureReductionNs2 (A.B.prodDef_38 y) := by
  refine ⟨(hy.1.image A.B.ext).subset ?_, fun a => ?_⟩
  · rintro _ ⟨a, rfl⟩
    exact ⟨y.step a, ⟨a, rfl⟩, rfl⟩
  · rw [convex_measure_eq_lem_862]
    exact A.B.prop_fld_914 _ (hy.2 a)

theorem convex_measure_eq_lem_5778 {y : A.A₀.M.F} {R : ℕ} (h : ConvexMeasureNs2026.ConvexMeasureNs836 y R) : ConvexMeasureNs2026.ConvexMeasureNs836 (A.B.prodDef_38 y) R :=
  ⟨fun a => congrArg A.B.ext (h.1 a), (congrArg A.B.ext h.2.1).trans A.B.ext_top,
    (congrArg A.B.ext h.2.2).trans (FilteredRingGrading.convex_measure_eq_lem_2476 A.B.ext A.B.prop_fld_578)⟩

theorem convex_measure_eq_lem_3170 {y : A.A₀.M.F} (hy : A.A₀.ConvexMeasureReductionNs2 y) : A.D (A.B.prodDef_38 y) = A.d₀.D y := by
  simp only [ConvexMeasureReductionNs.D, ConvexMeasureNs62.D, ConvexMeasureReductionNs.deg_ne_lem, convex_measure_eq_lem_862]
  congr 1
  exact MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun a =>
      A.dg.prop_fld_1498 _ (hy.2 a))

end ConvexMeasureNs330

theorem convex_measure_eq_lem_5762 : ConvexMeasureNs330 := fun A _ _ hy h =>
  ⟨ConvexMeasureNs330.convex_measure_eq_lem_1406 A hy, ConvexMeasureNs330.convex_measure_eq_lem_5778 A h, (ConvexMeasureNs330.convex_measure_eq_lem_3170 A hy).le⟩

end Arithmetic2.AllDegreesForm.CoreArithmeticNs134
