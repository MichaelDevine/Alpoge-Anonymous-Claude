import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureNs1472
import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureEqPart25
import Proofs.ConvexMeasure.ConvexMeasureNs64ConvexMeasureExists
import Proofs.ConvexMeasure.ConvexMeasureBoxNsSitesConvexMeasureSitesPart3
import Proofs.ConvexMeasure.ConvexMeasureNs64ConvexMeasure1076Part4
import Proofs.ConvexMeasure.MatrixLinearNs370CoreArithmeticLe

section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370
variable [Arithmetic2.ConvexMeasureBoxNs.ConvexMeasureSitesNs]
open CoreArithmeticNs3666
variable {A : MatrixLinearNs110} {d : ConvexMeasureNs62 A} {C : ℝ} {n C₀ : ℕ} (hA : IsLogLePred30 d C) (h₀ : 10 ≤ C₀)
include hA h₀
set_option linter.unusedSectionVars false in
theorem _root_.Arithmetic2.ConvexMeasureBoxNs.convex_measure_eq_lem_3430 (C₁ : ℝ) (a : ℕ) :
    Arithmetic2.ConvexMeasureBoxNs.ConvexMeasureNs136 d n C₀ C₁ 0 a 0 := by
  filter_upwards [Arithmetic2.ConvexMeasureBoxNs.convex_measure_lt_lem_288,
    Arithmetic2.ConvexMeasureBoxNs.convex_measure_eventually_lem_10 0 (Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_308 (by norm_num))] with s ⟨pos, _⟩ ht 𝒮 z _ _ L _
  refine ⟨0, (IsRat.mvpoly_poly_eq_lem_20 hA).mono (by linarith) (by simp),
      ConvexMeasureNs2124.core_arithmetic_eq_lem_180 (pos a).le fun p E hE => ?_⟩
  beta_reduce
  rw [(𝒮 p).T.convex_measure_eq_zero_lem_32 E hE.1, ConvexMeasureIncNs.convex_measure_eq_zero_lem_332]
  exact ((convex_measure_eq_lem_1674 p.1 0).2.trans convex_measure_iff_lem_362).trans_le (pos a).le
end PlacedTensorLiouville.MatrixLinearNs370
