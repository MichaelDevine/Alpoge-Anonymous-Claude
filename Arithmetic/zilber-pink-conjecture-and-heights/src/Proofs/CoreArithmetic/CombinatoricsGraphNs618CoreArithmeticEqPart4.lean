module

public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureIff
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureEqPart91

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section
open scoped NNReal
namespace AnalyticZeroFree
open PlacedTensorLiouville CoreArithmeticNs3666 CoreArithmeticNs176

variable {𝔏 : Type} [CoreArithmeticExtendNs4 𝔏] (v : Place 𝔏)

theorem core_arithmetic_eq_zero_lem_520 (z z' : FilteredRingGrading 𝔏) : dist (v.nu_2 z) (v.nu_2 z') ≤ dist z z' :=
  (v.abs_eq_zero_lem_218 z z').1.trans (FilteredRingGrading.abs_le_lem_1176 v.convex_measure_eq_lem_1214 z z')

theorem core_arithmetic_eq_zero_lem_126 (n : v.T.toConvexMeasureNs1682.X) : v.b (0 : FilteredRingGrading 𝔏) n = 0 := by
  have h := v.abs_le_lem_1136 0 n
  have hn : norm_integral_eq_of_measurable_lem (0 : FilteredRingGrading 𝔏).matrix_linear_eq_lem_3254 = 0 :=
    le_antisymm ((FilteredRingGrading.matrix_linear_le_lem_668 v.convex_measure_eq_lem_1214 0).trans (by simp)) (by unfold CoreArithmeticNs3666.norm_integral_eq_of_measurable_lem; exact dist_nonneg)
  rw [hn, zero_mul] at h
  exact abs_nonpos_iff.1 h

end AnalyticZeroFree
