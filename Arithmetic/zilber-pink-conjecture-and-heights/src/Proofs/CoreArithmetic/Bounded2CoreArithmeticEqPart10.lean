import Proofs.CoreArithmetic.Bounded2CoreArithmeticEqPart22
import Proofs.CoreArithmetic.CoreArithmeticNs1444CoreArithmeticLe
import Proofs.ConvexMeasure.FilteredRingGradingConvexMeasureLePart2
import Proofs.ConvexMeasure.ConvexMeasureNs2096ConvexMeasureLePart2

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.CoreArithmeticNs2854.Bounded2
open Arithmetic2.E.CoreArithmeticNs3364 (IsWittSubspaceLePred124 matrix_linear_exists_lem_20)
open Arithmetic2.E (convexMeasureDef_52 MatrixLinearNs2764 convexMeasureDef_90)
open PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666

private theorem core_arithmetic_eq_lem_12132 {A : ConvexMeasureReductionNs} (g : SchemesCurvesNs400) (T : A.M.Sub Unit) :
    A.toConvexMeasureNs210.matrix_linear_eq_lem_120 g (FilteredRingGrading.propIndicator T) = FilteredRingGrading.propIndicator (A.convexMeasureDef_344 g T) := by
  refine FilteredRingGrading.ext (funext fun a => ?_)
  rw [A.toConvexMeasureNs210.convex_measure_eq_lem_2926]
  simp only [FilteredRingGrading.convex_measure_le_lem_1502]
  split_ifs <;> simp [ConvexMeasureReductionNs.convexMeasureDef_344]

private theorem core_arithmetic_eq_lem_17236 {A : ConvexMeasureReductionNs} (g : SchemesCurvesNs400) (y : A.M.F) :
    A.toConvexMeasureNs210.matrix_linear_eq_lem_120 g y.matrix_linear_eq_lem_3254 = (A.toConvexMeasureNs210.matrix_linear_eq_lem_120 g y).matrix_linear_eq_lem_3254 := by
  show A.toConvexMeasureNs210.matrix_linear_eq_lem_120 g (y.convex_measure_eq_lem_126 (-y.integrable_integral_eq_of_tendsto_lem)) =
    (A.toConvexMeasureNs210.matrix_linear_eq_lem_120 g y).convex_measure_eq_lem_126 (-(A.toConvexMeasureNs210.matrix_linear_eq_lem_120 g y).integrable_integral_eq_of_tendsto_lem)
  rw [A.toConvexMeasureNs210.convex_measure_eq_lem_1200, A.toConvexMeasureNs210.convex_measure_eq_lem_6816]

private theorem core_arithmetic_eq_lem_24770 {A : ConvexMeasureReductionNs} (g : SchemesCurvesNs400) (S : A.M.Sub Unit) : A.convexMeasureDef_344 g (A.convexMeasureDef_344 g⁻¹ S) = S := by
  simp only [ConvexMeasureReductionNs.convexMeasureDef_344]
  rw [← A.arithmeticAction.mul g g⁻¹ Unit S, mul_inv_cancel, A.arithmeticAction.one]

theorem core_arithmetic_eq_lem_14504 : IsCoreArithmeticEqPred2396 := by
  intro A C J c combinatoricsGraphDef_120 eL eg q Λ p g x x' S K absDef_436 hS hK hp matrix_eq_zero_lem_168 hc hx' hU hL hg
  have hm : PlacedTensorLiouville.mass_2 (A.M.Sub Unit) = 1 := A.mass_2
  have val_fld_6544 : A.convexMeasureDef_344 g (A.convexMeasureDef_344 g⁻¹ S) = S := core_arithmetic_eq_lem_24770 g S
  have h_step_hyp_35412 : A.ConvexMeasureNs104 (A.convexMeasureDef_344 g⁻¹ S) := hS.arithmeticAction g⁻¹
  have matrix_linear_lt_lem_352 := (absDef_436.matrix_linear_le_of_matrix_lem_70 q p S K hS hK).2
  have h_eq_hyp_2416 := hU (S ⊔ K) (Or.inl rfl)
  have h_eq_hyp_8830 := hU (S ⊓ K) (Or.inr rfl)
  have h_step_hyp_62784 := hL K
  have h_eq_hyp_9220 := hL (A.convexMeasureDef_344 g⁻¹ S)
  have h_eq_hyp_4148 := (absDef_436.inv q g p).1 _ h_step_hyp_35412
  have h_eq_hyp_1142 := (absDef_436.inv q g Λ).1 _ h_step_hyp_35412
  rw [val_fld_6544] at h_eq_hyp_4148 h_eq_hyp_1142
  have hgp : (A.mvpoly_poly_coeff_ne_zero_lem q).convex_measure_eq_lem_7024 (g • p) = 0 := by rw [(A.witt_subspace_eq_lem_2598 q g p).1]; exact hp
  have t2 := (absDef_436.IsSumZmodLePred8 q (g • p) p hgp hp).1 S
  have h_eq_hyp_7284 := (abs_le.1 t2).2
  have e1 : ∀ T : A.M.Sub Unit, tensorLiouvilleDef_126 (FilteredRingGrading.propIndicator T).matrix_linear_eq_lem_3254 x.matrix_linear_eq_lem_3254 = tensorLiouvilleDef_126 (FilteredRingGrading.propIndicator T) x - val T * x.integrable_integral_eq_of_tendsto_lem := fun T => by
    rw [FilteredRingGrading.convex_measure_eq_lem_3122 hm, FilteredRingGrading.convex_measure_eq_lem_3758]
  have h_step_hyp_33734 : tensorLiouvilleDef_126 (FilteredRingGrading.propIndicator (A.convexMeasureDef_344 g⁻¹ S)).matrix_linear_eq_lem_3254 x.matrix_linear_eq_lem_3254 = tensorLiouvilleDef_126 (FilteredRingGrading.propIndicator S) (g • x) - val S * x.integrable_integral_eq_of_tendsto_lem := by
    rw [← A.toConvexMeasureNs210.convex_measure_eq_lem_6266 g, core_arithmetic_eq_lem_17236, core_arithmetic_eq_lem_17236, core_arithmetic_eq_lem_12132, val_fld_6544, FilteredRingGrading.convex_measure_eq_lem_3122 hm, FilteredRingGrading.convex_measure_eq_lem_3758,
      A.toConvexMeasureNs210.convex_measure_eq_lem_6816]
    rfl
  have artin_galois_eq_of_mvpoly_poly_lem_238 := FilteredRingGrading.convex_measure_le_lem_2190 (le_sup_right : K ≤ S ⊔ K) hc
  have card_mem_lem_36 := FilteredRingGrading.convex_measure_le_lem_3450 (inf_le_left : S ⊓ K ≤ S) hx'
  have n1 := convex_measure_le_lem_66 (FilteredRingGrading.propIndicator S) x' x
  have polynomial_rings_not_lem_24 := convex_measure_le_lem_66 (FilteredRingGrading.propIndicator (S ⊓ K)) x x'
  have convexMeasureDef_106 := convex_measure_le_lem_66 (FilteredRingGrading.propIndicator S) x (g • x)
  have mvpoly_poly_eq_lem_1986 := PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs2096.convex_measure_le_lem_1518 hm S
  have polynomial_rings_eq_lem_4406 := PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs2096.convex_measure_le_lem_1518 hm (S ⊓ K)
  have d1 : norm_integral_eq_of_measurable_lem (FilteredRingGrading.propIndicator S) * dist x' x ≤ dist x x' := by
    rw [dist_comm]; exact mul_le_of_le_one_left dist_nonneg mvpoly_poly_eq_lem_1986
  have d2 : norm_integral_eq_of_measurable_lem (FilteredRingGrading.propIndicator (S ⊓ K)) * dist x x' ≤ dist x x' := mul_le_of_le_one_left dist_nonneg polynomial_rings_eq_lem_4406
  have d3 : norm_integral_eq_of_measurable_lem (FilteredRingGrading.propIndicator S) * dist x (g • x) ≤ dist (g • x) x := by
    rw [dist_comm]; exact mul_le_of_le_one_left dist_nonneg mvpoly_poly_eq_lem_1986
  have absDef_164 : val (S ⊔ K) * x.integrable_integral_eq_of_tendsto_lem + val (S ⊓ K) * x.integrable_integral_eq_of_tendsto_lem = val S * x.integrable_integral_eq_of_tendsto_lem + val K * x.integrable_integral_eq_of_tendsto_lem := by
    rw [← add_mul, ← add_mul, ConvexMeasureNs2062.matrix_linear_exists_of_matrix_lem_30]
  have hrel := ConvexMeasureNs2062.convex_measure_eq_zero_lem_872 S K
  have hB : tensorLiouvilleDef_126 (FilteredRingGrading.propIndicator (S ⊔ K)).matrix_linear_eq_lem_3254 x.matrix_linear_eq_lem_3254 + tensorLiouvilleDef_126 (FilteredRingGrading.propIndicator (S ⊓ K)).matrix_linear_eq_lem_3254 x.matrix_linear_eq_lem_3254 - tensorLiouvilleDef_126 (FilteredRingGrading.propIndicator K).matrix_linear_eq_lem_3254 x.matrix_linear_eq_lem_3254 -
      tensorLiouvilleDef_126 (FilteredRingGrading.propIndicator (A.convexMeasureDef_344 g⁻¹ S)).matrix_linear_eq_lem_3254 x.matrix_linear_eq_lem_3254 ≤ c * ConvexMeasureNs2062.rel S K + (dist (g • x) x + 2 * dist x x') := by
    rw [e1, e1, e1, h_step_hyp_33734, hrel]
    linarith
  have hJB := mul_le_mul_of_nonneg_left hB matrix_eq_zero_lem_168
  linarith

end Arithmetic2.AllDegreesForm.CoreArithmeticNs2854.Bounded2
