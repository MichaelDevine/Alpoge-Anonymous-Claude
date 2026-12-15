import Proofs.CoreArithmetic.Bounded2CoreArithmeticEqPart22
import Proofs.CoreArithmetic.PolynomialRingsNs34CoreArithmeticEqPart3
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureEqPart91
import Proofs.ConvexMeasure.PlacedTensorLiouvilleMetricConvexMeasureEqPart2

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.CoreArithmeticNs2854.Bounded2
open PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666 CoreArithmeticNs176

theorem combinatorics_graph_eq_lem_2052 : IsCoreArithmeticEqPred2344 := by
  intro A q ι _ y y' h u g c m G r δ a b law hr hu sum_ne_zero_of_abs_lem close prop_fld_1612
  have hm : PlacedTensorLiouville.mass_2 (A.M.Sub Unit) = 1 := A.mass_2
  have abelianHeightsDef_526 : 0 ≤ r := hr ▸ convex_measure_eq_zero_lem_728 _
  have smul : ∀ (t : ℝ≥0) (x : A.M.F) n, (A.mvpoly_poly_coeff_ne_zero_lem q).b (t • x) n = t * (A.mvpoly_poly_coeff_ne_zero_lem q).b x n := fun t x n => by
    rw [← (A.mvpoly_poly_coeff_ne_zero_lem q).convex_measure_eq_lem_1024 t 0, FilteredRingGrading.convex_measure_eq_lem_2798]
  have IsSumZmodLePred8 : ∀ (x x' : A.M.F) (e : ℝ), dist x x' ≤ e →
      |(A.mvpoly_poly_coeff_ne_zero_lem q).b x ((A.mvpoly_poly_coeff_ne_zero_lem q).nu_2 ((m : ℝ≥0) • y)) - (A.mvpoly_poly_coeff_ne_zero_lem q).b x' ((A.mvpoly_poly_coeff_ne_zero_lem q).nu_2 ((m : ℝ≥0) • y))| ≤ e * (m * r) := fun x x' e he => by
    have := ((A.mvpoly_poly_coeff_ne_zero_lem q).abs_eq_zero_lem_218 x x').2.2.2.2 _ Chain2.o ((A.mvpoly_poly_coeff_ne_zero_lem q).abs_eq_zero_lem_218 ((m : ℝ≥0) • y) x).2.1 (A.mvpoly_poly_coeff_ne_zero_lem q).convex_measure_eq_zero_lem_570
    rw [(A.mvpoly_poly_coeff_ne_zero_lem q).convex_measure_eq_zero_lem_268, (A.mvpoly_poly_coeff_ne_zero_lem q).convex_measure_eq_zero_lem_268, sub_zero, sub_zero, (A.mvpoly_poly_coeff_ne_zero_lem q).abs_eq_zero_lem_38, FilteredRingGrading.abs_eq_lem_792, convex_measure_eq_lem_6884, hr] at this
    exact this.trans (mul_le_mul_of_nonneg_right ((FilteredRingGrading.abs_le_lem_1176 hm _ _).trans he) (by positivity))
  have label : ∀ i, c i * (m * (r ^ 2 - δ * r)) - a * (m * r) ≤ (A.mvpoly_poly_coeff_ne_zero_lem q).b (u i) ((A.mvpoly_poly_coeff_ne_zero_lem q).nu_2 ((m : ℝ≥0) • y)) := fun i => by
    have norm : norm_integral_eq_of_measurable_lem (g i • y).matrix_linear_eq_lem_3254 = r := by
      rw [← hr, ← (A.mvpoly_poly_coeff_ne_zero_lem q).abs_eq_zero_lem_38, ← (A.mvpoly_poly_coeff_ne_zero_lem q).abs_eq_zero_lem_38, show (A.mvpoly_poly_coeff_ne_zero_lem q).nu_2 (g i • y) = g i • (A.mvpoly_poly_coeff_ne_zero_lem q).nu_2 y from
        (A.convex_measure_eq_lem_3856 q (g i) y y Chain2.o).1, ← _root_.dist_smul (g i) ((A.mvpoly_poly_coeff_ne_zero_lem q).nu_2 y), (A.witt_subspace_eq_lem_2598 q (g i) Chain2.o).2]
    have own := ((A.mvpoly_poly_coeff_ne_zero_lem q).convex_measure_eq_zero_lem_526 (g i • y) ((m : ℝ≥0) • g i • y)).1
    have IsSumEqZeroPred6 := (abs_le.1 (E.PolynomialRingsNs34.abs_le_lem_1416 (A.mvpoly_poly_coeff_ne_zero_lem q) (g i • y) ((A.mvpoly_poly_coeff_ne_zero_lem q).nu_2 ((m : ℝ≥0) • y))
      ((A.mvpoly_poly_coeff_ne_zero_lem q).nu_2 ((m : ℝ≥0) • g i • y)))).1
    rw [FilteredRingGrading.abs_eq_lem_792, convex_measure_eq_lem_5064, convex_measure_eq_zero_lem_266, norm, NNReal.coe_natCast] at own
    rw [norm] at IsSumEqZeroPred6
    have low : m * (r ^ 2 - δ * r) ≤ (A.mvpoly_poly_coeff_ne_zero_lem q).b (g i • y) ((A.mvpoly_poly_coeff_ne_zero_lem q).nu_2 ((m : ℝ≥0) • y)) := by
      linarith [mul_le_mul_of_nonneg_left (sum_ne_zero_of_abs_lem i) abelianHeightsDef_526]
    have := (abs_le.1 (IsSumZmodLePred8 _ _ _ (hu i))).1
    rw [smul] at this
    linarith [mul_le_mul_of_nonneg_left low (c i).coe_nonneg]
  have IsConvexMeasureExistsPred58 := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => label i
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul, ← NNReal.coe_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at IsConvexMeasureExistsPred58
  have fibre := (abs_le.1 (IsSumZmodLePred8 _ _ _ close)).2
  rw [smul] at fibre
  have diff : (A.mvpoly_poly_coeff_ne_zero_lem q).b h ((A.mvpoly_poly_coeff_ne_zero_lem q).nu_2 ((m : ℝ≥0) • y)) - ∑ i, (A.mvpoly_poly_coeff_ne_zero_lem q).b (u i) ((A.mvpoly_poly_coeff_ne_zero_lem q).nu_2 ((m : ℝ≥0) • y)) ≤
      m * ((∑ i, c i : ℝ≥0) * (b - r ^ 2 + 2 * δ * r) + Fintype.card ι * a * r) := by
    linarith [mul_le_mul_of_nonneg_left prop_fld_1612 (∑ i, c i).coe_nonneg]
  simp only [ConvexMeasureReductionNs.logPrimeDef_12, Finset.sum_sub_distrib, ← Finset.mul_sum] at law
  linarith [mul_le_mul_of_nonneg_left diff (Real.log_natCast_nonneg q)]

end Arithmetic2.AllDegreesForm.CoreArithmeticNs2854.Bounded2
