import Proofs.CoreArithmetic.CoreArithmeticNs3364CoreArithmeticStruct360
import Proofs.CoreArithmetic.CoreArithmeticNs1444CoreArithmeticLePart2
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureMemPart5
import Proofs.MatrixLinear.PlacedTensorLiouvilleConvexMeasure4
import Proofs.ConvexMeasure.ConvexMeasureOrderNs4OrderSumMem1660
import Proofs.WittSubspace.PlacedTensorLiouvilleSumMem2178Part2
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureNs504Part2
import Proofs.ConvexMeasure.PlacedTensorLiouvilleSumIntegralMemPart2
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureLePart64
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureLePart49
import Proofs.ConvexMeasure.PlacedTensorLiouvilleMetricConvexMeasureEqPart2

open scoped NNReal
noncomputable section
namespace Arithmetic2.E.CoreArithmeticNs3364
open PlacedTensorLiouville CoreArithmeticNs3666

private theorem core_arithmetic_le_lem_784 {L : Type*} [CoreArithmeticExtendNs4 L] (u v : FilteredRingGrading L) : u.matrix_linear_eq_lem_3254 ⊞₂ v.matrix_linear_eq_lem_3254 = (u ⊞₂ v).matrix_linear_eq_lem_3254 := by
  rw [FilteredRingGrading.matrix_linear_eq_lem_3254, FilteredRingGrading.matrix_linear_eq_lem_3254, FilteredRingGrading.matrix_linear_eq_lem_3254, FilteredRingGrading.convex_measure_eq_lem_6664, CoreArithmeticNs3666.convex_measure_eq_lem_5090, FilteredRingGrading.convex_measure_eq_lem_6664, CoreArithmeticNs3666.convex_measure_eq_lem_5090,
    FilteredRingGrading.convex_measure_eq_lem_364, FilteredRingGrading.convex_measure_eq_lem_1062, neg_add_rev]

private theorem core_arithmetic_le_lem_3146 {a v e s k δ : ℝ} (a0 : 0 ≤ a) (v0 : 0 ≤ v) (e0 : 0 ≤ e) (e1 : e ≤ 1) (linear_recurrence_eq_lem_476 : 0 ≤ k)
    (δ0 : 0 ≤ δ) (matrix_linear_eq_lem_4296 : v ^ 2 = a ^ 2 + k ^ 2 * e ^ 2 + 2 * (k * s)) (hcs : s ≤ e * a) :
    -a ^ 2 + δ * a + v * a + δ * v ≤ k * s + k ^ 2 / 2 + δ * (2 * a + k) := by
  have matrix_linear_exists_of_surj_lem : k * s ≤ k * (e * a) := mul_le_mul_of_nonneg_left hcs linear_recurrence_eq_lem_476
  have h1 : v ^ 2 ≤ (a + k * e) ^ 2 := by nlinarith
  have polynomial_rings_lt_lem_158 : 0 ≤ a + k * e := add_nonneg a0 (mul_nonneg linear_recurrence_eq_lem_476 e0)
  have h2 : v ≤ a + k * e := by nlinarith
  have polynomial_rings_eq_lem_5740 : k * e ≤ k := mul_le_of_le_one_right linear_recurrence_eq_lem_476 e1
  have matrix_linear_eq_lem_6442 : k ^ 2 * e ^ 2 ≤ k ^ 2 := mul_le_of_le_one_right (sq_nonneg k) (pow_le_one₀ e0 e1)
  have h_le_hyp_8316 : δ * v ≤ δ * (a + k) := mul_le_mul_of_nonneg_left (by linarith) δ0
  nlinarith [sq_nonneg (v - a)]

theorem log_le_lem_796 : IsCoreArithmeticEqPred1882 := by
  intro core_arithmetic_prop_lem_3032 A d C J δ X Y q Λ p x T R k hB hR hk hx hxR hT hΛ hp matrix_eq_zero_lem_168 hδ hdist hb hX hY
  show (k : ℝ) * PolynomialRingsNs34.MatrixLinearNs1182 d q p T ≤ X + Y + C * R * Real.log (2 * R) +
    J * (k * tensorLiouvilleDef_126 (FilteredRingGrading.propIndicator T).matrix_linear_eq_lem_3254 x.matrix_linear_eq_lem_3254 + (k : ℝ) ^ 2 / 2 + δ * (2 * norm_integral_eq_of_measurable_lem x.matrix_linear_eq_lem_3254 + k))
  have hX' : -PolynomialRingsNs34.logPrimeDef_12 d q Λ (x ⊞₂ (k : ℝ≥0) • FilteredRingGrading.propIndicator T) ≤ X := hX
  have hY' : PolynomialRingsNs34.logPrimeDef_12 d q Λ x ≤ Y := hY
  have h_log_le_hyp_648 : Real.log q * dist p Λ ≤ J * (norm_integral_eq_of_measurable_lem x.matrix_linear_eq_lem_3254 + δ) := hdist
  have hb' : Real.log q * (A.pl q).b x Λ + J * norm_integral_eq_of_measurable_lem x.matrix_linear_eq_lem_3254 ^ 2 - δ * J * norm_integral_eq_of_measurable_lem x.matrix_linear_eq_lem_3254 ≤ Real.log q * (A.pl q).b x p := by
    rw [← convex_measure_eq_zero_lem_266]; exact hb
  have hI : A.ConvexMeasureReductionNs2 ((k : ℝ≥0) • FilteredRingGrading.propIndicator T) := (MatrixLinearNs110.ConvexMeasureReductionNs2.propIndicator hT).smul _
  have hIR : ConvexMeasureNs2026.ConvexMeasureNs836 ((k : ℝ≥0) • FilteredRingGrading.propIndicator T) R :=
    ((Heights.ConvexMeasureOrderNs4.convex_measure_iff_lem_88 T).smul k).mono (by simpa using hk)
  have matrix_linear_le_lem_2088 := core_arithmetic_prop_lem_3032.exact.matrix_linear_le_lem_2088 A d q p hp
  have hind : PolynomialRingsNs34.logPrimeDef_12 d q p ((k : ℝ≥0) • FilteredRingGrading.propIndicator T) = -((k : ℝ) * PolynomialRingsNs34.MatrixLinearNs1182 d q p T) := by
    rw [matrix_linear_le_lem_2088.1 T (k : ℝ≥0), NNReal.coe_natCast]
  have prod_prop_lem : PolynomialRingsNs34.logPrimeDef_12 d q p (x ⊞₂ (k : ℝ≥0) • FilteredRingGrading.propIndicator T) ≤
      PolynomialRingsNs34.logPrimeDef_12 d q p x + PolynomialRingsNs34.logPrimeDef_12 d q p ((k : ℝ≥0) • FilteredRingGrading.propIndicator T) + C * R * Real.log (2 * R) :=
    matrix_linear_le_lem_2088.2 C x ((k : ℝ≥0) • FilteredRingGrading.propIndicator T) R hB hR hx hI hxR hIR
  have hlip : |PolynomialRingsNs34.logPrimeDef_12 d q p (x ⊞₂ (k : ℝ≥0) • FilteredRingGrading.propIndicator T) - PolynomialRingsNs34.logPrimeDef_12 d q Λ (x ⊞₂ (k : ℝ≥0) • FilteredRingGrading.propIndicator T)| ≤
      Real.log q * (norm_integral_eq_of_measurable_lem (x ⊞₂ (k : ℝ≥0) • FilteredRingGrading.propIndicator T).matrix_linear_eq_lem_3254 * dist p Λ) :=
    (core_arithmetic_prop_lem_3032.exact.t2 A d q p Λ hp hΛ).2.1 _
  have h_eq_hyp_7488 := (abs_le.1 hlip).1
  have hxp : PolynomialRingsNs34.logPrimeDef_12 d q p x = PolynomialRingsNs34.logPrimeDef_12 d q Λ x + Real.log q * ((A.pl q).b x Λ - (A.pl q).b x p) := by
    unfold PolynomialRingsNs34.logPrimeDef_12; ring
  have e1 : norm_integral_eq_of_measurable_lem (FilteredRingGrading.propIndicator T).matrix_linear_eq_lem_3254 ≤ 1 := by
    simpa using CoreArithmeticNs1568.matrix_linear_le_lem_668 (Heights.ConvexMeasureOrderNs4.convex_measure_iff_lem_88 (M := A.M) T)
  have hV : (x ⊞₂ (k : ℝ≥0) • FilteredRingGrading.propIndicator T).matrix_linear_eq_lem_3254 = x.matrix_linear_eq_lem_3254 ⊞₂ (k : ℝ≥0) • (FilteredRingGrading.propIndicator T).matrix_linear_eq_lem_3254 := by
    rw [← core_arithmetic_le_lem_784, FilteredRingGrading.abs_eq_lem_792]
  have matrix_linear_eq_lem_4296 : norm_integral_eq_of_measurable_lem (x ⊞₂ (k : ℝ≥0) • FilteredRingGrading.propIndicator T).matrix_linear_eq_lem_3254 ^ 2 =
      norm_integral_eq_of_measurable_lem x.matrix_linear_eq_lem_3254 ^ 2 + (k : ℝ) ^ 2 * norm_integral_eq_of_measurable_lem (FilteredRingGrading.propIndicator T).matrix_linear_eq_lem_3254 ^ 2 + 2 * ((k : ℝ) * tensorLiouvilleDef_126 (FilteredRingGrading.propIndicator T).matrix_linear_eq_lem_3254 x.matrix_linear_eq_lem_3254) := by
    rw [hV, convex_measure_le_lem_3988, convex_measure_eq_lem_6884, convex_measure_eq_lem_5064, convex_measure_eq_lem_500 x.matrix_linear_eq_lem_3254, NNReal.coe_natCast, mul_pow]
  have hcs : tensorLiouvilleDef_126 (FilteredRingGrading.propIndicator T).matrix_linear_eq_lem_3254 x.matrix_linear_eq_lem_3254 ≤ norm_integral_eq_of_measurable_lem x.matrix_linear_eq_lem_3254 * norm_integral_eq_of_measurable_lem (FilteredRingGrading.propIndicator T).matrix_linear_eq_lem_3254 :=
    (le_abs_self _).trans ((abs_le_lem_606 _ _).trans_eq (mul_comm _ _))
  set a := norm_integral_eq_of_measurable_lem x.matrix_linear_eq_lem_3254
  set v := norm_integral_eq_of_measurable_lem (x ⊞₂ (k : ℝ≥0) • FilteredRingGrading.propIndicator T).matrix_linear_eq_lem_3254
  set e := norm_integral_eq_of_measurable_lem (FilteredRingGrading.propIndicator T).matrix_linear_eq_lem_3254
  set s := tensorLiouvilleDef_126 (FilteredRingGrading.propIndicator T).matrix_linear_eq_lem_3254 x.matrix_linear_eq_lem_3254
  have a0 : 0 ≤ a := convex_measure_eq_zero_lem_728 _
  have v0 : 0 ≤ v := convex_measure_eq_zero_lem_728 _
  have e0 : 0 ≤ e := convex_measure_eq_zero_lem_728 _
  have linear_recurrence_eq_lem_476 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have key := core_arithmetic_le_lem_3146 a0 v0 e0 e1 linear_recurrence_eq_lem_476 hδ matrix_linear_eq_lem_4296 (by rw [mul_comm]; exact hcs)
  have h_eq_hyp_5692 := mul_le_mul_of_nonneg_left key matrix_eq_zero_lem_168
  have h_step_hyp_42908 := mul_le_mul_of_nonneg_left h_log_le_hyp_648 v0
  have h_le_hyp_15230 : PolynomialRingsNs34.logPrimeDef_12 d q p x ≤ Y - J * a ^ 2 + δ * J * a := by linarith
  have h_step_hyp_33630 : -PolynomialRingsNs34.logPrimeDef_12 d q p (x ⊞₂ (k : ℝ≥0) • FilteredRingGrading.propIndicator T) ≤ X + v * (J * (a + δ)) := by linarith
  have h_le_hyp_4844 : (k : ℝ) * PolynomialRingsNs34.MatrixLinearNs1182 d q p T ≤
      PolynomialRingsNs34.logPrimeDef_12 d q p x - PolynomialRingsNs34.logPrimeDef_12 d q p (x ⊞₂ (k : ℝ≥0) • FilteredRingGrading.propIndicator T) + C * R * Real.log (2 * R) := by linarith
  linarith

end Arithmetic2.E.CoreArithmeticNs3364
