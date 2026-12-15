import Proofs.CoreArithmetic.CoreArithmeticNs2854CoreArithmeticEq
import Proofs.CoreArithmetic.PolynomialRingsNs34CoreArithmeticEqPart3
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureLePart64
import Proofs.ConvexMeasure.PlacedTensorLiouvilleMetricConvexMeasureEqPart2
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureLePart36

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.CoreArithmeticNs2854
open PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666 CoreArithmeticNs176

namespace CoreArithmeticNs142
theorem core_arithmetic_le_lem_1752 {L : Type*} [CoreArithmeticExtendNs4 L] (u w : FilteredRingGrading L) : (u ⊞₂ w).matrix_linear_eq_lem_3254 = u.matrix_linear_eq_lem_3254 ⊞₂ w.matrix_linear_eq_lem_3254 := by
  symm
  rw [FilteredRingGrading.matrix_linear_eq_lem_3254, FilteredRingGrading.matrix_linear_eq_lem_3254, FilteredRingGrading.matrix_linear_eq_lem_3254, FilteredRingGrading.convex_measure_eq_lem_6664, CoreArithmeticNs3666.convex_measure_eq_lem_5090, FilteredRingGrading.convex_measure_eq_lem_6664, CoreArithmeticNs3666.convex_measure_eq_lem_5090,
    FilteredRingGrading.convex_measure_eq_lem_364, FilteredRingGrading.convex_measure_eq_lem_1062, neg_add_rev]

theorem core_arithmetic_le_lem_534 {s D e : ℝ} (h : s ^ 2 - e ≤ s * D) : s ^ 2 - 2 * e ≤ D ^ 2 := by nlinarith [sq_nonneg (D - s)]

variable {𝔏 : Type} [CoreArithmeticExtendNs4 𝔏] (v : Place 𝔏)
theorem core_arithmetic_le_lem_6298 {x x' : FilteredRingGrading 𝔏} {c : ℝ} (h : v.b x' (v.nu_2 x) - tensorLiouvilleDef_126 x.matrix_linear_eq_lem_3254 x'.matrix_linear_eq_lem_3254 ≤ c)
    (h' : v.b x (v.nu_2 x') - tensorLiouvilleDef_126 x'.matrix_linear_eq_lem_3254 x.matrix_linear_eq_lem_3254 ≤ c) :
    dist x.matrix_linear_eq_lem_3254 x'.matrix_linear_eq_lem_3254 ^ 2 - 6 * c - 4 * (norm_integral_eq_of_measurable_lem x.matrix_linear_eq_lem_3254 * √c) ≤ dist (v.nu_2 x) (v.nu_2 x') ^ 2 := by
  have short : ∀ y z, dist (v.nu_2 y) (v.nu_2 z) ≤ dist y.matrix_linear_eq_lem_3254 z.matrix_linear_eq_lem_3254 := fun y z => (v.abs_eq_zero_lem_218 y z).1
  have two : (x ⊞₂ (2 : ℝ≥0) • x').matrix_linear_eq_lem_3254 = x.matrix_linear_eq_lem_3254 ⊞₂ (2 : ℝ≥0) • x'.matrix_linear_eq_lem_3254 := by rw [core_arithmetic_le_lem_1752, FilteredRingGrading.abs_eq_lem_792]
  have h_le_hyp_13004 : tensorLiouvilleDef_126 x.matrix_linear_eq_lem_3254 x'.matrix_linear_eq_lem_3254 + 2 * norm_integral_eq_of_measurable_lem x'.matrix_linear_eq_lem_3254 ^ 2 ≤ tensorLiouvilleDef_126 x'.matrix_linear_eq_lem_3254 (x.matrix_linear_eq_lem_3254 ⊞₂ (2 : ℝ≥0) • x'.matrix_linear_eq_lem_3254) := by
    have := convex_measure_le_lem_3684 x'.matrix_linear_eq_lem_3254 x.matrix_linear_eq_lem_3254 ((2 : ℝ≥0) • x'.matrix_linear_eq_lem_3254)
    rwa [convex_measure_eq_lem_5064, convex_measure_eq_zero_lem_266, convex_measure_eq_lem_500, NNReal.coe_ofNat] at this
  have d₀₁ : dist (v.nu_2 (x ⊞₂ x')) (v.nu_2 x) ≤ norm_integral_eq_of_measurable_lem x'.matrix_linear_eq_lem_3254 := E.PolynomialRingsNs34.core_arithmetic_le_lem_3248 v x x'
  have d₁₂ : dist (v.nu_2 (x ⊞₂ x')) (v.nu_2 (x ⊞₂ (2 : ℝ≥0) • x')) ≤ norm_integral_eq_of_measurable_lem x'.matrix_linear_eq_lem_3254 := by
    refine (short _ _).trans ?_
    have e : (2 : ℝ≥0) • x'.matrix_linear_eq_lem_3254 = x'.matrix_linear_eq_lem_3254 ⊞₂ x'.matrix_linear_eq_lem_3254 := by
      simpa only [one_smul, one_add_one_eq_two] using (convex_measure_mem_lem_142 1 1 x'.matrix_linear_eq_lem_3254).symm
    rw [two, core_arithmetic_le_lem_1752, e]
    simpa only [dist_self, zero_add, convex_measure_le_lem_3588] using convex_measure_eq_lem_7224 x.matrix_linear_eq_lem_3254 x'.matrix_linear_eq_lem_3254 x.matrix_linear_eq_lem_3254 (x'.matrix_linear_eq_lem_3254 ⊞₂ x'.matrix_linear_eq_lem_3254)
  have h_step_hyp_16392 : norm_integral_eq_of_measurable_lem x'.matrix_linear_eq_lem_3254 ^ 2 - 2 * (c / 2) ≤ (dist (v.nu_2 x) (v.nu_2 (x ⊞₂ (2 : ℝ≥0) • x')) / 2) ^ 2 := by
    refine core_arithmetic_le_lem_534 ?_
    have IsSumZmodLePred8 := (abs_le.1 (E.PolynomialRingsNs34.abs_le_lem_1416 v x' (v.nu_2 x) (v.nu_2 (x ⊞₂ (2 : ℝ≥0) • x')))).1
    have low := (v.convex_measure_eq_zero_lem_526 x' (x ⊞₂ (2 : ℝ≥0) • x')).1
    rw [two] at low
    linarith
  have sum_ne_zero_of_abs_lem : dist (v.nu_2 (x ⊞₂ x')) (mid (v.nu_2 x) (v.nu_2 (x ⊞₂ (2 : ℝ≥0) • x'))) ≤ √c := by
    refine Real.le_sqrt_of_sq_le ((tendsto_le_lem_12 _ _ _).trans ?_)
    have h₁ := pow_le_pow_left₀ dist_nonneg d₀₁ 2
    have h₂ := pow_le_pow_left₀ dist_nonneg d₁₂ 2
    linarith
  have log_eventually_lem_8 : norm_integral_eq_of_measurable_lem x.matrix_linear_eq_lem_3254 ^ 2 - 2 * (c + norm_integral_eq_of_measurable_lem x.matrix_linear_eq_lem_3254 * √c) ≤
      dist (v.nu_2 x') (mid (v.nu_2 x) (v.nu_2 (x ⊞₂ (2 : ℝ≥0) • x'))) ^ 2 := by
    refine core_arithmetic_le_lem_534 ?_
    have IsSumZmodLePred8 := (abs_le.1 (E.PolynomialRingsNs34.abs_le_lem_1416 v x (v.nu_2 x') (v.nu_2 (x ⊞₂ x')))).1
    have low := (v.convex_measure_eq_zero_lem_526 x (x ⊞₂ x')).1
    have sup := convex_measure_le_lem_3684 x.matrix_linear_eq_lem_3254 x.matrix_linear_eq_lem_3254 x'.matrix_linear_eq_lem_3254
    have det_eq_lem_342 := mul_le_mul_of_nonneg_left ((dist_triangle_right (v.nu_2 x') (v.nu_2 (x ⊞₂ x')) _).trans
      (add_le_add le_rfl sum_ne_zero_of_abs_lem)) (convex_measure_eq_zero_lem_728 x.matrix_linear_eq_lem_3254)
    rw [core_arithmetic_le_lem_1752] at low
    rw [convex_measure_eq_zero_lem_266] at sup
    rw [convex_measure_eq_lem_500] at h'
    linarith
  have side : dist (v.nu_2 x') (v.nu_2 (x ⊞₂ (2 : ℝ≥0) • x')) ^ 2 ≤ norm_integral_eq_of_measurable_lem x.matrix_linear_eq_lem_3254 ^ 2 + norm_integral_eq_of_measurable_lem x'.matrix_linear_eq_lem_3254 ^ 2 + 2 * tensorLiouvilleDef_126 x.matrix_linear_eq_lem_3254 x'.matrix_linear_eq_lem_3254 := by
    refine (pow_le_pow_left₀ dist_nonneg (short _ _) 2).trans ?_
    rw [two, abs_le_lem_16, convex_measure_le_lem_3988, convex_measure_eq_lem_6884, convex_measure_eq_lem_5064, NNReal.coe_ofNat]
    linarith
  have cn := tendsto_le_lem_12 (v.nu_2 x) (v.nu_2 (x ⊞₂ (2 : ℝ≥0) • x')) (v.nu_2 x')
  rw [abs_le_lem_16, dist_comm]
  linarith
end CoreArithmeticNs142

theorem core_arithmetic_le_lem_1788 : IsCoreArithmeticEqPred2442 := by
  intro 𝔏 _ v x x' T c h h'
  have c0 : 0 ≤ c := le_trans (sub_nonneg.2 (v.convex_measure_eq_zero_lem_526 x x').1) (convex_measure_eq_lem_500 x.matrix_linear_eq_lem_3254 x'.matrix_linear_eq_lem_3254 ▸ h')
  have mean : ((2 : ℝ≥0)⁻¹ • (x ⊞₂ x')).matrix_linear_eq_lem_3254 = mid x.matrix_linear_eq_lem_3254 x'.matrix_linear_eq_lem_3254 := by
    rw [FilteredRingGrading.abs_eq_lem_792, CoreArithmeticNs142.core_arithmetic_le_lem_1752, convex_measure_le_lem_1232, one_div]
  have det_eq_lem_278 : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by norm_num
  have d₁ : dist (v.nu_2 ((2 : ℝ≥0)⁻¹ • (x ⊞₂ x'))) (v.nu_2 x) ≤ 1 / 2 * dist x.matrix_linear_eq_lem_3254 x'.matrix_linear_eq_lem_3254 := by
    refine (v.abs_eq_zero_lem_218 _ _).1.trans_eq ?_
    rw [mean, dist_comm, mid, convex_measure_mem_lem_296 _ _ det_eq_lem_278]
  have d₂ : dist (v.nu_2 ((2 : ℝ≥0)⁻¹ • (x ⊞₂ x'))) (v.nu_2 x') ≤ (1 - 1 / 2) * dist x.matrix_linear_eq_lem_3254 x'.matrix_linear_eq_lem_3254 := by
    refine (v.abs_eq_zero_lem_218 _ _).1.trans_eq ?_
    rw [mean, mid, convex_measure_eq_lem_434 _ _ det_eq_lem_278]
  have sum_ne_zero_of_abs_lem : dist (v.nu_2 ((2 : ℝ≥0)⁻¹ • (x ⊞₂ x'))) (mid (v.nu_2 x) (v.nu_2 x')) ≤ √(2 * c + norm_integral_eq_of_measurable_lem x.matrix_linear_eq_lem_3254 * √c) := by
    refine Real.le_sqrt_of_sq_le ((tendsto_le_lem_12 _ _ _).trans ?_)
    have h₁ := pow_le_pow_left₀ dist_nonneg d₁ 2
    have h₂ := pow_le_pow_left₀ dist_nonneg d₂ 2
    have h₃ := CoreArithmeticNs142.core_arithmetic_le_lem_6298 v h h'
    linarith
  have core_arithmetic_prop_lem_402 := v.abs_le_lem_368 T (v.nu_2 x) (v.nu_2 x') _ det_eq_lem_278
  have IsSumZmodLePred8 := (abs_le.1 (E.PolynomialRingsNs34.abs_le_lem_1416 v T (v.nu_2 ((2 : ℝ≥0)⁻¹ • (x ⊞₂ x'))) (mid (v.nu_2 x) (v.nu_2 x')))).1
  have := mul_le_mul_of_nonneg_left sum_ne_zero_of_abs_lem (convex_measure_eq_zero_lem_728 T.matrix_linear_eq_lem_3254)
  rw [mid] at IsSumZmodLePred8 this
  linarith

end Arithmetic2.AllDegreesForm.CoreArithmeticNs2854
