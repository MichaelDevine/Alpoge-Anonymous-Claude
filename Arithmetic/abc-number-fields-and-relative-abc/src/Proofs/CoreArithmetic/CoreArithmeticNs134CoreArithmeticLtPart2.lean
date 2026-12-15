import Proofs.CoreArithmetic.CoreArithmeticNs1126CoreArithmeticNs710Part2
import Proofs.CoreArithmetic.PolynomialRingsNs34CoreArithmeticEqPart6

open scoped NNReal
noncomputable section
namespace Arithmetic2.AllDegreesForm.CoreArithmeticNs134
open PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666 NumberField WittSubspaceNs70 Arithmetic2.AllDegreesForm Arithmetic2.AllDegreesForm.CoreArithmeticNs2854 Arithmetic2.E.PolynomialRingsNs34

theorem core_arithmetic_lt_lem_590 (polynomial_rings_eq_lem_5996 : CoreArithmeticNs1126.ConvexMeasureNs636) : IsPrimeLePred14 := by
  intro A q w Θ R N m IsProdLePred14 h_step_hyp_16390 hw hΘ hN
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hvol : (A.mvpoly_poly_coeff_ne_zero_lem q).convex_measure_eq_lem_7024 ((A.mvpoly_poly_coeff_ne_zero_lem q).nu_2 (m • w)) = 0 := ((A.mvpoly_poly_coeff_ne_zero_lem q).abs_eq_zero_lem_218 (m • w) (m • w)).2.1
  have submodule_eq_lem_196 : ConvexMeasureNs1194 ((N : ℝ≥0) • w) 1 ((N * R : ℕ) : ℝ) := convex_measure_iff_lem_166.2 (by simpa using hw.smul N)
  have mΘ : ConvexMeasureNs1194 Θ 1 ((N * R : ℕ) : ℝ) :=
    (convex_measure_iff_lem_166.2 hΘ).convex_measure_lt_lem_136 (by exact_mod_cast Nat.le_mul_of_pos_left R hN)
  have hcol := polynomial_rings_eq_lem_5996 A one_pos (IsProdLePred14.smul _) h_step_hyp_16390 submodule_eq_lem_196 mΘ q _ hvol
  have h1 := ((A.mvpoly_poly_coeff_ne_zero_lem q).convex_measure_eq_zero_lem_526 ((N : ℝ≥0) • w) (m • w)).1
  rw [FilteredRingGrading.abs_eq_lem_792, FilteredRingGrading.abs_eq_lem_792, convex_measure_le_lem_1476, convex_measure_eq_zero_lem_266] at h1
  have h2 := (abs_le.1 ((A.mvpoly_poly_coeff_ne_zero_lem q).abs_le_lem_1136 ((N : ℝ≥0) • w ⊞₂ Θ) ((A.mvpoly_poly_coeff_ne_zero_lem q).nu_2 (m • w)))).2
  rw [(A.mvpoly_poly_coeff_ne_zero_lem q).abs_eq_zero_lem_38, FilteredRingGrading.abs_eq_lem_792, convex_measure_eq_lem_6884] at h2
  have h3 := (A.mvpoly_poly_coeff_ne_zero_lem q).convex_measure_eq_lem_1024 m 0 Θ ((A.mvpoly_poly_coeff_ne_zero_lem q).nu_2 (m • w))
  rw [FilteredRingGrading.convex_measure_eq_lem_2798] at h3
  have hsq := convex_measure_le_lem_3988 ((N : ℝ≥0) • w.matrix_linear_eq_lem_3254) Θ.matrix_linear_eq_lem_3254
  rw [← FilteredRingGrading.abs_eq_lem_792, core_arithmetic_eq_lem_3290, FilteredRingGrading.abs_eq_lem_792, convex_measure_eq_lem_6884, convex_measure_eq_lem_1146] at hsq
  simp only [NNReal.coe_natCast] at h1 hsq
  have h_eq_hyp_2778 := core_arithmetic_le_lem_2080 (W := norm_integral_eq_of_measurable_lem w.matrix_linear_eq_lem_3254) (B := norm_integral_eq_of_measurable_lem ((N : ℝ≥0) • w ⊞₂ Θ).matrix_linear_eq_lem_3254) (I := tensorLiouvilleDef_126 w.matrix_linear_eq_lem_3254 Θ.matrix_linear_eq_lem_3254)
    (T := norm_integral_eq_of_measurable_lem Θ.matrix_linear_eq_lem_3254) hN' hsq
  unfold CoreArithmeticNs2482.primeDef_90
  rw [h3, FilteredRingGrading.abs_eq_lem_792, FilteredRingGrading.abs_eq_lem_792, convex_measure_le_lem_1476]
  have hm : (0 : ℝ) ≤ m := m.2
  have hb : (A.mvpoly_poly_coeff_ne_zero_lem q).b Θ ((A.mvpoly_poly_coeff_ne_zero_lem q).nu_2 (m • w)) ≤ A.B.suppSumDef q ((N : ℝ≥0) • w) Θ
      + m * norm_integral_eq_of_measurable_lem w.matrix_linear_eq_lem_3254 * norm_integral_eq_of_measurable_lem ((N : ℝ≥0) • w ⊞₂ Θ).matrix_linear_eq_lem_3254 - N * m * norm_integral_eq_of_measurable_lem w.matrix_linear_eq_lem_3254 ^ 2 := by
    nlinarith
  have matrix_linear_eq_zero_lem_508 := mul_le_mul_of_nonneg_left h_eq_hyp_2778 (mul_nonneg hm hm)
  have := mul_le_mul_of_nonneg_left hb hm
  have e : (m : ℝ) * (m * norm_integral_eq_of_measurable_lem Θ.matrix_linear_eq_lem_3254 ^ 2 / (2 * N)) = m * m * (norm_integral_eq_of_measurable_lem Θ.matrix_linear_eq_lem_3254 ^ 2 / (2 * N)) := by ring
  rw [mul_add, e]
  linarith

end Arithmetic2.AllDegreesForm.CoreArithmeticNs134
