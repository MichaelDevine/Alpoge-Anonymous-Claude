import Proofs.CoreArithmetic.PolynomialRingsNs34DiffDerivEqPart2
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasure4
import Proofs.ConvexMeasure.PlacedTensorLiouvilleComputableExists38Part2

open scoped NNReal
noncomputable section
namespace Arithmetic2.E.PolynomialRingsNs34
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs110 CoreArithmeticNs3666

theorem core_arithmetic_eq_lem_3290 {L : Type*} [CoreArithmeticExtendNs4 L] (u v : FilteredRingGrading L) : u.matrix_linear_eq_lem_3254 ⊞₂ v.matrix_linear_eq_lem_3254 = (u ⊞₂ v).matrix_linear_eq_lem_3254 := by
  rw [FilteredRingGrading.matrix_linear_eq_lem_3254, FilteredRingGrading.matrix_linear_eq_lem_3254, FilteredRingGrading.matrix_linear_eq_lem_3254, FilteredRingGrading.convex_measure_eq_lem_6664, CoreArithmeticNs3666.convex_measure_eq_lem_5090, FilteredRingGrading.convex_measure_eq_lem_6664, CoreArithmeticNs3666.convex_measure_eq_lem_5090,
    FilteredRingGrading.convex_measure_eq_lem_364, FilteredRingGrading.convex_measure_eq_lem_1062, neg_add_rev]

theorem core_arithmetic_le_lem_2080 {W B I T N : ℝ} (hN : 0 < N)
    (h : B ^ 2 = (N * W) ^ 2 + T ^ 2 + 2 * (N * I)) :
    W * B ≤ N * W ^ 2 + I + T ^ 2 / (2 * N) := by
  have key : N * (W * B) ≤ N * (N * W ^ 2 + I + T ^ 2 / (2 * N)) := by
    have e : N * (T ^ 2 / (2 * N)) = T ^ 2 / 2 := by field_simp
    rw [mul_add, mul_add, e]
    nlinarith [sq_nonneg (N * W - B)]
  exact le_of_mul_le_mul_left key hN

theorem core_arithmetic_lt_lem_760 : MatrixLinearNs68 := by
  intro A d q w Θ R N m IsProdLePred14 h_step_hyp_16390 hw hΘ hN
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hvol : (A.pl q).convex_measure_eq_lem_7024 ((A.pl q).nu_2 (m • w)) = 0 := ((A.pl q).abs_eq_zero_lem_218 (m • w) (m • w)).2.1
  have submodule_eq_lem_196 : ConvexMeasureNs1194 ((N : ℝ≥0) • w) 1 ((N * R : ℕ) : ℝ) := convex_measure_iff_lem_166.2 (by simpa using hw.smul N)
  have mΘ : ConvexMeasureNs1194 Θ 1 ((N * R : ℕ) : ℝ) :=
    (convex_measure_iff_lem_166.2 hΘ).convex_measure_lt_lem_136 (by exact_mod_cast Nat.le_mul_of_pos_left R hN)
  have hcol := d.convex_measure_le_of_prime_lem_18 one_pos (IsProdLePred14.smul _) h_step_hyp_16390 submodule_eq_lem_196 mΘ q _ hvol
  have h1 := ((A.pl q).convex_measure_eq_zero_lem_526 ((N : ℝ≥0) • w) (m • w)).1
  rw [FilteredRingGrading.abs_eq_lem_792, FilteredRingGrading.abs_eq_lem_792, convex_measure_le_lem_1476, convex_measure_eq_zero_lem_266] at h1
  have h2 := (abs_le.1 ((A.pl q).abs_le_lem_1136 ((N : ℝ≥0) • w ⊞₂ Θ) ((A.pl q).nu_2 (m • w)))).2
  rw [(A.pl q).abs_eq_zero_lem_38, FilteredRingGrading.abs_eq_lem_792, convex_measure_eq_lem_6884] at h2
  have h3 := (A.pl q).convex_measure_eq_lem_1024 m 0 Θ ((A.pl q).nu_2 (m • w))
  rw [FilteredRingGrading.convex_measure_eq_lem_2798] at h3
  have hsq := convex_measure_le_lem_3988 ((N : ℝ≥0) • w.matrix_linear_eq_lem_3254) Θ.matrix_linear_eq_lem_3254
  rw [← FilteredRingGrading.abs_eq_lem_792, core_arithmetic_eq_lem_3290, FilteredRingGrading.abs_eq_lem_792, convex_measure_eq_lem_6884, convex_measure_eq_lem_1146] at hsq
  simp only [NNReal.coe_natCast] at h1 hsq
  have h_eq_hyp_2778 := core_arithmetic_le_lem_2080 (W := norm_integral_eq_of_measurable_lem w.matrix_linear_eq_lem_3254) (B := norm_integral_eq_of_measurable_lem ((N : ℝ≥0) • w ⊞₂ Θ).matrix_linear_eq_lem_3254)
      (I := tensorLiouvilleDef_126 w.matrix_linear_eq_lem_3254 Θ.matrix_linear_eq_lem_3254)
    (T := norm_integral_eq_of_measurable_lem Θ.matrix_linear_eq_lem_3254) hN' hsq
  unfold diff_deriv_eq_lem
  rw [h3, FilteredRingGrading.abs_eq_lem_792, FilteredRingGrading.abs_eq_lem_792, convex_measure_le_lem_1476]
  have hm : (0 : ℝ) ≤ m := m.2
  have hb : (A.pl q).b Θ ((A.pl q).nu_2 (m • w)) ≤ A.suppSumDef q ((N : ℝ≥0) • w) Θ
      + m * norm_integral_eq_of_measurable_lem w.matrix_linear_eq_lem_3254 * norm_integral_eq_of_measurable_lem ((N : ℝ≥0) • w ⊞₂ Θ).matrix_linear_eq_lem_3254 - N * m * norm_integral_eq_of_measurable_lem w.matrix_linear_eq_lem_3254 ^ 2 := by
    nlinarith
  have matrix_linear_eq_zero_lem_508 := mul_le_mul_of_nonneg_left h_eq_hyp_2778 (mul_nonneg hm hm)
  have := mul_le_mul_of_nonneg_left hb hm
  have e : (m : ℝ) * (m * norm_integral_eq_of_measurable_lem Θ.matrix_linear_eq_lem_3254 ^ 2 / (2 * N)) = m * m * (norm_integral_eq_of_measurable_lem Θ.matrix_linear_eq_lem_3254 ^ 2 / (2 * N)) := by ring
  rw [mul_add, e]
  linarith

end Arithmetic2.E.PolynomialRingsNs34
