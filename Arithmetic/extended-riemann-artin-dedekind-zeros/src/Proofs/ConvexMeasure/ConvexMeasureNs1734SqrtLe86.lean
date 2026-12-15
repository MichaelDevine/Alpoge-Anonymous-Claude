module

public import Proofs.WittSubspace.CoreArithmeticNs1810ConvexMeasure306
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureExistsPart7
public import Proofs.MatrixLinear.PlacedTensorLiouvilleMatrixLinearEqPart11
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleMetricConvexMeasureEqPart2

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.CoreArithmeticNs2200.ConvexMeasureNs1734

open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs110 PlacedTensorLiouville.ConvexMeasureNs2026 CoreArithmeticNs3666

theorem sqrt_le_lem_86 {A : MatrixLinearNs110} {k : ℕ} (F : CoreArithmeticNs1810.WittSubspaceNs1028 A k) {ϱ : ℝ} (h_lt_hyp_82 : ∀ v, norm_integral_eq_of_measurable_lem (F.E.z v) ≤ ϱ) :
    F.CoreArithmeticNs3758 ≤ (k * ϱ - norm_integral_eq_of_measurable_lem (F.E.matrixLinearDef_38.convex_measure_eq_lem_120 ((1 : ℚ), 0))) * norm_integral_eq_of_measurable_lem (F.E.matrixLinearDef_38.convex_measure_eq_lem_120 ((1 : ℚ), 0)) +
      (k * ϱ - norm_integral_eq_of_measurable_lem (F.E.matrixLinearDef_38.convex_measure_eq_lem_120 ((1 : ℚ), 0))) ^ 2 / (2 * k) := by
  have core_arithmetic_eq_lem_1694 : (2 : ℝ) ≤ k := by exact_mod_cast F.two_le
  have h_lt_hyp_660 : (0 : ℝ) < k := by linarith
  have h_step_hyp_26934 : ∀ s : ℚ, norm_integral_eq_of_measurable_lem (F.E.matrixLinearDef_38.convex_measure_eq_lem_120 (s, 1)) = norm_integral_eq_of_measurable_lem (F.E.matrixLinearDef_38.convex_measure_eq_lem_120 ((1 : ℚ), 0)) := fun s => by
    rw [F.E.matrixLinearDef_38.convex_measure_eq_lem_5304 (p := (s, 1)) (by simp), F.E.matrixLinearDef_38.convex_measure_eq_lem_5304 (p := ((1 : ℚ), 0)) (by simp)]
  have h_step_hyp_30434 : F.E.matrixLinearDef_38.convexMeasureDef_492 F.E.matrixLinearDef_38 = norm_integral_eq_of_measurable_lem (F.E.matrixLinearDef_38.convex_measure_eq_lem_120 ((1 : ℚ), 0)) ^ 2 :=
    F.E.matrixLinearDef_38.matrix_linear_le_lem_1108 (p := ((1 : ℚ), 0)) (by simp)
  set η' := norm_integral_eq_of_measurable_lem (F.E.matrixLinearDef_38.convex_measure_eq_lem_120 ((1 : ℚ), 0)) with val_fld_128
  have h_lt_hyp_1032 : 0 ≤ η' := convex_measure_eq_zero_lem_728 _
  have h_step_hyp_21172 : ∀ v, 0 ≤ norm_integral_eq_of_measurable_lem (F.E.z v) := fun v => convex_measure_eq_zero_lem_728 _
  have hip : ∀ v, tensorLiouvilleDef_126 (F.E.z v) (F.E.matrixLinearDef_38.convex_measure_eq_lem_120 ((F.node v : ℚ), 1)) ≤ ϱ * η' := fun v => by
    refine (le_abs_self _).trans ((abs_le_lem_606 _ _).trans ?_)
    rw [h_step_hyp_26934]
    exact mul_le_mul_of_nonneg_right (h_lt_hyp_82 v) h_lt_hyp_1032
  have hsq : ∀ v, norm_integral_eq_of_measurable_lem (F.E.z v) ^ 2 ≤ ϱ ^ 2 := fun v => pow_le_pow_left₀ (h_step_hyp_21172 v) (h_lt_hyp_82 v) 2
  have hs1 : ∑ v, tensorLiouvilleDef_126 (F.E.z v) (F.E.matrixLinearDef_38.convex_measure_eq_lem_120 ((F.node v : ℚ), 1)) ≤ k * (ϱ * η') := by
    refine (Finset.sum_le_sum fun v _ => hip v).trans ?_
    simp
  have det_eq_lem_132 : ∑ v, norm_integral_eq_of_measurable_lem (F.E.z v) ^ 2 ≤ k * ϱ ^ 2 := by
    refine (Finset.sum_le_sum fun v _ => hsq v).trans ?_
    simp
  have hc : 0 ≤ 1 - 1 / (k : ℝ) := by
    rw [sub_nonneg, div_le_one h_lt_hyp_660]
    linarith
  have t1 := mul_le_mul_of_nonneg_left hs1 hc
  have t2 : 1 / 2 * ∑ v, norm_integral_eq_of_measurable_lem (F.E.z v) ^ 2 ≤ 1 / 2 * (k * ϱ ^ 2) := by linarith
  have coreArithmeticDef_2274 : (1 - 1 / (k : ℝ)) * (k * (ϱ * η')) - (1 - 1 / (2 * k : ℝ)) * η' ^ 2 + 1 / 2 * (k * ϱ ^ 2) =
      (k * ϱ - η') * η' + (k * ϱ - η') ^ 2 / (2 * k) := by
    field_simp
    ring
  simp only [CoreArithmeticNs1810.WittSubspaceNs1028.CoreArithmeticNs3758]
  rw [h_step_hyp_30434]
  linarith

theorem core_arithmetic_le_lem_4210 {k lam P P' E₁ E₂ K η' : ℝ} (hk : 1 ≤ k) (val_fld_4140 : 0 ≤ lam) (hP' : 3 / 4 * P ≤ P') (h_eq_hyp_7050 : P' ≤ P)
    (h_step_hyp_23638 : 0 ≤ E₁) (h_step_hyp_29610 : 0 ≤ E₂) (h_lt_hyp_1032 : 0 ≤ η') (h_le_hyp_11104 : η' ≤ K) (hK : K ≤ lam * P + E₁) (hη : lam * P' - E₂ ≤ η') :
    (K - η') * η' + (K - η') ^ 2 / (2 * k) ≤
      lam ^ 2 * ((P - P') * P' + (P - P') ^ 2 / (2 * k)) + 4 * (E₁ + E₂) * (lam * P + E₁ + E₂) := by
  have hP0 : 0 ≤ P := by linarith
  have h_poly_hyp_96 : 0 ≤ P' := by linarith
  have h_le_hyp_7330 : 0 ≤ lam * P := mul_nonneg val_fld_4140 hP0
  have core_arithmetic_exists_lem_758 : 0 < 2 * k := by linarith
  have h_le_hyp_568 : (2 * k) ≠ 0 := core_arithmetic_exists_lem_758.ne'
  set E := E₁ + E₂ with hE
  have h_step_hyp_4904 : 0 ≤ E := by linarith
  have h_eq_hyp_6100 : 0 ≤ lam ^ 2 * ((P - P') * P' + (P - P') ^ 2 / (2 * k)) :=
    mul_nonneg (sq_nonneg lam) (add_nonneg (mul_nonneg (by linarith) h_poly_hyp_96) (div_nonneg (sq_nonneg _) core_arithmetic_exists_lem_758.le))
  have h_step_hyp_12922 : 0 ≤ E * (lam * P + E₁ + E₂) := mul_nonneg h_step_hyp_4904 (by linarith)
  by_cases h_le_hyp_1738 : lam * P + E₁ ≤ 2 * (lam * P' - E₂)
  · set m := lam * P' - E₂ with hm
    have hm0 : 0 ≤ m := by linarith
    have h_le_hyp_10896 : K ≤ 2 * m := hK.trans h_le_hyp_1738
    have h1 : (η' - m) * (K - η' - m) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
    have h2 : 0 ≤ (η' - m) * (2 * K - η' - m) / (2 * k) :=
      div_nonneg (mul_nonneg (by linarith) (by linarith)) core_arithmetic_exists_lem_758.le
    have key : (K - η') * η' + (K - η') ^ 2 / (2 * k) - ((K - m) * m + (K - m) ^ 2 / (2 * k)) =
        (η' - m) * (K - η' - m) - (η' - m) * (2 * K - η' - m) / (2 * k) := by
      field_simp
      ring
    have s1 : (K - η') * η' + (K - η') ^ 2 / (2 * k) ≤ (K - m) * m + (K - m) ^ 2 / (2 * k) := by linarith
    set D₀ := lam * (P - P') + E with h_eq_hyp_3386
    have core_arithmetic_exists_lem_828 : 0 ≤ K - m := by linarith
    have h_le_hyp_12744 : K - m ≤ D₀ := by linarith
    have s2 : (K - m) * m ≤ D₀ * m := mul_le_mul_of_nonneg_right h_le_hyp_12744 hm0
    have witt_subspace_eq_lem_2272 : (K - m) ^ 2 / (2 * k) ≤ D₀ ^ 2 / (2 * k) :=
      div_le_div_of_nonneg_right (pow_le_pow_left₀ core_arithmetic_exists_lem_828 h_le_hyp_12744 2) core_arithmetic_exists_lem_758.le
    have hD0 : 0 ≤ D₀ := core_arithmetic_exists_lem_828.trans h_le_hyp_12744
    have witt_subspace_eq_lem_3180 : D₀ * m ≤ D₀ * (lam * P') := mul_le_mul_of_nonneg_left (by linarith) hD0
    have hx : 0 ≤ 2 * (lam * (P - P')) * E + E ^ 2 :=
      add_nonneg (mul_nonneg (mul_nonneg (by norm_num) (mul_nonneg val_fld_4140 (by linarith))) h_step_hyp_4904) (sq_nonneg E)
    have witt_subspace_le_lem_560 : D₀ ^ 2 / (2 * k) =
        (lam * (P - P')) ^ 2 / (2 * k) + (2 * (lam * (P - P')) * E + E ^ 2) / (2 * k) := by
      rw [h_eq_hyp_3386]; ring
    have core_arithmetic_eq_lem_5898 : (2 * (lam * (P - P')) * E + E ^ 2) / (2 * k) ≤ (2 * (lam * (P - P')) * E + E ^ 2) / 2 :=
      div_le_div_of_nonneg_left hx (by norm_num) (by linarith)
    have val_mem_lem_44 : (lam * (P - P')) ^ 2 / (2 * k) = lam ^ 2 * ((P - P') ^ 2 / (2 * k)) := by ring
    have h_eq_hyp_2210 : D₀ * (lam * P') = lam ^ 2 * ((P - P') * P') + E * (lam * P') := by rw [h_eq_hyp_3386]; ring
    have h_eq_hyp_3786 : E * (lam * P') + (2 * (lam * (P - P')) * E + E ^ 2) / 2 ≤ E * (lam * P + E₁ + E₂) := by
      have : E ^ 2 = E * E := sq E
      nlinarith
    have h_step_hyp_31760 : lam ^ 2 * ((P - P') * P' + (P - P') ^ 2 / (2 * k)) =
        lam ^ 2 * ((P - P') * P') + lam ^ 2 * ((P - P') ^ 2 / (2 * k)) := by ring
    linarith
  · push_neg at h_le_hyp_1738
    have h_ideal_dvd_hyp_6 : lam * (3 / 4 * P) ≤ lam * P' := mul_le_mul_of_nonneg_left hP' val_fld_4140
    have val_fld_1100 : K ≤ 4 * E := by linarith
    have hK0 : 0 ≤ K := h_lt_hyp_1032.trans h_le_hyp_11104
    have t1 : (K - η') ^ 2 / (2 * k) ≤ (K - η') ^ 2 / 2 :=
      div_le_div_of_nonneg_left (sq_nonneg _) (by norm_num) (by linarith)
    have t2 : (K - η') * η' + (K - η') ^ 2 / 2 ≤ K ^ 2 / 2 := by nlinarith
    have matrix_linear_le_lem_2088 : K ^ 2 ≤ 4 * E * (lam * P + E₁ + E₂) := by nlinarith
    nlinarith

end ArtinDedekindLSeries.CoreArithmeticNs2200.ConvexMeasureNs1734
