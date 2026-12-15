module
public import Proofs.CoreArithmetic.CoreArithmeticNs1832LogExpLe

@[expose] public section

noncomputable section

namespace ArtinDedekindLSeries.CutOutInWeight.CoreArithmeticNs3244.CoreArithmeticNs1832

theorem core_arithmetic_le_lem_3096 {h N M L P C D MatrixLinearNs2122 h_step_hyp_550 n T matrixLinearDef_900 : ℝ} (hP : 1 ≤ P) (hN : 1 ≤ N) (hM : 1 ≤ M) (hn : 2 ≤ n)
    (hC : 1 ≤ C) (hh : 0 < h) (hD0 : 0 ≤ D) (hD : D ≤ h * M * MatrixLinearNs2122) (h_mem_hyp_680 : 0 ≤ MatrixLinearNs2122) (h_eq_hyp_6270 : 0 ≤ h_step_hyp_550)
    (hL : M * (1200 * n + 1) * P ≤ 640000 * L) (hlg : 0 ≤ matrixLinearDef_900) (hT : T ^ 6 * matrixLinearDef_900 * 10 ^ 12 ≤ h) :
    N * (P * ((1200 * n + 1) * D + C * h * (M * (1200 * n + 1)) * (1202 * n) * (h_step_hyp_550 + 1) + h) + T ^ 6 * matrixLinearDef_900) +
        3 * T ^ 6 * matrixLinearDef_900 ≤ h * (N * L) * (10 ^ 12 * (C + 1) * (MatrixLinearNs2122 + n * h_step_hyp_550 + n)) := by
  have val_fld_4070 : 0 ≤ N := by linarith
  have hP0 : 0 ≤ P := by linarith
  have prop_fld_1538 : 0 ≤ M := by linarith
  have hK0 : 0 ≤ 1200 * n + 1 := by linarith
  have val_fld_5594 : 0 ≤ C := by linarith
  have core_arithmetic_le_lem_1142 : 0 ≤ n := by linarith
  have h_ne_zero_hyp_604 : 0 ≤ h * N * M * (1200 * n + 1) * P :=
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hh.le val_fld_4070) prop_fld_1538) hK0) hP0
  have h1 : N * (P * ((1200 * n + 1) * D)) ≤ h * N * M * (1200 * n + 1) * P * MatrixLinearNs2122 := by
    have h_le_hyp_14578 : 0 ≤ N * P * (1200 * n + 1) := mul_nonneg (mul_nonneg val_fld_4070 hP0) hK0
    have := mul_le_mul_of_nonneg_left hD h_le_hyp_14578
    calc N * (P * ((1200 * n + 1) * D)) = N * P * (1200 * n + 1) * D := by ring
      _ ≤ N * P * (1200 * n + 1) * (h * M * MatrixLinearNs2122) := this
      _ = h * N * M * (1200 * n + 1) * P * MatrixLinearNs2122 := by ring
  have h_step_hyp_19976 : 1 ≤ M * (1200 * n + 1) := by nlinarith
  have h_le_hyp_14320 : 1 ≤ M * (1200 * n + 1) * P := by nlinarith
  have h3 : N * (P * h) ≤ h * N * M * (1200 * n + 1) * P := by
    have h_le_hyp_6456 : 0 ≤ N * P * h := mul_nonneg (mul_nonneg val_fld_4070 hP0) hh.le
    have := mul_le_mul_of_nonneg_left h_step_hyp_19976 h_le_hyp_6456
    calc N * (P * h) = N * P * h * 1 := by ring
      _ ≤ N * P * h * (M * (1200 * n + 1)) := this
      _ = h * N * M * (1200 * n + 1) * P := by ring
  have val_fld_1694 : 0 ≤ T ^ 6 * matrixLinearDef_900 := mul_nonneg (by positivity) hlg
  have h_mem_hyp_1354 : T ^ 6 * matrixLinearDef_900 ≤ h / 10 ^ 12 := by
    rw [le_div_iff₀ (by norm_num)]; linarith
  have h_le_hyp_12400 : 0 ≤ h / 10 ^ 12 := div_nonneg hh.le (by norm_num)
  have h4 : N * (T ^ 6 * matrixLinearDef_900) + 3 * (T ^ 6 * matrixLinearDef_900) ≤ h * N * M * (1200 * n + 1) * P := by
    have h_eq_hyp_7904 : N * h ≤ h * N * M * (1200 * n + 1) * P := by
      have := mul_le_mul_of_nonneg_left h_le_hyp_14320 (mul_nonneg val_fld_4070 hh.le)
      calc N * h = N * h * 1 := by ring
        _ ≤ N * h * (M * (1200 * n + 1) * P) := this
        _ = h * N * M * (1200 * n + 1) * P := by ring
    have a1 : N * (T ^ 6 * matrixLinearDef_900) ≤ N * (h / 10 ^ 12) := mul_le_mul_of_nonneg_left h_mem_hyp_1354 val_fld_4070
    have a2 : h / 10 ^ 12 ≤ N * (h / 10 ^ 12) := le_mul_of_one_le_left h_le_hyp_12400 hN
    have a3 : N * (h / 10 ^ 12) = N * h / 10 ^ 12 := by ring
    have polynomial_rings_le_lem_1128 : 0 ≤ N * h := mul_nonneg val_fld_4070 hh.le
    linarith
  have hE : 0 ≤ MatrixLinearNs2122 + n * h_step_hyp_550 + n := by nlinarith [mul_nonneg core_arithmetic_le_lem_1142 h_eq_hyp_6270]
  have hX : 0 ≤ h * N * (10 ^ 12 * (C + 1) * (MatrixLinearNs2122 + n * h_step_hyp_550 + n)) :=
    mul_nonneg (mul_nonneg hh.le val_fld_4070) (mul_nonneg (mul_nonneg (by norm_num) (by linarith)) hE)
  have hR : h * N * M * (1200 * n + 1) * P * (1562500 * (C + 1) * (MatrixLinearNs2122 + n * h_step_hyp_550 + n)) ≤
      h * (N * L) * (10 ^ 12 * (C + 1) * (MatrixLinearNs2122 + n * h_step_hyp_550 + n)) := by
    have hL' := mul_le_mul_of_nonneg_left hL hX
    have e1 : h * N * M * (1200 * n + 1) * P * (1562500 * (C + 1) * (MatrixLinearNs2122 + n * h_step_hyp_550 + n)) =
        h * N * (10 ^ 12 * (C + 1) * (MatrixLinearNs2122 + n * h_step_hyp_550 + n)) * (M * (1200 * n + 1) * P) / 640000 := by ring
    have e2 : h * (N * L) * (10 ^ 12 * (C + 1) * (MatrixLinearNs2122 + n * h_step_hyp_550 + n)) =
        h * N * (10 ^ 12 * (C + 1) * (MatrixLinearNs2122 + n * h_step_hyp_550 + n)) * (640000 * L) / 640000 := by ring
    rw [e1, e2]
    exact div_le_div_of_nonneg_right hL' (by norm_num)
  have core_arithmetic_prop_lem_2620 : MatrixLinearNs2122 + 1202 * n * C * (h_step_hyp_550 + 1) + 2 ≤ 1562500 * (C + 1) * (MatrixLinearNs2122 + n * h_step_hyp_550 + n) := by
    nlinarith [mul_nonneg val_fld_5594 h_mem_hyp_680, mul_nonneg (mul_nonneg core_arithmetic_le_lem_1142 val_fld_5594) h_eq_hyp_6270, mul_nonneg core_arithmetic_le_lem_1142 h_eq_hyp_6270,
      mul_nonneg core_arithmetic_le_lem_1142 val_fld_5594]
  have hfin := mul_le_mul_of_nonneg_left core_arithmetic_prop_lem_2620 h_ne_zero_hyp_604
  have matrix_linear_eq_lem_9940 : N * (P * (C * h * (M * (1200 * n + 1)) * (1202 * n) * (h_step_hyp_550 + 1))) =
      1202 * n * C * (h_step_hyp_550 + 1) * (h * N * M * (1200 * n + 1) * P) := by ring
  have matrix_linear_eq_lem_662 : N * (P * ((1200 * n + 1) * D + C * h * (M * (1200 * n + 1)) * (1202 * n) * (h_step_hyp_550 + 1) + h) +
      T ^ 6 * matrixLinearDef_900) + 3 * T ^ 6 * matrixLinearDef_900 = N * (P * ((1200 * n + 1) * D)) +
      N * (P * (C * h * (M * (1200 * n + 1)) * (1202 * n) * (h_step_hyp_550 + 1))) + N * (P * h) +
      (N * (T ^ 6 * matrixLinearDef_900) + 3 * (T ^ 6 * matrixLinearDef_900)) := by ring
  have matrix_linear_eq_lem_8308 : h * N * M * (1200 * n + 1) * P * (MatrixLinearNs2122 + 1202 * n * C * (h_step_hyp_550 + 1) + 2) =
      h * N * M * (1200 * n + 1) * P * MatrixLinearNs2122 + 1202 * n * C * (h_step_hyp_550 + 1) * (h * N * M * (1200 * n + 1) * P) +
      h * N * M * (1200 * n + 1) * P + h * N * M * (1200 * n + 1) * P := by ring
  rw [matrix_linear_eq_lem_662, matrix_linear_eq_lem_9940]
  linarith

end ArtinDedekindLSeries.CutOutInWeight.CoreArithmeticNs3244.CoreArithmeticNs1832
