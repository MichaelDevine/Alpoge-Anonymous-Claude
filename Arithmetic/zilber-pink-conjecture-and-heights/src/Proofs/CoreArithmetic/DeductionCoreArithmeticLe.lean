import Mathlib
import Proofs.ZetaLSeries.DeductionZetaLseriesEq
import Proofs.ArtinGalois.DeductionMatrixLinearNs1928
import Proofs.ZetaLSeries.DeductionLog58
import Proofs.CoreArithmetic.DeductionExpNormExists
import Proofs.ZetaLSeries.DeductionSum418
import Proofs.CoreArithmetic.DeductionAnalyticOrderEq
import Proofs.CoreArithmetic.DeductionSumLe1508

namespace Deduction
namespace ConvexMeasureNs364

open Complex

private lemma core_arithmetic_le_lem_996 (l A M T : ℝ) (hl : 0 ≤ l) (hA : 0 ≤ A) (hM : 0 ≤ M)
    (hT : 10 ≤ T) : 0 ≤ coreArithmeticDef_1506 l A M T := by
  unfold coreArithmeticDef_1506
  have hL : 0 ≤ Real.log (2 * T) := Real.log_nonneg (by linarith)
  have hL2 : 0 ≤ Real.log ((2 * T + 3 / 2) / (2 * Real.pi)) := by
    apply Real.log_nonneg
    rw [le_div_iff₀ (by positivity)]
    linarith [Real.pi_le_four]
  have hq : 0 ≤ Real.log (2 * T) ^ 2 / 4 - 9 / 10 * Real.log (2 * T) + 11 / 4 := by
    nlinarith [sq_nonneg (Real.log (2 * T) - 9 / 5)]
  have hr : 0 ≤ 1 / (2 * T + 1 / 2) + 1 / (2 * T - 1 / 2) := by
    have : 0 < 2 * T - 1 / 2 := by linarith
    have : 0 < 2 * T + 1 / 2 := by linarith
    positivity
  have PolynomialRingsNs1846 : 0 ≤ l / 2 * Real.log (2 * T) +
      A * (Real.log (2 * T) ^ 2 / 4 - 9 / 10 * Real.log (2 * T) + 11 / 4) + 11 / 5 * M := by
    nlinarith [mul_nonneg hl hL, mul_nonneg hA hq]
  have PolynomialRingsNs1210 : 0 ≤ l / 2 + 3 / 2 * M + 3 / 2 * A := by linarith
  have PolynomialRingsNs1130 : 0 ≤ l / 2 + M * (1 / (2 * T + 1 / 2) + 1 / (2 * T - 1 / 2)) +
      A * (Real.log ((2 * T + 3 / 2) / (2 * Real.pi)) / 2 + 11 / 10) := by
    nlinarith [mul_nonneg hM hr, mul_nonneg hA (by linarith : 0 ≤ Real.log ((2 * T + 3 / 2) / (2 * Real.pi)) / 2 + 11 / 10)]
  have hp := Real.pi_pos
  exact add_nonneg (add_nonneg (mul_nonneg (by positivity) PolynomialRingsNs1846) (mul_nonneg (by positivity) PolynomialRingsNs1210))
    (mul_nonneg (by positivity) PolynomialRingsNs1130)

private lemma norm_abs_sum_mem_lem (matrix_det_ne_zero_of_lin_indep_lem_4 : ℕ → ℝ) (μ y h : ℝ) :
    ‖(∑ n ∈ Finset.Iic ⌊y + h⌋₊, ((matrix_det_ne_zero_of_lin_indep_lem_4 n : ℝ) : ℂ) * (((y + h : ℝ) : ℂ) - n) -
        ∑ n ∈ Finset.Iic ⌊y⌋₊, ((matrix_det_ne_zero_of_lin_indep_lem_4 n : ℝ) : ℂ) * ((y : ℂ) - n)) -
      (h : ℂ) * ((μ : ℝ) : ℂ) * ((y + h / 2 - 3 / 2 : ℝ) : ℂ)‖ =
    |(∑ n ∈ Finset.Iic ⌊y + h⌋₊, matrix_det_ne_zero_of_lin_indep_lem_4 n * (y + h - n) - ∑ n ∈ Finset.Iic ⌊y⌋₊, matrix_det_ne_zero_of_lin_indep_lem_4 n * (y - n)) -
      h * μ * (y + h / 2 - 3 / 2)| := by
  rw [← Real.norm_eq_abs, ← Complex.norm_real]
  congr 1
  push_cast
  ring

theorem abs_sum_mem_of_norm_lem_4 {ι : Type*} (S : Finset ι) (F : ι → ℂ → ℂ) (c : ι → ℕ → ℂ)
    (m a b : ι → ℕ) (Q : ι → ℝ)
    (hF : ∀ j ∈ S, Core.IsLseriesDiffExpExistsPred (F j) (c j) (m j) (a j) (b j) (Q j))
    (hsym : Core.GaloisCardValStruct (fun s => ∏ j ∈ S, F j s)) (w : ι → ℂ) (ω : ℝ)
    (hw : ∀ j ∈ S, ‖w j‖ ≤ ω)
    (hpos : ∀ n : ℕ, 0 ≤ (∑ j ∈ S, w j * c j n).re ∧ (∑ j ∈ S, w j * c j n).im = 0)
    (hM : (∑ j ∈ S, w j * (m j : ℂ)).im = 0) (x : ℝ) (hx : 16 ≤ x) :
    |∑ n ∈ Finset.Iic ⌊x⌋₊, (∑ j ∈ S, w j * c j n).re - (∑ j ∈ S, w j * (m j : ℂ)).re * x| ≤
      ω * logDef_72 (∑ j ∈ S, Real.log (Q j)) (∑ j ∈ S, ((a j + b j : ℕ) : ℝ)) (∑ j ∈ S, (m j : ℝ)) x := by
  rcases S.eq_empty_or_nonempty with hS | coeff_ne_zero_of_val_lem
  · subst hS
    simp [logDef_72, coreArithmeticDef_1506]
  obtain ⟨ideal_zmod_eventually_lem, hj0⟩ := coeff_ne_zero_of_val_lem
  have hω : 0 ≤ ω := le_trans (norm_nonneg _) (hw ideal_zmod_eventually_lem hj0)
  have hx0 : 0 ≤ x := by linarith
  have h_le_hyp_4314 : 4 ≤ √x := by
    rw [show (4 : ℝ) = √16 by
      rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt hx
  have hsq : √x * √x = x := Real.mul_self_sqrt hx0
  have hh : 0 < √x := by linarith
  have h_supp_mem_hyp_6 : 2 ≤ x - √x := by
    nlinarith [mul_nonneg (sub_nonneg.2 h_le_hyp_4314) (by linarith : (0 : ℝ) ≤ √x + 1)]
  have hxh : √x ≤ x := by linarith
  obtain ⟨matrix_det_ne_zero_of_lin_indep_lem_4, h_step_hyp_30968⟩ : ∃ matrix_det_ne_zero_of_lin_indep_lem_4 : ℕ → ℝ, matrix_det_ne_zero_of_lin_indep_lem_4 = fun n => (∑ j ∈ S, w j * c j n).re := ⟨_, rfl⟩
  have h_ne_zero_hyp_1932 : ∀ n, 0 ≤ matrix_det_ne_zero_of_lin_indep_lem_4 n := fun n => by rw [h_step_hyp_30968]; exact (hpos n).1
  have hc : ∀ n, ∑ j ∈ S, w j * c j n = ((matrix_det_ne_zero_of_lin_indep_lem_4 n : ℝ) : ℂ) := fun n => by
    apply Complex.ext
    · rw [Complex.ofReal_re, h_step_hyp_30968]
    · rw [Complex.ofReal_im]; exact (hpos n).2
  obtain ⟨μ, h_step_hyp_50600⟩ : ∃ μ : ℝ, μ = (∑ j ∈ S, w j * (m j : ℂ)).re := ⟨_, rfl⟩
  have h_step_hyp_6602 : ∑ j ∈ S, w j * (m j : ℂ) = ((μ : ℝ) : ℂ) := by
    apply Complex.ext
    · rw [Complex.ofReal_re, h_step_hyp_50600]
    · rw [Complex.ofReal_im]; exact hM
  have h_le_hyp_198 : |μ| ≤ ω * ∑ j ∈ S, (m j : ℝ) := by
    rw [h_step_hyp_50600]
    refine (Complex.abs_re_le_norm _).trans ?_
    refine (norm_sum_le _ _).trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j hj => ?_
    rw [norm_mul]
    have : ‖((m j : ℕ) : ℂ)‖ = (m j : ℝ) := by simp
    rw [this]
    exact mul_le_mul_of_nonneg_right (hw j hj) (Nat.cast_nonneg _)
  have hl : 0 ≤ ∑ j ∈ S, Real.log (Q j) := Finset.sum_nonneg fun j hj => by
    have := hF j hj
    unfold Core.IsLseriesDiffExpExistsPred at this
    exact Real.log_nonneg this.2.2.2.1
  have hA : 0 ≤ ∑ j ∈ S, ((a j + b j : ℕ) : ℝ) := Finset.sum_nonneg fun j _ => Nat.cast_nonneg _
  have h_le_hyp_8008 : 0 ≤ ∑ j ∈ S, (m j : ℝ) := Finset.sum_nonneg fun j _ => Nat.cast_nonneg _
  have val_fld_5822 : (1 : ℝ) ≤ 2 * (√x + 1) := by linarith
  have h_step_hyp_98 : 2 * (x + √x) / √x ≤ 2 * (√x + 1) := by
    rw [div_le_iff₀ hh]; linarith
  have h_mem_hyp_1354 : 2 * (x - √x + √x) / √x ≤ 2 * (√x + 1) := by
    rw [div_le_iff₀ hh]; linarith
  have key := norm_sum_mem_of_prod_lem S F c m a b Q hF hsym w ω hw x (√x) (2 * (√x + 1))
    (by linarith) hh val_fld_5822 h_step_hyp_98
  simp only [hc, h_step_hyp_6602] at key
  rw [norm_abs_sum_mem_lem] at key
  have core_arithmetic_eq_of_matrix_lem_356 := norm_sum_mem_of_prod_lem S F c m a b Q hF hsym w ω hw (x - √x) (√x) (2 * (√x + 1))
    h_supp_mem_hyp_6 hh val_fld_5822 h_mem_hyp_1354
  simp only [hc, h_step_hyp_6602] at core_arithmetic_eq_of_matrix_lem_356
  rw [norm_abs_sum_mem_lem] at core_arithmetic_eq_of_matrix_lem_356
  have hxx : x - √x + √x = x := by ring
  rw [hxx] at core_arithmetic_eq_of_matrix_lem_356
  have mvpoly_poly_ideal_exists_lem_42 := sum_le_lem_1508 matrix_det_ne_zero_of_lin_indep_lem_4 h_ne_zero_hyp_1932 x (√x) hx0 hh
  have hlo := sum_le_lem_1028 matrix_det_ne_zero_of_lin_indep_lem_4 h_ne_zero_hyp_1932 x (√x) hh hxh
  have hg : ∀ n, (∑ j ∈ S, w j * c j n).re = matrix_det_ne_zero_of_lin_indep_lem_4 n := fun n => by rw [h_step_hyp_30968]
  simp only [hg, ← h_step_hyp_50600]
  set l := ∑ j ∈ S, Real.log (Q j) with h_step_hyp_316
  set A := ∑ j ∈ S, ((a j + b j : ℕ) : ℝ) with h_step_hyp_60346
  set M := ∑ j ∈ S, (m j : ℝ) with h_step_hyp_22732
  set Z := coreArithmeticDef_1506 l A M (2 * (√x + 1)) with h_step_hyp_32496
  set ψ := ∑ n ∈ Finset.Iic ⌊x⌋₊, matrix_det_ne_zero_of_lin_indep_lem_4 n with h_step_hyp_45494
  have IsConvexMeasureExistsPred82 : 0 ≤ Z := core_arithmetic_le_lem_996 l A M _ hl hA h_le_hyp_8008 (by linarith)
  have det_eq_lem_132 : √x ≤ √(x + √x) := Real.sqrt_le_sqrt (by linarith)
  have diff_on_diff_exists_lem_8 : Real.log x ≤ Real.log (x + √x) := Real.log_le_log (by linarith) (by linarith)
  set IsAbsLtPred38 := √(x + √x) * Z + 4 * (l + 3 * A + 3 * M) + M * (Real.log (x + √x) + 1) +
    A * (Real.log (x + √x) + 3 / 2) with h_eq_hyp_7758
  have val_fld_3706 : √x * Z + 4 * (l + 3 * A + 3 * M) + M * (Real.log x + 1) +
      A * (Real.log x + 3 / 2) ≤ IsAbsLtPred38 := by
    nlinarith [mul_le_mul_of_nonneg_right det_eq_lem_132 IsConvexMeasureExistsPred82, mul_le_mul_of_nonneg_left diff_on_diff_exists_lem_8 h_le_hyp_8008,
      mul_le_mul_of_nonneg_left diff_on_diff_exists_lem_8 hA]
  have h_le_hyp_2006 := mul_le_mul_of_nonneg_left val_fld_3706 hω
  have linear_recurrence_eq_lem_486 := abs_le.mp key
  have linear_recurrence_eq_lem_500 := abs_le.mp core_arithmetic_eq_of_matrix_lem_356
  have hU : ψ ≤ μ * (x + √x / 2 - 3 / 2) + ω * IsAbsLtPred38 := by
    refine le_of_mul_le_mul_left ?_ hh
    linarith [linear_recurrence_eq_lem_486.2, mvpoly_poly_ideal_exists_lem_42]
  have hL : μ * (x - √x + √x / 2 - 3 / 2) - ω * (√x * Z + 4 * (l + 3 * A + 3 * M) +
      M * (Real.log x + 1) + A * (Real.log x + 3 / 2)) ≤ ψ := by
    refine le_of_mul_le_mul_left ?_ hh
    linarith [linear_recurrence_eq_lem_500.1, hlo]
  have h_ne_zero_hyp_1484 : μ ≤ ω * M := (le_abs_self μ).trans h_le_hyp_198
  have hm1 := mul_le_mul_of_nonneg_right h_ne_zero_hyp_1484 (by linarith : (0 : ℝ) ≤ √x / 2 + 3 / 2)
  have matrix_linear_eq_zero_lem_508 := mul_le_mul_of_nonneg_right h_ne_zero_hyp_1484 (by linarith : (0 : ℝ) ≤ √x / 2 - 3 / 2)
  have h_le_hyp_3392 : 0 ≤ ω * M := mul_nonneg hω h_le_hyp_8008
  have hP : IsAbsLtPred38 + M * (√x / 2 + 3 / 2) ≤ logDef_72 l A M x := by
    unfold logDef_72
    rw [← h_step_hyp_32496]
    linarith
  have hP' := mul_le_mul_of_nonneg_left hP hω
  rw [abs_le]
  constructor
  · linarith [hL, hm1, h_le_hyp_2006, hP']
  · linarith [hU, matrix_linear_eq_zero_lem_508, h_le_hyp_3392, hP']

end ConvexMeasureNs364
end Deduction
