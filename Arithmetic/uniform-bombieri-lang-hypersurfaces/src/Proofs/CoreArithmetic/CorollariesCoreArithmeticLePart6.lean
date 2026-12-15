module
public import Proofs.CoreArithmetic.CorollariesExpNormLe
public import Proofs.CoreArithmetic.CorollariesAbsLe182

@[expose] public section

namespace Corollaries

open UpperHalfPlane Real Complex Filter Topology
open scoped MatrixGroups

private lemma core_arithmetic_le_lem_6310 {τ : ℍ} (hτ : τ ∈ ModularGroup.fd) : 1 / 2 ≤ τ.im := by
  have h := ModularGroup.three_le_four_mul_im_sq_of_mem_fd hτ
  have hpos := τ.im_pos
  nlinarith

private lemma exp_le_lem_302 : (108000 : ℝ) ≤ Real.exp 100 := by
  have h_step_hyp_31432 : (26 : ℝ) ≤ Real.exp 25 := by linarith [Real.add_one_le_exp (25 : ℝ)]
  have matrix_linear_eq_lem_662 : Real.exp 100 = Real.exp 25 ^ 4 := by
    rw [← Real.exp_nat_mul]; norm_num
  rw [matrix_linear_eq_lem_662]
  calc (108000 : ℝ) ≤ 26 ^ 4 := by norm_num
    _ ≤ Real.exp 25 ^ 4 := pow_le_pow_left₀ (by norm_num) h_step_hyp_31432 4

private lemma discr_norm_eq_lem_2 (τ : ℍ) :
    ‖discrMatrixDef τ‖ = ‖ModularForm.E₄ τ‖ ^ 3 / ‖ModularForm.discriminant τ‖ := by
  rw [discrMatrixDef, norm_div, norm_pow]

private lemma exp_norm_le_lem_6 (τ : ℍ) (hτ : 1 / 2 ≤ τ.im) :
    ‖discrMatrixDef τ‖ ≤ Real.exp (2 * π * τ.im + 100) := by
  set e := Real.exp (2 * π * τ.im) with he
  have he0 : 0 < e := Real.exp_pos _
  have hinv : Real.exp (-2 * π * τ.im) = e⁻¹ := by
    rw [he, ← Real.exp_neg]; ring_nf
  have hD := discr_exp_norm_le_lem_12 τ hτ
  rw [hinv] at hD
  have hE := norm_le_lem_318 τ hτ
  have val_fld_2138 : ‖ModularForm.E₄ τ‖ ^ 3 ≤ 30 ^ 3 := pow_le_pow_left₀ (norm_nonneg _) hE 3
  have hpos : 0 < e⁻¹ / 4 := by positivity
  rw [discr_norm_eq_lem_2, Real.exp_add, ← he]
  calc ‖ModularForm.E₄ τ‖ ^ 3 / ‖ModularForm.discriminant τ‖
      ≤ ‖ModularForm.E₄ τ‖ ^ 3 / (e⁻¹ / 4) :=
        div_le_div_of_nonneg_left (by positivity) hpos hD
    _ ≤ 30 ^ 3 / (e⁻¹ / 4) := div_le_div_of_nonneg_right val_fld_2138 hpos.le
    _ = 108000 * e := by field_simp; norm_num
    _ ≤ Real.exp 100 * e := mul_le_mul_of_nonneg_right exp_le_lem_302 he0.le
    _ = e * Real.exp 100 := mul_comm _ _

private lemma exp_norm_le_lem_92 (τ : ℍ) (hτ : 2 ≤ τ.im) :
    Real.exp (2 * π * τ.im - 100) ≤ ‖discrMatrixDef τ‖ := by
  have hτ' : 1 / 2 ≤ τ.im := by linarith
  set e := Real.exp (2 * π * τ.im) with he
  have he0 : 0 < e := Real.exp_pos _
  have hinv : Real.exp (-2 * π * τ.im) = e⁻¹ := by
    rw [he, ← Real.exp_neg]; ring_nf
  have hD := discr_exp_norm_le_lem_8 τ hτ'
  rw [hinv] at hD
  have h_lt_hyp_780 : 0 < ‖ModularForm.discriminant τ‖ := by
    have := discr_exp_norm_le_lem_12 τ hτ'
    exact lt_of_lt_of_le (by positivity) this
  have hE : 1 / 2 ≤ ‖ModularForm.E₄ τ‖ := by
    have h1 := exp_norm_le_lem_26 τ hτ
    have h2 := norm_sub_norm_le (1 : ℂ) (ModularForm.E₄ τ)
    rw [norm_sub_rev] at h2
    simp only [norm_one] at h2
    linarith
  have val_fld_2138 : (1 / 2 : ℝ) ^ 3 ≤ ‖ModularForm.E₄ τ‖ ^ 3 := pow_le_pow_left₀ (by norm_num) hE 3
  have h_le_hyp_11280 : (32 : ℝ) ≤ Real.exp 100 := le_trans (by norm_num) exp_le_lem_302
  rw [discr_norm_eq_lem_2, Real.exp_sub, ← he]
  calc e / Real.exp 100 ≤ e / 32 := div_le_div_of_nonneg_left he0.le (by norm_num) h_le_hyp_11280
    _ = (1 / 2) ^ 3 / (4 * e⁻¹) := by field_simp; norm_num
    _ ≤ ‖ModularForm.E₄ τ‖ ^ 3 / (4 * e⁻¹) := div_le_div_of_nonneg_right val_fld_2138 (by positivity)
    _ ≤ ‖ModularForm.E₄ τ‖ ^ 3 / ‖ModularForm.discriminant τ‖ :=
        div_le_div_of_nonneg_left (by positivity) h_lt_hyp_780 hD

theorem core_arithmetic_eq_lem_15726 : IsNormAbsLePred6 := by
  intro τ hτ
  have hy := core_arithmetic_le_lem_6310 hτ
  have hpi := Real.pi_pos
  have h_eq_hyp_8776 := Real.pi_le_four
  have hnn : 0 ≤ log⁺ ‖discrMatrixDef τ‖ := Real.posLog_nonneg
  rw [abs_le]
  constructor
  ·
    rcases lt_or_ge τ.im 2 with h2 | h2
    · nlinarith
    · have polynomial_rings_le_of_mvpoly_poly_lem_152 := exp_norm_le_lem_92 τ h2
      have h_lt_hyp_1296 : 0 < ‖discrMatrixDef τ‖ := lt_of_lt_of_le (Real.exp_pos _) polynomial_rings_le_of_mvpoly_poly_lem_152
      have diff_on_diff_exists_lem_8 : 2 * π * τ.im - 100 ≤ Real.log ‖discrMatrixDef τ‖ := by
        rw [← Real.log_exp (2 * π * τ.im - 100)]
        exact Real.log_le_log (Real.exp_pos _) polynomial_rings_le_of_mvpoly_poly_lem_152
      have : Real.log ‖discrMatrixDef τ‖ ≤ log⁺ ‖discrMatrixDef τ‖ := by
        rw [Real.posLog_apply]; exact le_max_right _ _
      linarith
  ·
    have mvpoly_poly_ideal_exists_lem_42 := exp_norm_le_lem_6 τ hy
    have diff_on_diff_exists_lem_8 : Real.log ‖discrMatrixDef τ‖ ≤ 2 * π * τ.im + 100 := by
      rcases (norm_nonneg (discrMatrixDef τ)).eq_or_lt with h0 | h0
      · rw [← h0, Real.log_zero]; nlinarith
      · rw [← Real.log_exp (2 * π * τ.im + 100)]
        exact Real.log_le_log h0 mvpoly_poly_ideal_exists_lem_42
    have : log⁺ ‖discrMatrixDef τ‖ ≤ 2 * π * τ.im + 100 := by
      rw [Real.posLog_apply]
      exact max_le (by nlinarith) diff_on_diff_exists_lem_8
    linarith

end Corollaries
