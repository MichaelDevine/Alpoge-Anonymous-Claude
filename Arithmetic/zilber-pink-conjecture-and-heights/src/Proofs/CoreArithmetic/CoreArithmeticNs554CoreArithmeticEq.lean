import Mathlib
import Proofs.AbelianHeights.ADefsMatrixLinearNs104

set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section

namespace AbelianHeightsNs446.MatrixLinearNs1640.CoreArithmeticNs554

open AbelianHeightsNs446.MatrixLinearNs1640

theorem core_arithmetic_eq_lem_3134 (ℓ : ℕ) (hℓ : 1 ≤ ℓ) :
    A.rho ℓ * CoreArithmeticNs1994 ℓ / A.abelianHeightsDef_498 ℓ = 2 * 10 ^ 5 * (ℓ : ℝ) ^ 23 := by
  have h0 : (ℓ : ℝ) ≠ 0 := by positivity
  simp only [A.rho, A.abelianHeightsDef_498, CoreArithmeticNs1994, abelianHeightsDef_396]
  push_cast
  field_simp
  ring

theorem core_arithmetic_eq_lem_25074 (ℓ : ℕ) (hℓ : 1 ≤ ℓ) :
    2 * A.rho ℓ * CoreArithmeticNs1994 ℓ / A.abelianHeightsDef_498 ℓ = 4 * 10 ^ 5 * (ℓ : ℝ) ^ 23 := by
  have h0 : (ℓ : ℝ) ≠ 0 := by positivity
  simp only [A.rho, A.abelianHeightsDef_498, CoreArithmeticNs1994, abelianHeightsDef_396]
  push_cast
  field_simp
  ring

theorem core_arithmetic_eq_lem_13492 (ℓ : ℕ) (hℓ : 1 ≤ ℓ) :
    3 * A.rho ℓ * CoreArithmeticNs1994 ℓ / A.abelianHeightsDef_498 ℓ = 6 * 10 ^ 5 * (ℓ : ℝ) ^ 23 := by
  have h0 : (ℓ : ℝ) ≠ 0 := by positivity
  simp only [A.rho, A.abelianHeightsDef_498, CoreArithmeticNs1994, abelianHeightsDef_396]
  push_cast
  field_simp
  ring

theorem core_arithmetic_eq_lem_684 (ℓ : ℕ) : A.rho ℓ * CoreArithmeticNs1994 ℓ = 2 * 10 ^ 5 * (ℓ : ℝ) ^ 30 := by
  simp only [A.rho, CoreArithmeticNs1994, abelianHeightsDef_396]
  push_cast
  ring

end AbelianHeightsNs446.MatrixLinearNs1640.CoreArithmeticNs554

namespace AbelianHeightsNs446.MatrixLinearNs1640

open AbelianHeightsNs446.MatrixLinearNs1640.CoreArithmeticNs554

theorem core_arithmetic_le_lem_6770 : AbelianHeightsNs446.MatrixLinearNs1640.A.IsAbelianHeightsExistsPred114 := by
  intro ℓ hℓ
  have h1 : 1 ≤ ℓ := by omega
  refine ⟨2 * (2 * 10 ^ 5 * ℓ ^ 23) + 1, ⟨2 * 10 ^ 5 * ℓ ^ 23, rfl⟩, ?_, ?_⟩
  · rw [core_arithmetic_eq_lem_25074 ℓ h1]
    push_cast
    linarith
  · rw [core_arithmetic_eq_lem_13492 ℓ h1]
    push_cast
    have : (1 : ℝ) ≤ (ℓ : ℝ) ^ 23 := one_le_pow₀ (by exact_mod_cast h1)
    nlinarith

theorem core_arithmetic_le_lem_5894 : AbelianHeightsNs446.MatrixLinearNs1640.A.IsAbelianHeightsLePred66 := by
  intro ℓ n1 hℓ hn1
  have h1 : 1 ≤ ℓ := by omega
  have hL : (46000 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ
  have h_le_hyp_4022 : (0 : ℝ) < (ℓ : ℝ) := by linarith
  rw [core_arithmetic_eq_lem_13492 ℓ h1] at hn1
  set q : ℝ := A.rho ℓ * CoreArithmeticNs1994 ℓ with hq
  have h_step_hyp_14030 : q = 2 * 10 ^ 5 * (ℓ : ℝ) ^ 30 := core_arithmetic_eq_lem_684 ℓ
  have polynomial_rings_eq_lem_774 : 6 ≤ q := by
    rw [h_step_hyp_14030]
    have : (1 : ℝ) ≤ (ℓ : ℝ) ^ 30 := one_le_pow₀ (by linarith)
    nlinarith
  have hbase : 4 * A.MatrixLinearNs328 ℓ / A.expDef_4 ℓ = Real.exp (Real.log 4 + 7 / 2 * q) := by
    rw [Real.exp_add, Real.exp_log (by norm_num), A.MatrixLinearNs328, A.expDef_4, mul_div_assoc, ← Real.exp_sub]
    congr 2
    rw [hq]
    ring
  rw [hbase, ← Real.exp_nat_mul]
  have h2 : (2 : ℝ) ^ (CoreArithmeticNs1994 ℓ * abelianHeightsDef_396 ℓ ^ 4) = Real.exp ((CoreArithmeticNs1994 ℓ * abelianHeightsDef_396 ℓ ^ 4 : ℕ) * Real.log 2) := by
    rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
  rw [h2, Real.exp_lt_exp]
  have h_log_le_hyp_508 : Real.log 4 ≤ 3 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 4 by norm_num)
    linarith
  have h_log_eq_hyp_6 := Real.log_two_gt_d9
  have hT : ((CoreArithmeticNs1994 ℓ : ℕ) : ℝ) = 2 * 10 ^ 5 * (ℓ : ℝ) ^ 28 := by
    simp only [CoreArithmeticNs1994, abelianHeightsDef_396]
    push_cast
    ring
  have hD : ((abelianHeightsDef_396 ℓ : ℕ) : ℝ) ^ 4 = (ℓ : ℝ) ^ 56 := by
    simp only [abelianHeightsDef_396]
    push_cast
    ring
  push_cast
  rw [hT, hD]
  have core_arithmetic_le_lem_1142 : (0 : ℝ) ≤ n1 := Nat.cast_nonneg n1
  have hA : Real.log 4 + 7 / 2 * q ≤ 4 * q := by linarith
  have h_ne_zero_hyp_1368 : 0 ≤ Real.log 4 + 7 / 2 * q := by
    have := Real.log_nonneg (show (1 : ℝ) ≤ 4 by norm_num)
    linarith
  set L := (ℓ : ℝ) with h_log_abs_hyp_20
  have h_lt_hyp_544 : 0 < L ^ 28 := by positivity
  have h_lt_hyp_102 : 0 < L ^ 53 := by positivity
  have val_fld_4420 : (46000 : ℝ) ^ 3 ≤ L ^ 3 := pow_le_pow_left₀ (by norm_num) hL 3
  have key : (4 * (2 * 10 ^ 5 * L ^ 28) * n1) * (Real.log 4 + 7 / 2 * q) ≤
      (4 * (2 * 10 ^ 5 * L ^ 28)) * (6 * 10 ^ 5 * L ^ 23) * (4 * (2 * 10 ^ 5 * L ^ 30)) := by
    have h_le_hyp_3954 : (n1 : ℝ) ≤ 6 * 10 ^ 5 * L ^ 23 := by linarith
    have e1 : (4 * (2 * 10 ^ 5 * L ^ 28) * n1) ≤ (4 * (2 * 10 ^ 5 * L ^ 28)) * (6 * 10 ^ 5 * L ^ 23) :=
      mul_le_mul_of_nonneg_left h_le_hyp_3954 (by positivity)
    rw [← h_step_hyp_14030]
    calc (4 * (2 * 10 ^ 5 * L ^ 28) * n1) * (Real.log 4 + 7 / 2 * q)
        ≤ ((4 * (2 * 10 ^ 5 * L ^ 28)) * (6 * 10 ^ 5 * L ^ 23)) * (Real.log 4 + 7 / 2 * q) :=
          mul_le_mul_of_nonneg_right e1 h_ne_zero_hyp_1368
      _ ≤ _ := mul_le_mul_of_nonneg_left hA (by positivity)
  refine lt_of_le_of_lt key ?_
  have e2 : (4 * (2 * 10 ^ 5 * L ^ 28)) * (6 * 10 ^ 5 * L ^ 23) * (4 * (2 * 10 ^ 5 * L ^ 30)) =
      (2 * 10 ^ 5 * L ^ 28) * (192 * 10 ^ 10 * L ^ 53) := by ring
  have matrix_linear_eq_lem_9940 : 2 * 10 ^ 5 * L ^ 28 * L ^ 56 * Real.log 2 =
      (2 * 10 ^ 5 * L ^ 28) * (L ^ 53 * L ^ 3 * Real.log 2) := by ring
  rw [e2, matrix_linear_eq_lem_9940]
  apply mul_lt_mul_of_pos_left _ (by positivity)
  have : L ^ 53 * (46000 : ℝ) ^ 3 * 0.6931471803 ≤ L ^ 53 * L ^ 3 * Real.log 2 := by
    apply mul_le_mul (mul_le_mul_of_nonneg_left val_fld_4420 h_lt_hyp_102.le) h_log_eq_hyp_6.le (by norm_num) (by positivity)
  nlinarith

end AbelianHeightsNs446.MatrixLinearNs1640
