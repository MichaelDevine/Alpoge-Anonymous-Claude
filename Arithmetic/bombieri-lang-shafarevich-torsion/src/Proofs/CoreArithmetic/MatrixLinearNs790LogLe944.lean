import Mathlib
import Proofs.ArtinGalois.MatrixLinearNs790LogExistsPred26
import Proofs.CoreArithmetic.CoreArithmeticNs1418CoreArithmeticEqPart2
set_option autoImplicit false

namespace MatrixLinearNs790

private lemma log_le_lem_944 (n : ℕ) {M : ℝ} (hM : 1 ≤ M) :
    Real.log (2 * M ^ n + 1) ≤ 2 + n * M := by
  have h_lt_hyp_2154 : 0 < M := by linarith
  have deriv_coeff_nat_deg_le_lem_6 : (1 : ℝ) ≤ M ^ n := one_le_pow₀ hM
  have h1 : Real.log (2 * M ^ n + 1) ≤ Real.log (3 * M ^ n) :=
    Real.log_le_log (by positivity) (by linarith)
  rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow] at h1
  have h3 : Real.log 3 ≤ 2 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 3 by norm_num)
    linarith
  have h4 : Real.log M ≤ M := by
    have := Real.log_le_sub_one_of_pos h_lt_hyp_2154
    linarith
  have h5 : (n : ℝ) * Real.log M ≤ n * M := mul_le_mul_of_nonneg_left h4 (Nat.cast_nonneg n)
  linarith

theorem core_arithmetic_exists_lem_922 : IsLogExistsPred26 := by
  intro n R₀ hR hκ
  obtain ⟨K, hK⟩ : ∃ K : ℕ, K = 90 * (2 * 2 ^ n * (n + 1) + 3) + 2 := ⟨_, rfl⟩
  refine ⟨1 + K * n + 3 * n, CoreArithmeticNs1418.matrix_linear_prop_of_surj_lem_4 hR (by rw [hK]; repeat' first | exact CoreArithmeticNs1418.Le.coreArithmeticDef_56 (by with_reducible assumption) | exact CoreArithmeticNs1418.CoreArithmeticNs580.core_arithmetic_eq_lem_4396 (by with_reducible assumption) (by positivity) | exact CoreArithmeticNs1418.CoreArithmeticNs580.log_sqrt_eq_lem (by with_reducible assumption) | (with_reducible first | apply CoreArithmeticNs1418.Le.add | apply CoreArithmeticNs1418.Le.mul | apply CoreArithmeticNs1418.Le.pow | apply CoreArithmeticNs1418.Le.core_arithmetic_eq_lem_178 | apply CoreArithmeticNs1418.CoreArithmeticNs580.matrix_det_eq_lem_2 | apply CoreArithmeticNs1418.CoreArithmeticNs580.add | apply CoreArithmeticNs1418.CoreArithmeticNs580.mul | apply CoreArithmeticNs1418.CoreArithmeticNs580.pow | apply CoreArithmeticNs1418.CoreArithmeticNs580.core_arithmetic_eq_lem_300 | apply CoreArithmeticNs1418.CoreArithmeticNs580.core_arithmetic_prop_lem_12 | apply CoreArithmeticNs1418.CoreArithmeticNs580.exp_abs_eq_lem | apply CoreArithmeticNs1418.CoreArithmeticNs580.log_eq_lem_2 | apply CoreArithmeticNs1418.CoreArithmeticNs580.core_arithmetic_eq_lem_44 | apply CoreArithmeticNs1418.CoreArithmeticNs580.core_arithmetic_eq_lem_16 | apply CoreArithmeticNs1418.CoreArithmeticNs580.sqrt_le_lem) | exact CoreArithmeticNs1418.Le.abelian_heights_le_lem_14 | exact CoreArithmeticNs1418.CoreArithmeticNs580.abelian_heights_le_lem_14), ?_⟩
  clear hκ hR
  intro d η s hη hs
  have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  obtain ⟨B, hB⟩ : ∃ B : ℝ, B = 2 * 2 ^ n * d * (n + 2 + η) + 3 := ⟨_, rfl⟩
  have hB0 : 0 ≤ 90 * s * B := by rw [hB]; positivity
  obtain ⟨M, hM⟩ : ∃ M : ℕ, M = ⌈90 * s * B⌉₊ + 1 := ⟨_, rfl⟩
  have h_eq_hyp_5284 : (M : ℝ) = ⌈90 * s * B⌉₊ + 1 := by rw [hM]; push_cast; ring
  have hM1 : (1 : ℝ) ≤ M := by
    rw [h_eq_hyp_5284]; linarith [(Nat.cast_nonneg _ : (0 : ℝ) ≤ ⌈90 * s * B⌉₊)]
  have h_le_hyp_11660 : 90 * s * B ≤ M := by
    rw [h_eq_hyp_5284]; linarith [Nat.le_ceil (90 * s * B)]
  have h_le_hyp_1182 : (M : ℝ) ≤ 90 * s * B + 2 := by
    rw [h_eq_hyp_5284]; linarith [Nat.ceil_lt_add_one hB0]
  refine ⟨M, by omega, ?_, ?_⟩
  · have diff_on_diff_exists_lem_8 := log_le_lem_944 n hM1
    have h_log_le_hyp_354 : Real.log 3 ≤ 2 := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 3 by norm_num)
      linarith
    have e2 : (2 + n * M + η : ℝ) ≤ (n + 2 + η) * M := by
      have : η ≤ η * M := by nlinarith
      nlinarith
    have e1 : 2 * 2 ^ n * (d : ℝ) * (Real.log (2 * (M : ℝ) ^ n + 1) + η)
        ≤ 2 * 2 ^ n * d * ((n + 2 + η) * M) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have matrix_linear_eq_lem_9940 : (M : ℝ) * B ≤ M ^ 2 / (90 * s) := by
      rw [le_div_iff₀ (by positivity)]
      nlinarith
    have matrix_linear_eq_lem_662 : 2 * 2 ^ n * (d : ℝ) * ((n + 2 + η) * M) + 2 < M * B := by
      rw [hB]; nlinarith
    linarith
  · obtain ⟨X, hX⟩ : ∃ X : ℝ, X = d + η + s + 2 := ⟨_, rfl⟩
    rw [← hX]
    have hX2 : 2 ≤ X := by rw [hX]; linarith
    have h_step_hyp_61424 : 0 ≤ X := by linarith
    have h_le_hyp_8760 : 8 ≤ X ^ 3 := by
      have := pow_le_pow_left₀ (by norm_num) hX2 3
      norm_num at this
      linarith
    have h_le_hyp_10364 : 4 ≤ X ^ 2 := by
      have := pow_le_pow_left₀ (by norm_num) hX2 2
      norm_num at this
      linarith
    have a1 : (n : ℝ) + 2 + η ≤ (n + 1) * X := by nlinarith
    have a2 : (d : ℝ) * (n + 2 + η) ≤ X * ((n + 1) * X) :=
      mul_le_mul (by rw [hX]; linarith) a1 (by positivity) h_step_hyp_61424
    have hBX : B ≤ (2 * 2 ^ n * (n + 1) + 3) * X ^ 2 := by
      have : 2 * 2 ^ n * ((d : ℝ) * (n + 2 + η)) ≤ 2 * 2 ^ n * (X * ((n + 1) * X)) :=
        mul_le_mul_of_nonneg_left a2 (by positivity)
      rw [hB]; nlinarith
    have hsB : s * B ≤ X * ((2 * 2 ^ n * (n + 1) + 3) * X ^ 2) :=
      mul_le_mul (by rw [hX]; linarith) hBX (by rw [hB]; positivity) h_step_hyp_61424
    have val_fld_5182 : (M : ℝ) ≤ K * X ^ 3 := by
      rw [hK]; push_cast; nlinarith
    have hKX : (K : ℝ) ≤ X ^ K := by
      have h1 : (K : ℝ) ≤ 2 ^ K := by exact_mod_cast (Nat.lt_two_pow_self).le
      exact h1.trans (pow_le_pow_left₀ (by norm_num) hX2 K)
    have h_le_hyp_8008 : (M : ℝ) ^ n ≤ (X ^ K) ^ n * (X ^ 3) ^ n := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (by positivity) (val_fld_5182.trans
        (mul_le_mul_of_nonneg_right hKX (by positivity))) n
    rw [pow_add, pow_add, pow_one, pow_mul, pow_mul]
    have : 0 ≤ (M : ℝ) ^ n := by positivity
    nlinarith

end MatrixLinearNs790

