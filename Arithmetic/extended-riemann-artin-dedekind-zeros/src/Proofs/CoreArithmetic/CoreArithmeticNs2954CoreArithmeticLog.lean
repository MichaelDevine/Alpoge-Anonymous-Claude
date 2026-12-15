module

public import Mathlib

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.CutOutInWeight.CoreArithmeticNs872.CoreArithmeticNs2954

theorem core_arithmetic_prop_of_log_lem_24 {h n r eA e' H M₀ N₃ W ArtinGaloisNs2734 CoreArithmeticNs2910 E₁ D ε₁ C₂ Θ : ℝ}
    (hh : 1 ≤ h) (hn : 2 ≤ n) (hr : 0 ≤ r) (hrn : r ≤ n) (hE : 0 ≤ E₁) (hN₃ : 1 ≤ N₃) (h_step_hyp_8892 : 1 ≤ M₀) (hH : 1 ≤ H)
    (hC : 0 ≤ C₂) (matrix_linear_eq_zero_lem_1192 : eA - n ≤ e') (h_le_hyp_6320 : e' ≤ eA) (he0 : 0 ≤ e') (hε : 0 ≤ ε₁)
    (h_step_hyp_17672 : ε₁ * n * (eA * Real.log 2) ^ 2 ≤ n ^ 2)
    (hD : D ≤ h * W * (eA * Real.log 2) + h * M₀ * E₁) (hW : H * W ≤ ArtinGaloisNs2734 + r * M₀) (h_le_hyp_11308 : r * eA ≤ H)
    (h_le_hyp_12856 : 0 ≤ ArtinGaloisNs2734) (hWr : ArtinGaloisNs2734 ≤ r * (H * M₀)) (h_eq_hyp_7034 : CoreArithmeticNs2910 ≤ e' * ArtinGaloisNs2734)
    (hΘ : 100 ≤ Θ) (h_le_hyp_6236 : D ≤ h * Θ) (h_le_hyp_1538 : H ≤ Θ) (h_card_le_hyp_364 : M₀ ≤ Θ) (h_step_hyp_6686 : N₃ ≤ Θ ^ 301) (h_le_hyp_1174 : n ≤ Θ)
    (h_step_hyp_40896 : C₂ ≤ Θ) :
    N₃ * (H * (D + h) - h * (e' * ArtinGaloisNs2734 - CoreArithmeticNs2910) * Real.log 2) +
          C₂ * h * (H * M₀) * N₃ * (n ^ 2 + ε₁ * n * (e' * Real.log 2) ^ 2) ≤
        N₃ * (h * CoreArithmeticNs2910 * Real.log 2 + h * (H * M₀) * (E₁ + (3 + 2 * C₂) * n ^ 2)) ∧
      N₃ * (H * (D + h) - h * (e' * ArtinGaloisNs2734 - CoreArithmeticNs2910) * Real.log 2) +
          C₂ * h * (H * M₀) * N₃ * (n ^ 2 + ε₁ * n * (e' * Real.log 2) ^ 2) ≤ h * Θ ^ 350 := by
  have h_le_hyp_4022 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have val_fld_5668 : Real.log 2 < 1 := by
    have := Real.log_two_lt_d9
    linarith
  set L2 := Real.log 2 with hL2
  have h_ne_zero_hyp_280 : 0 ≤ H := by linarith
  have val_fld_4070 : 0 ≤ N₃ := by linarith
  have prop_fld_1538 : 0 ≤ M₀ := by linarith
  have infPlaceFinPlaceDiscrDef : 0 ≤ h := by linarith
  have core_arithmetic_le_lem_1142 : 0 ≤ n := by linarith
  have h_le_hyp_6660 : 0 ≤ Θ := by linarith
  have h_le_hyp_10286 : 1 ≤ Θ := by linarith
  have h_step_hyp_44916 : 0 ≤ eA := le_trans he0 h_le_hyp_6320
  have h_exp_hyp_84 : 0 ≤ H * M₀ := mul_nonneg h_ne_zero_hyp_280 prop_fld_1538
  have h_step_hyp_1130 : 0 ≤ h * L2 := mul_nonneg infPlaceFinPlaceDiscrDef h_le_hyp_4022.le
  have hn2 : 4 ≤ n ^ 2 := by nlinarith only [hn]
  have hq : ε₁ * n * (e' * L2) ^ 2 ≤ n ^ 2 := by
    have h1 : (e' * L2) ^ 2 ≤ (eA * L2) ^ 2 :=
      pow_le_pow_left₀ (mul_nonneg he0 h_le_hyp_4022.le) (mul_le_mul_of_nonneg_right h_le_hyp_6320 h_le_hyp_4022.le) 2
    exact le_trans (mul_le_mul_of_nonneg_left h1 (mul_nonneg hε core_arithmetic_le_lem_1142)) h_step_hyp_17672
  have val_fld_5594 : 0 ≤ C₂ * h * (H * M₀) * N₃ :=
    mul_nonneg (mul_nonneg (mul_nonneg hC infPlaceFinPlaceDiscrDef) h_exp_hyp_84) val_fld_4070
  have f1 : C₂ * h * (H * M₀) * N₃ * (n ^ 2 + ε₁ * n * (e' * L2) ^ 2) ≤
      C₂ * h * (H * M₀) * N₃ * (2 * n ^ 2) :=
    mul_le_mul_of_nonneg_left (by linarith only [hq]) val_fld_5594
  have a1 := mul_le_mul_of_nonneg_left hD h_ne_zero_hyp_280
  have mvpoly_poly_eq_lem_1986 := mul_le_mul_of_nonneg_left hW (mul_nonneg (mul_nonneg infPlaceFinPlaceDiscrDef h_step_hyp_44916) h_le_hyp_4022.le)
  have c1 : ArtinGaloisNs2734 * (eA - e') ≤ ArtinGaloisNs2734 * n := mul_le_mul_of_nonneg_left (by linarith) h_le_hyp_12856
  have c2 : ArtinGaloisNs2734 ≤ n * (H * M₀) := hWr.trans (mul_le_mul_of_nonneg_right hrn h_exp_hyp_84)
  have matrix_linear_eq_lem_12938 : ArtinGaloisNs2734 * n ≤ n * (H * M₀) * n := mul_le_mul_of_nonneg_right c2 core_arithmetic_le_lem_1142
  have combinatoricsGraphDef_634 := mul_le_mul_of_nonneg_left (c1.trans matrix_linear_eq_lem_12938) h_step_hyp_1130
  have d1 := mul_le_mul_of_nonneg_left h_le_hyp_11308 (mul_nonneg h_step_hyp_1130 prop_fld_1538)
  have h_step_hyp_61424 : 0 ≤ h * (H * M₀) * n ^ 2 := mul_nonneg (mul_nonneg infPlaceFinPlaceDiscrDef h_exp_hyp_84) (sq_nonneg n)
  have e1 := mul_le_mul_of_nonneg_right val_fld_5668.le h_step_hyp_61424
  have e2 := mul_le_mul_of_nonneg_right (val_fld_5668.le.trans (by linarith : (1 : ℝ) ≤ n ^ 2))
    (mul_nonneg infPlaceFinPlaceDiscrDef h_exp_hyp_84)
  have h_le_hyp_8008 : 1 ≤ M₀ * n ^ 2 := by nlinarith only [h_step_hyp_8892, hn2]
  have matrix_linear_eq_lem_9940 := mul_le_mul_of_nonneg_left h_le_hyp_8008 (mul_nonneg h_ne_zero_hyp_280 infPlaceFinPlaceDiscrDef)
  have hX : H * (D + h) - h * (e' * ArtinGaloisNs2734 - CoreArithmeticNs2910) * L2 - h * CoreArithmeticNs2910 * L2 ≤
      h * (H * M₀) * E₁ + 3 * (h * (H * M₀) * n ^ 2) := by
    linarith only [a1, mvpoly_poly_eq_lem_1986, combinatoricsGraphDef_634, d1, e1, e2, matrix_linear_eq_lem_9940]
  have hX' := mul_le_mul_of_nonneg_left hX val_fld_4070
  refine ⟨by linarith only [hX', f1], ?_⟩
  have g1 : 0 ≤ h * (e' * ArtinGaloisNs2734 - CoreArithmeticNs2910) * L2 :=
    mul_nonneg (mul_nonneg infPlaceFinPlaceDiscrDef (by linarith)) h_le_hyp_4022.le
  have h_le_hyp_11094 : h ≤ h * Θ := le_mul_of_one_le_right infPlaceFinPlaceDiscrDef h_le_hyp_10286
  have h_eq_hyp_6942 : D + h ≤ 2 * h * Θ := by linarith only [h_le_hyp_6236, h_le_hyp_11094]
  have h_le_hyp_3368 : 0 ≤ 2 * h * Θ := mul_nonneg (by linarith) h_le_hyp_6660
  have p1 : H * (D + h) ≤ Θ * (2 * h * Θ) :=
    (mul_le_mul_of_nonneg_left h_eq_hyp_6942 h_ne_zero_hyp_280).trans (mul_le_mul_of_nonneg_right h_le_hyp_1538 h_le_hyp_3368)
  have p2 : N₃ * (H * (D + h) - h * (e' * ArtinGaloisNs2734 - CoreArithmeticNs2910) * L2) ≤ N₃ * (Θ * (2 * h * Θ)) :=
    mul_le_mul_of_nonneg_left (by linarith only [p1, g1]) val_fld_4070
  have core_arithmetic_ne_zero_lem_70 : N₃ * (Θ * (2 * h * Θ)) ≤ Θ ^ 301 * (Θ * (2 * h * Θ)) :=
    mul_le_mul_of_nonneg_right h_step_hyp_6686 (mul_nonneg h_le_hyp_6660 h_le_hyp_3368)
  have witt_subspace_eq_lem_336 : C₂ * H ≤ Θ * Θ := mul_le_mul h_step_hyp_40896 h_le_hyp_1538 h_ne_zero_hyp_280 h_le_hyp_6660
  have core_arithmetic_exists_lem_182 : C₂ * H * M₀ ≤ Θ * Θ * Θ := mul_le_mul witt_subspace_eq_lem_336 h_card_le_hyp_364 prop_fld_1538 (mul_nonneg h_le_hyp_6660 h_le_hyp_6660)
  have matrix_linear_ne_zero_lem_334 : C₂ * H * M₀ * N₃ ≤ Θ * Θ * Θ * Θ ^ 301 :=
    mul_le_mul core_arithmetic_exists_lem_182 h_step_hyp_6686 val_fld_4070 (mul_nonneg (mul_nonneg h_le_hyp_6660 h_le_hyp_6660) h_le_hyp_6660)
  have core_arithmetic_exists_lem_1208 : n ^ 2 ≤ Θ ^ 2 := pow_le_pow_left₀ core_arithmetic_le_lem_1142 h_le_hyp_1174 2
  have polynomial_rings_eq_lem_2634 : C₂ * H * M₀ * N₃ * n ^ 2 ≤ Θ * Θ * Θ * Θ ^ 301 * Θ ^ 2 :=
    mul_le_mul matrix_linear_ne_zero_lem_334 core_arithmetic_exists_lem_1208 (sq_nonneg n) (by positivity)
  have core_arithmetic_eq_lem_8902 := mul_le_mul_of_nonneg_left polynomial_rings_eq_lem_2634 (by linarith : (0 : ℝ) ≤ 2 * h)
  have r1 : Θ ^ 303 ≤ Θ ^ 306 := pow_le_pow_right₀ h_le_hyp_10286 (by norm_num)
  have h_eq_hyp_404 := mul_le_mul_of_nonneg_left r1 infPlaceFinPlaceDiscrDef
  have r2 : (4 : ℝ) ≤ Θ ^ 44 := le_trans (by linarith) (le_self_pow₀ h_le_hyp_10286 (by norm_num))
  have matrix_linear_le_lem_238 : Θ ^ 350 = Θ ^ 306 * Θ ^ 44 := by ring
  have matrix_linear_le_lem_1950 := mul_le_mul_of_nonneg_left r2 (mul_nonneg infPlaceFinPlaceDiscrDef (pow_nonneg h_le_hyp_6660 306))
  have s1 : Θ ^ 301 * (Θ * (2 * h * Θ)) = 2 * (h * Θ ^ 303) := by ring
  have s2 : Θ * Θ * Θ * Θ ^ 301 * Θ ^ 2 = Θ ^ 306 := by ring
  rw [s2] at core_arithmetic_eq_lem_8902
  rw [s1] at core_arithmetic_ne_zero_lem_70
  rw [matrix_linear_le_lem_238]
  linarith only [p2, core_arithmetic_ne_zero_lem_70, f1, core_arithmetic_eq_lem_8902, h_eq_hyp_404, matrix_linear_le_lem_1950]

end ArtinDedekindLSeries.CutOutInWeight.CoreArithmeticNs872.CoreArithmeticNs2954
