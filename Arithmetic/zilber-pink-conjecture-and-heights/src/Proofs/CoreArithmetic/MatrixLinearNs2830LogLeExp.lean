module
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp

@[expose] public section

noncomputable section
namespace AnalyticZeroFree.Field.Quantitative.MatrixLinearNs2830

namespace CoreArithmeticNs2644

theorem log_le_of_exp_lem_44 {N T G' e' c x : ℝ} (hN : 1 ≤ N) (hT : 100 ≤ T) (h_le_hyp_11490 : 1 ≤ G') (he'0 : 0 < e')
    (h_step_hyp_26470 : Real.log (G' / e') ≤ T) (h_step_hyp_44056 : N ≤ Real.exp T) (hc0 : 0 ≤ c) (hc : c ≤ 16) (hx1 : 1 ≤ x)
    (hx : x ≤ c * N ^ 2 * (G' / e')) : 0 ≤ Real.log x ∧ Real.log x ≤ 4 * T := by
  refine ⟨Real.log_nonneg hx1, ?_⟩
  rw [Real.log_le_iff_le_exp (by linarith)]
  have hE : T + 1 ≤ Real.exp T := Real.add_one_le_exp T
  have polynomial_rings_eq_lem_1442 : 0 ≤ G' / e' := div_nonneg (by linarith) he'0.le
  have hq : G' / e' ≤ Real.exp T := (Real.log_le_iff_le_exp (div_pos (by linarith) he'0)).1 h_step_hyp_26470
  have hN2 : N ^ 2 ≤ Real.exp T ^ 2 := pow_le_pow_left₀ (by linarith) h_step_hyp_44056 2
  have h4 : Real.exp (4 * T) = Real.exp T * Real.exp T ^ 2 * Real.exp T := by
    rw [show 4 * T = T + T + T + T by ring, Real.exp_add, Real.exp_add, Real.exp_add]; ring
  rw [h4]
  calc x ≤ c * N ^ 2 * (G' / e') := hx
    _ ≤ Real.exp T * Real.exp T ^ 2 * Real.exp T :=
      mul_le_mul (mul_le_mul (by linarith) hN2 (by positivity) (by positivity)) hq polynomial_rings_eq_lem_1442 (by positivity)

theorem tensorLiouvilleDef_6 {artinGaloisDef_1328 N T G G' : ℝ} (prop_fld_2202 : 1 ≤ artinGaloisDef_1328) (hN : 1 ≤ N) (val_fld_5822 : 1 ≤ T) (h_le_hyp_11490 : 1 ≤ G')
    (hG : (50 * artinGaloisDef_1328 * N ^ 2 * T) ^ 2 * G' ≤ G) :
    2500 * (N * (artinGaloisDef_1328 * N ^ 2 * T * G')) ≤ G ∧ 2500 * (artinGaloisDef_1328 * N ^ 2 * T * G') ≤ G ∧ N ≤ G ∧
      200000 * (artinGaloisDef_1328 * N ^ 7 * G' * (artinGaloisDef_1328 * N ^ 2 * T * G')) ≤ G ^ 3 := by
  have val_fld_4070 : 0 ≤ N := by linarith
  have h_ne_zero_hyp_712 : 0 ≤ G' := by linarith
  have h_card_hyp_30 : 1 ≤ artinGaloisDef_1328 * T := one_le_mul_of_one_le_of_one_le prop_fld_2202 val_fld_5822
  have hNN : N ≤ N ^ 2 := by nlinarith
  have h_le_hyp_9882 : (1 : ℝ) ≤ N ^ 2 := one_le_pow₀ hN
  have hP1 : 1 ≤ artinGaloisDef_1328 * N ^ 2 * T := by
    linarith [mul_nonneg (sub_nonneg.2 h_card_hyp_30) (sub_nonneg.2 h_le_hyp_9882)]
  have hPN : N ≤ artinGaloisDef_1328 * N ^ 2 * T := by linarith [mul_nonneg (sq_nonneg N) (sub_nonneg.2 h_card_hyp_30)]
  have hK1 : 1 ≤ artinGaloisDef_1328 * N ^ 2 * T * G' := by
    linarith [mul_nonneg (sub_nonneg.2 hP1) (sub_nonneg.2 h_le_hyp_11490)]
  have hK0 : 0 ≤ artinGaloisDef_1328 * N ^ 2 * T * G' := by linarith
  have hGK : 2500 * (artinGaloisDef_1328 * N ^ 2 * T) * (artinGaloisDef_1328 * N ^ 2 * T * G') ≤ G := by linarith
  have h_step_hyp_59438 : 2500 * (N * (artinGaloisDef_1328 * N ^ 2 * T * G')) ≤ G := by
    linarith [mul_le_mul_of_nonneg_right hPN hK0]
  have h_log_le_hyp_542 : N ≤ G := by linarith [mul_le_mul_of_nonneg_left hK1 val_fld_4070, mul_nonneg val_fld_4070 hK0]
  have h_ne_zero_hyp_1506 : 0 ≤ G := by linarith
  have h_le_hyp_5462 : 0 ≤ 2500 * (artinGaloisDef_1328 * N ^ 2 * T) * (artinGaloisDef_1328 * N ^ 2 * T * G') := by
    linarith [mul_nonneg (by linarith : (0 : ℝ) ≤ artinGaloisDef_1328 * N ^ 2 * T) hK0]
  have h_step_hyp_61424 : 0 ≤ N ^ 7 * G' * (artinGaloisDef_1328 * N ^ 2 * T * G') := mul_nonneg (mul_nonneg (pow_nonneg val_fld_4070 7) h_ne_zero_hyp_712) hK0
  have h1 := mul_le_mul (mul_le_mul hGK hGK h_le_hyp_5462 h_ne_zero_hyp_1506) h_log_le_hyp_542 val_fld_4070 (mul_nonneg h_ne_zero_hyp_1506 h_ne_zero_hyp_1506)
  have h2 : artinGaloisDef_1328 ≤ artinGaloisDef_1328 ^ 3 * T ^ 3 := by
    have : 1 ≤ artinGaloisDef_1328 ^ 2 * T ^ 3 := one_le_mul_of_one_le_of_one_le (one_le_pow₀ prop_fld_2202) (one_le_pow₀ val_fld_5822)
    linarith [mul_le_mul_of_nonneg_left this (by linarith : (0 : ℝ) ≤ artinGaloisDef_1328)]
  have h3 := mul_le_mul_of_nonneg_right h2 h_step_hyp_61424
  have h4 : 0 ≤ artinGaloisDef_1328 ^ 3 * T ^ 3 * (N ^ 7 * G' * (artinGaloisDef_1328 * N ^ 2 * T * G')) := mul_nonneg (by positivity) h_step_hyp_61424
  refine ⟨h_step_hyp_59438, by linarith [mul_le_mul_of_nonneg_right hP1 hK0], h_log_le_hyp_542, ?_⟩
  linarith [h1, h3, h4]

theorem convex_measure_eq_lem_1892 {d artinGaloisDef_1328 N T G e Λ G' A H₁ M₂ H₂ : ℝ} (core_arithmetic_eq_lem_3242 : 1 ≤ d) (hdc : d ≤ artinGaloisDef_1328) (hN : 1 ≤ N)
    (hT : 100 ≤ T) (h_step_hyp_47444 : T ≤ G) (he : 0 < e) (he1 : e ≤ 1 / T) (hΛ : (G / e) ^ 20 ≤ Λ) (h_le_hyp_11490 : 1 ≤ G')
    (hG : (50 * artinGaloisDef_1328 * N ^ 2 * T) ^ 2 * G' ≤ G) (h_ne_zero_hyp_1368 : 0 ≤ A) (hA : A ≤ 3 * N * G') (h_le_hyp_6896 : 0 ≤ H₁)
    (hH₁ : H₁ ≤ 13 * (artinGaloisDef_1328 * N ^ 2 * T * G')) (h_le_hyp_13962 : 0 ≤ M₂) (hM₂ : M₂ ≤ 8 * N ^ 2 * G') (h_le_hyp_9188 : 0 ≤ H₂)
    (hH₂ : H₂ ≤ 45 * N * (artinGaloisDef_1328 * N ^ 2 * T * G')) :
    d * (8 * A * N ^ 3 * H₁) / (e / (4 * N)) ^ 3 ≤ Λ ∧ d * (8 * M₂ * N ^ 3 * H₂) / (e / 4) ^ 3 ≤ Λ ∧
      2 * M₂ ≤ G ∧ H₂ ≤ G := by
  have prop_fld_2202 : 1 ≤ artinGaloisDef_1328 := core_arithmetic_eq_lem_3242.trans hdc
  have val_fld_5822 : 1 ≤ T := by linarith
  have val_fld_4070 : 0 ≤ N := by linarith
  have h_ne_zero_hyp_712 : 0 ≤ G' := by linarith
  obtain ⟨h_step_hyp_59438, hGK, h_log_le_hyp_542, h_step_hyp_36490⟩ := tensorLiouvilleDef_6 prop_fld_2202 hN val_fld_5822 h_le_hyp_11490 hG
  have h_card_hyp_30 : 1 ≤ artinGaloisDef_1328 * T := one_le_mul_of_one_le_of_one_le prop_fld_2202 val_fld_5822
  have hK0 : 0 ≤ artinGaloisDef_1328 * N ^ 2 * T * G' := by
    linarith [mul_le_mul_of_nonneg_left h_card_hyp_30 (mul_nonneg (sq_nonneg N) h_ne_zero_hyp_712), mul_nonneg (sq_nonneg N) h_ne_zero_hyp_712]
  have h_ne_zero_hyp_1506 : 0 ≤ G := by linarith
  have h_mem_hyp_2608 : 0 ≤ artinGaloisDef_1328 * N ^ 7 * G' * (artinGaloisDef_1328 * N ^ 2 * T * G') :=
    mul_nonneg (mul_nonneg (mul_nonneg (by linarith) (pow_nonneg val_fld_4070 7)) h_ne_zero_hyp_712) hK0
  have hT' : 1 / T ≤ 1 := by rw [div_le_one (by linarith)]; linarith
  have h_le_hyp_13902 : 1 ≤ G / e := by rw [le_div_iff₀ he]; linarith
  have hfin : ∀ X : ℝ, X ≤ G ^ 3 → X / e ^ 3 ≤ Λ := fun X hX =>
    calc X / e ^ 3 ≤ G ^ 3 / e ^ 3 := div_le_div_of_nonneg_right hX (pow_pos he 3).le
      _ = (G / e) ^ 3 := (div_pow G e 3).symm
      _ ≤ (G / e) ^ 20 := pow_le_pow_right₀ h_le_hyp_13902 (by norm_num)
      _ ≤ Λ := hΛ
  have h_le_hyp_12728 : 0 ≤ 3 * N * G' := by have := mul_nonneg val_fld_4070 h_ne_zero_hyp_712; linarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [div_pow, div_div_eq_mul_div]
    apply hfin
    have s1 := mul_le_mul hA hH₁ h_le_hyp_6896 h_le_hyp_12728
    have s2 : 8 * A * N ^ 3 * H₁ ≤ 8 * (3 * N * G') * N ^ 3 * (13 * (artinGaloisDef_1328 * N ^ 2 * T * G')) := by
      linarith [mul_le_mul_of_nonneg_left s1 (pow_nonneg val_fld_4070 3)]
    have s0 : 0 ≤ 8 * A * N ^ 3 * H₁ :=
      mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) h_ne_zero_hyp_1368) (pow_nonneg val_fld_4070 3)) h_le_hyp_6896
    have witt_subspace_eq_lem_2272 := mul_le_mul hdc s2 s0 (by linarith)
    have witt_subspace_eq_lem_3180 := mul_le_mul_of_nonneg_right witt_subspace_eq_lem_2272 (pow_nonneg (by linarith : (0 : ℝ) ≤ 4 * N) 3)
    linarith [witt_subspace_eq_lem_3180, h_step_hyp_36490, h_mem_hyp_2608]
  · rw [div_pow, div_div_eq_mul_div]
    apply hfin
    have prop_fld_1538 : 0 ≤ 8 * N ^ 2 * G' := by have := mul_nonneg (sq_nonneg N) h_ne_zero_hyp_712; linarith
    have s1 := mul_le_mul hM₂ hH₂ h_le_hyp_9188 prop_fld_1538
    have s2 : 8 * M₂ * N ^ 3 * H₂ ≤
        8 * (8 * N ^ 2 * G') * N ^ 3 * (45 * N * (artinGaloisDef_1328 * N ^ 2 * T * G')) := by
      linarith [mul_le_mul_of_nonneg_left s1 (pow_nonneg val_fld_4070 3)]
    have s0 : 0 ≤ 8 * M₂ * N ^ 3 * H₂ :=
      mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) h_le_hyp_13962) (pow_nonneg val_fld_4070 3)) h_le_hyp_9188
    have witt_subspace_eq_lem_2272 := mul_le_mul hdc s2 s0 (by linarith)
    have witt_subspace_eq_lem_3180 := mul_le_mul_of_nonneg_right witt_subspace_eq_lem_2272 (by norm_num : (0 : ℝ) ≤ 4 ^ 3)
    have h_le_hyp_11184 : 0 ≤ artinGaloisDef_1328 * N ^ 6 * G' * (artinGaloisDef_1328 * N ^ 2 * T * G') := by
      have := mul_nonneg (mul_nonneg (mul_nonneg (by linarith : (0 : ℝ) ≤ artinGaloisDef_1328) (pow_nonneg val_fld_4070 6)) h_ne_zero_hyp_712) hK0
      linarith
    have core_arithmetic_eq_lem_23628 := mul_le_mul_of_nonneg_left hN h_le_hyp_11184
    linarith [witt_subspace_eq_lem_3180, h_step_hyp_36490, h_mem_hyp_2608, core_arithmetic_eq_lem_23628]
  · linarith [mul_le_mul_of_nonneg_left h_card_hyp_30 (mul_nonneg (sq_nonneg N) h_ne_zero_hyp_712)]
  · linarith [mul_nonneg val_fld_4070 hK0]

theorem matrixDef_584 {d artinGaloisDef_1328 N T G' L₁ L₂ : ℝ} (core_arithmetic_eq_lem_3242 : 1 ≤ d) (hdc : d ≤ artinGaloisDef_1328) (hN : 1 ≤ N) (hT : 100 ≤ T)
    (h_le_hyp_11490 : 1 ≤ G') (h_step_hyp_62540 : 0 ≤ L₁) (h1b : L₁ ≤ 4 * T) (h_step_hyp_34306 : 0 ≤ L₂) (h2b : L₂ ≤ 4 * T) :
    0 ≤ N * (G' + 2) ∧ N * (G' + 2) ≤ 3 * N * G' ∧
    0 ≤ N * G' + artinGaloisDef_1328 * N * (N * (G' + 2)) * L₁ ∧
    N * G' + artinGaloisDef_1328 * N * (N * (G' + 2)) * L₁ ≤ 13 * (artinGaloisDef_1328 * N ^ 2 * T * G') ∧
    0 ≤ N * (2 * (N * (G' + 2)) + 2) ∧ N * (2 * (N * (G' + 2)) + 2) ≤ 8 * N ^ 2 * G' ∧
    0 ≤ N * (N * G' + artinGaloisDef_1328 * N * (N * (G' + 2)) * L₁) + artinGaloisDef_1328 * N * (N * (2 * (N * (G' + 2)) + 2)) * L₂ ∧
    N * (N * G' + artinGaloisDef_1328 * N * (N * (G' + 2)) * L₁) + artinGaloisDef_1328 * N * (N * (2 * (N * (G' + 2)) + 2)) * L₂ ≤
      45 * N * (artinGaloisDef_1328 * N ^ 2 * T * G') := by
  have val_fld_4070 : 0 ≤ N := by linarith
  have h_ne_zero_hyp_712 : 0 ≤ G' := by linarith
  have prop_fld_2202 : 0 ≤ artinGaloisDef_1328 := by linarith
  have h_le_hyp_2026 : 0 ≤ artinGaloisDef_1328 * N := mul_nonneg prop_fld_2202 val_fld_4070
  have h_le_hyp_12728 : 0 ≤ N * G' := mul_nonneg val_fld_4070 h_ne_zero_hyp_712
  have hNN : N ≤ N ^ 2 := by linarith [mul_le_mul_of_nonneg_left hN val_fld_4070]
  have h_le_hyp_1862 : N ^ 2 ≤ N ^ 2 * G' := by linarith [mul_le_mul_of_nonneg_left h_le_hyp_11490 (sq_nonneg N)]
  have h_le_hyp_12664 : 0 ≤ N ^ 2 * G' := mul_nonneg (sq_nonneg N) h_ne_zero_hyp_712
  have h_card_hyp_30 : 1 ≤ artinGaloisDef_1328 * T := one_le_mul_of_one_le_of_one_le (core_arithmetic_eq_lem_3242.trans hdc) (by linarith)
  have hK : N ^ 2 * G' ≤ artinGaloisDef_1328 * N ^ 2 * T * G' := by
    linarith [mul_le_mul_of_nonneg_left h_card_hyp_30 h_le_hyp_12664]
  have h_ne_zero_hyp_1368 : 0 ≤ N * (G' + 2) := by linarith
  have hA : N * (G' + 2) ≤ 3 * N * G' := by linarith [mul_le_mul_of_nonneg_left h_le_hyp_11490 val_fld_4070]
  have hI0 : 0 ≤ artinGaloisDef_1328 * N * (N * (G' + 2)) * L₁ := mul_nonneg (mul_nonneg h_le_hyp_2026 h_ne_zero_hyp_1368) h_step_hyp_62540
  have h_le_hyp_6896 : 0 ≤ N * G' + artinGaloisDef_1328 * N * (N * (G' + 2)) * L₁ := by linarith
  have hH₁ : N * G' + artinGaloisDef_1328 * N * (N * (G' + 2)) * L₁ ≤ 13 * (artinGaloisDef_1328 * N ^ 2 * T * G') := by
    have h := mul_le_mul (mul_le_mul_of_nonneg_left hA h_le_hyp_2026) h1b h_step_hyp_62540
      (by linarith [mul_nonneg h_le_hyp_2026 h_le_hyp_12728])
    linarith [mul_le_mul_of_nonneg_right hNN h_ne_zero_hyp_712]
  have h_le_hyp_13962 : 0 ≤ N * (2 * (N * (G' + 2)) + 2) := by linarith [sq_nonneg N]
  have hM₂ : N * (2 * (N * (G' + 2)) + 2) ≤ 8 * N ^ 2 * G' := by linarith
  have h_mem_hyp_552 : 0 ≤ artinGaloisDef_1328 * N * (N * (2 * (N * (G' + 2)) + 2)) * L₂ := mul_nonneg (mul_nonneg h_le_hyp_2026 h_le_hyp_13962) h_step_hyp_34306
  refine ⟨h_ne_zero_hyp_1368, hA, h_le_hyp_6896, hH₁, h_le_hyp_13962, hM₂, by linarith [mul_nonneg val_fld_4070 h_le_hyp_6896], ?_⟩
  have h1 := mul_le_mul_of_nonneg_left hH₁ val_fld_4070
  have h2 := mul_le_mul (mul_le_mul_of_nonneg_left hM₂ h_le_hyp_2026) h2b h_step_hyp_34306 (by linarith [mul_nonneg h_le_hyp_2026 h_le_hyp_12664])
  linarith

end CoreArithmeticNs2644

theorem log_le_of_exp_lem_26 {d artinGaloisDef_1328 N T G e Λ G' e' : ℝ} (core_arithmetic_eq_lem_3242 : 1 ≤ d) (hdc : d ≤ artinGaloisDef_1328) (hN : 1 ≤ N) (hT : 100 ≤ T)
    (h_step_hyp_47444 : T ≤ G) (he : 0 < e) (he1 : e ≤ 1 / T) (hΛ : (G / e) ^ 20 ≤ Λ) (h_le_hyp_11490 : 1 ≤ G') (he'0 : 0 < e')
    (h_le_hyp_1266 : e' ≤ 1) (h_step_hyp_26470 : Real.log (G' / e') ≤ T) (h_step_hyp_44056 : N ≤ Real.exp T)
    (hG : (50 * artinGaloisDef_1328 * N ^ 2 * T) ^ 2 * G' ≤ G) :
    0 ≤ N * G' + artinGaloisDef_1328 * N * (N * (G' + 2)) * Real.log (2 * (N * (G' + 2)) / (e' / N)) ∧
    d * (8 * (N * (G' + 2)) * N ^ 3 *
        (N * G' + artinGaloisDef_1328 * N * (N * (G' + 2)) * Real.log (2 * (N * (G' + 2)) / (e' / N)))) /
      (e / (4 * N)) ^ 3 ≤ Λ ∧
    d * (8 * (N * (2 * (N * (G' + 2)) + 2)) * N ^ 3 *
        (N * (N * G' + artinGaloisDef_1328 * N * (N * (G' + 2)) * Real.log (2 * (N * (G' + 2)) / (e' / N))) +
          artinGaloisDef_1328 * N * (N * (2 * (N * (G' + 2)) + 2)) * Real.log (2 * (N * (2 * (N * (G' + 2)) + 2)) / e'))) /
      (e / 4) ^ 3 ≤ Λ ∧
    2 * (N * (2 * (N * (G' + 2)) + 2)) ≤ G ∧
    N * (N * G' + artinGaloisDef_1328 * N * (N * (G' + 2)) * Real.log (2 * (N * (G' + 2)) / (e' / N))) +
        artinGaloisDef_1328 * N * (N * (2 * (N * (G' + 2)) + 2)) * Real.log (2 * (N * (2 * (N * (G' + 2)) + 2)) / e') ≤ G := by
  have val_fld_4070 : 0 ≤ N := by linarith
  have h_ne_zero_hyp_712 : 0 ≤ G' := by linarith
  have hNN : N ≤ N ^ 2 := by linarith [mul_le_mul_of_nonneg_left hN val_fld_4070]
  have h_le_hyp_9882 : (1 : ℝ) ≤ N ^ 2 := one_le_pow₀ hN
  have h_le_hyp_1862 : N ^ 2 ≤ N ^ 2 * G' := by linarith [mul_le_mul_of_nonneg_left h_le_hyp_11490 (sq_nonneg N)]
  have h_le_hyp_12664 : 0 ≤ N ^ 2 * G' := mul_nonneg (sq_nonneg N) h_ne_zero_hyp_712
  have h_step_hyp_35760 : 1 ≤ 2 * (N * (G' + 2)) / (e' / N) := by
    rw [div_div_eq_mul_div, le_div_iff₀ he'0]; linarith
  have h_step_hyp_18458 : 2 * (N * (G' + 2)) / (e' / N) ≤ 6 * N ^ 2 * (G' / e') := by
    rw [div_div_eq_mul_div, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right (by linarith) he'0.le
  have h_le_hyp_2374 : 1 ≤ 2 * (N * (2 * (N * (G' + 2)) + 2)) / e' := by
    rw [le_div_iff₀ he'0]; linarith
  have h_step_hyp_52526 : 2 * (N * (2 * (N * (G' + 2)) + 2)) / e' ≤ 16 * N ^ 2 * (G' / e') := by
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (by linarith) he'0.le
  obtain ⟨h_step_hyp_62540, h1b⟩ := CoreArithmeticNs2644.log_le_of_exp_lem_44 hN hT h_le_hyp_11490 he'0 h_step_hyp_26470 h_step_hyp_44056 (by norm_num : (0 : ℝ) ≤ 6)
    (by norm_num) h_step_hyp_35760 h_step_hyp_18458
  obtain ⟨h_step_hyp_34306, h2b⟩ := CoreArithmeticNs2644.log_le_of_exp_lem_44 hN hT h_le_hyp_11490 he'0 h_step_hyp_26470 h_step_hyp_44056 (by norm_num : (0 : ℝ) ≤ 16)
    (by norm_num) h_le_hyp_2374 h_step_hyp_52526
  generalize Real.log (2 * (N * (G' + 2)) / (e' / N)) = L₁ at h_step_hyp_62540 h1b ⊢
  generalize Real.log (2 * (N * (2 * (N * (G' + 2)) + 2)) / e') = L₂ at h_step_hyp_34306 h2b ⊢
  obtain ⟨h_ne_zero_hyp_1368, hA, h_le_hyp_6896, hH₁, h_le_hyp_13962, hM₂, h_le_hyp_9188, hH₂⟩ := CoreArithmeticNs2644.matrixDef_584 core_arithmetic_eq_lem_3242 hdc hN hT h_le_hyp_11490 h_step_hyp_62540 h1b h_step_hyp_34306 h2b
  exact ⟨h_le_hyp_6896, CoreArithmeticNs2644.convex_measure_eq_lem_1892 core_arithmetic_eq_lem_3242 hdc hN hT h_step_hyp_47444 he he1 hΛ h_le_hyp_11490 hG h_ne_zero_hyp_1368 hA h_le_hyp_6896 hH₁ h_le_hyp_13962 hM₂ h_le_hyp_9188 hH₂⟩

end AnalyticZeroFree.Field.Quantitative.MatrixLinearNs2830
