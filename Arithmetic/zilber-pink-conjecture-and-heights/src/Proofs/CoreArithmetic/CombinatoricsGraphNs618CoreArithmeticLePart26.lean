module

public import Proofs.CoreArithmetic.CombinatoricsGraphNs618PrimeCardExists
public import Proofs.CoreArithmetic.CombinatoricsGraphNs618CoreArithmetic1628
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureLtPart4

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section
open scoped NNReal
namespace AnalyticZeroFree
namespace CoreArithmeticNs3166
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ConvexMeasureNs2026

theorem core_arithmetic_le_lem_3610 {G x MatrixLinearNs298 R T : ℝ} {c' : ℕ} (hT : 100 ≤ T) (h_step_hyp_20156 : T ≤ x) (hG : T ≤ G)
    (h_measurable_hyp_14 : MatrixLinearNs298 ≤ x ^ 2) (hR : R ≤ 3 * x ^ 6) :
    (MatrixLinearNs298 * G + R) + (MatrixLinearNs298 * G + x ^ c') + T ^ 2 + 100 ≤ 8 * G * x ^ (c' + 6) := by
  have hx1 : 1 ≤ x := by linarith
  have val_fld_2938 : 1 ≤ G := by linarith
  have hy2 : x ^ 2 ≤ x ^ (c' + 6) := pow_le_pow_right₀ hx1 (by omega)
  have h_ne_zero_hyp_1786 : x ^ 6 ≤ x ^ (c' + 6) := pow_le_pow_right₀ hx1 (by omega)
  have hyc : x ^ c' ≤ x ^ (c' + 6) := pow_le_pow_right₀ hx1 (by omega)
  have hy1 : x ≤ x ^ (c' + 6) := by simpa using pow_le_pow_right₀ hx1 (show 1 ≤ c' + 6 by omega)
  have val_fld_6406 : T ^ 2 ≤ x ^ 2 := pow_le_pow_left₀ (by linarith) h_step_hyp_20156 2
  have hy0 : 0 ≤ x ^ (c' + 6) := by positivity
  have h_mem_hyp_4320 : x ^ (c' + 6) ≤ G * x ^ (c' + 6) := le_mul_of_one_le_left hy0 val_fld_2938
  have h_le_hyp_7868 : MatrixLinearNs298 * G ≤ x ^ (c' + 6) * G := mul_le_mul_of_nonneg_right (h_measurable_hyp_14.trans hy2) (by linarith)
  nlinarith

theorem core_arithmetic_le_lem_4672 {x Q R T : ℝ} {c' : ℕ} (hT : 100 ≤ T) (h_step_hyp_20156 : T ≤ x) (hQ : Q ≤ x ^ 6)
    (hR : R ≤ 3 * x ^ 6) : (Q + 1 + R) + x ^ c' + T + 100 ≤ 8 * x ^ (c' + 6) := by
  have hx1 : 1 ≤ x := by linarith
  have h_ne_zero_hyp_1786 : x ^ 6 ≤ x ^ (c' + 6) := pow_le_pow_right₀ hx1 (by omega)
  have hyc : x ^ c' ≤ x ^ (c' + 6) := pow_le_pow_right₀ hx1 (by omega)
  have hy1 : x ≤ x ^ (c' + 6) := by simpa using pow_le_pow_right₀ hx1 (show 1 ≤ c' + 6 by omega)
  linarith

theorem core_arithmetic_le_lem_2628 {T : ℝ} {k : ℕ} (hT : 100 ≤ T) (hk : (k : ℝ) ≤ T ^ 61) : (k : ℝ) + 2 ≤ T ^ 62 := by
  have val_fld_5822 : 1 ≤ T := by linarith
  have h_le_hyp_5506 : T ≤ T ^ 61 := by simpa using pow_le_pow_right₀ val_fld_5822 (show 1 ≤ 61 by norm_num)
  calc (k : ℝ) + 2 ≤ 2 * T ^ 61 := by linarith
    _ ≤ T * T ^ 61 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ = T ^ 62 := by ring

theorem core_arithmetic_le_lem_6236 {T Λ : ℝ} {k : ℕ} (hT : 100 ≤ T) (hk : (k : ℝ) ≤ T ^ 61) (hΛ : T ^ 190 ≤ Λ) :
    (k + 2) * ((T ^ 190)⁻¹ + 4 * ((k : ℝ) + 1) ^ 2 * (T ^ 2 + 1) / Λ) ≤ 1 / 50 := by
  have val_fld_5822 : 1 ≤ T := by linarith
  have val_fld_2864 : 0 < T := by linarith
  have h_le_hyp_758 := core_arithmetic_le_lem_2628 hT hk
  have core_arithmetic_exists_lem_758 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have h_le_hyp_6862 : 0 < Λ := lt_of_lt_of_le (by positivity) hΛ
  have h1 : ((k : ℝ) + 2) * (T ^ 190)⁻¹ ≤ 1 / 100 := by
    have h_le_hyp_10012 : 100 ≤ T ^ 128 := hT.trans (by simpa using pow_le_pow_right₀ val_fld_5822 (show 1 ≤ 128 by norm_num))
    calc ((k : ℝ) + 2) * (T ^ 190)⁻¹ ≤ T ^ 62 * (T ^ 190)⁻¹ :=
          mul_le_mul_of_nonneg_right h_le_hyp_758 (by positivity)
      _ = (T ^ 128)⁻¹ := by field_simp
      _ ≤ 1 / 100 := by rw [one_div]; exact inv_anti₀ (by norm_num) h_le_hyp_10012
  have h2 : ((k : ℝ) + 2) * (4 * ((k : ℝ) + 1) ^ 2 * (T ^ 2 + 1) / Λ) ≤ 1 / 100 := by
    have schemes_curves_mem_lem_272 : (k : ℝ) + 1 ≤ T ^ 62 := by linarith
    have val_fld_6406 : T ^ 2 + 1 ≤ 2 * T ^ 2 := by nlinarith
    have hnum : ((k : ℝ) + 2) * (4 * ((k : ℝ) + 1) ^ 2 * (T ^ 2 + 1)) ≤ 8 * T ^ 188 := by
      calc ((k : ℝ) + 2) * (4 * ((k : ℝ) + 1) ^ 2 * (T ^ 2 + 1))
          ≤ T ^ 62 * (4 * (T ^ 62) ^ 2 * (2 * T ^ 2)) := by gcongr
        _ = 8 * T ^ 188 := by ring
    have h_le_hyp_5896 : 800 * T ^ 188 ≤ T ^ 190 := by
      have : (800 : ℝ) ≤ T ^ 2 := by nlinarith
      calc 800 * T ^ 188 ≤ T ^ 2 * T ^ 188 := mul_le_mul_of_nonneg_right this (by positivity)
        _ = T ^ 190 := by ring
    rw [← mul_div_assoc, div_le_iff₀ h_le_hyp_6862]
    linarith
  calc ((k : ℝ) + 2) * ((T ^ 190)⁻¹ + 4 * ((k : ℝ) + 1) ^ 2 * (T ^ 2 + 1) / Λ)
      = ((k : ℝ) + 2) * (T ^ 190)⁻¹ + ((k : ℝ) + 2) * (4 * ((k : ℝ) + 1) ^ 2 * (T ^ 2 + 1) / Λ) := by ring
    _ ≤ 1 / 50 := by linarith

theorem core_arithmetic_le_lem_6804 {T β G e Λ MatrixLinearNs298 : ℝ} {c' c k R₀ : ℕ} (hT : 100 ≤ T) (hc : 100 * c' + 100000 ≤ c) (h_step_hyp_16896 : 1 ≤ c')
    (hβ : T ^ c ≤ β) (he0 : 0 < e) (he : e ≤ (T ^ c)⁻¹) (h_step_hyp_14776 : T ≤ G) (h_step_hyp_58986 : (G / e) ^ 20 ≤ Λ) (h_eq_hyp_5424 : (β * T) ^ c ≤ Λ)
    (h_le_hyp_13260 : 0 ≤ MatrixLinearNs298) (h_measurable_hyp_14 : MatrixLinearNs298 ≤ β * T ^ 2) (hk : (k : ℝ) ≤ T ^ 61) (hR₀ : (R₀ : ℝ) ≤ 3 * β * T ^ 6) :
    ((k + 2) * ((MatrixLinearNs298 * G + R₀) + (MatrixLinearNs298 * G + (β * T) ^ c') + T ^ 2 + 100)) ^ 10 ≤ Λ ∧
    ((k + 2) * (((β * T ^ 2) ^ 2 * T ^ 2 + 1 + R₀) + (β * T) ^ c' + T + 100)) ^ 80 ≤ Λ ∧
    1 / 10 + (k + 1) * ((T ^ 190)⁻¹ + 4 * ((k : ℝ) + 1) ^ 2 * (T ^ 2 + 1) / Λ) ≤ 1 / 2 ∧
    (k + 2) * ((T ^ 190)⁻¹ + 4 * ((k : ℝ) + 1) ^ 2 * (T ^ 2 + 1) / Λ) ≤ 1 / 2 := by
  have val_fld_5822 : (1 : ℝ) ≤ T := by linarith
  have h_mem_hyp_1064 : 1 ≤ T ^ c := one_le_pow₀ val_fld_5822
  have h_le_hyp_2972 : 1 ≤ β := h_mem_hyp_1064.trans hβ
  have h_step_hyp_20156 : T ≤ β * T := le_mul_of_one_le_left (by linarith) h_le_hyp_2972
  have hx1 : 1 ≤ β * T := by linarith
  have h_le_hyp_1126 : (β * T) ^ 190 ≤ Λ := (pow_le_pow_right₀ hx1 (by omega)).trans h_eq_hyp_5424
  have h_le_hyp_9626 : T ^ 190 ≤ Λ := (pow_le_pow_left₀ (by linarith) h_step_hyp_20156 190).trans h_le_hyp_1126
  have h_le_hyp_6862 : 0 ≤ Λ := le_trans (by positivity) h_le_hyp_9626
  have he1 : e ≤ 1 := he.trans (inv_le_one_of_one_le₀ h_mem_hyp_1064)
  have h_ne_zero_hyp_1506 : 0 ≤ G := by linarith
  have h_step_hyp_26470 : G ≤ G / e := le_div_self h_ne_zero_hyp_1506 he0 he1
  have h_le_hyp_758 := core_arithmetic_le_lem_2628 hT hk
  have h_le_hyp_2038 : (k : ℝ) + 2 ≤ (β * T) ^ 62 := h_le_hyp_758.trans (pow_le_pow_left₀ (by linarith) h_step_hyp_20156 62)
  have core_arithmetic_exists_lem_758 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have h_le_hyp_1730 : β ≤ β ^ 2 := by nlinarith
  have h_le_hyp_15356 : β ≤ β ^ 6 := by simpa using pow_le_pow_right₀ h_le_hyp_2972 (show 1 ≤ 6 by norm_num)
  have h_le_hyp_7880 : β ^ 2 ≤ β ^ 6 := pow_le_pow_right₀ h_le_hyp_2972 (by norm_num)
  have val_fld_6406 : (0 : ℝ) ≤ T ^ 2 := by positivity
  have val_fld_1694 : (0 : ℝ) ≤ T ^ 6 := by positivity
  have h_le_hyp_3344 : MatrixLinearNs298 ≤ (β * T) ^ 2 := by
    rw [mul_pow]; exact h_measurable_hyp_14.trans (mul_le_mul_of_nonneg_right h_le_hyp_1730 val_fld_6406)
  have h_step_hyp_37832 : (R₀ : ℝ) ≤ 3 * (β * T) ^ 6 := by
    rw [mul_pow]; nlinarith [mul_le_mul_of_nonneg_right h_le_hyp_15356 val_fld_1694]
  have hQx : (β * T ^ 2) ^ 2 * T ^ 2 ≤ (β * T) ^ 6 := by
    have : (β * T ^ 2) ^ 2 * T ^ 2 = β ^ 2 * T ^ 6 := by ring
    rw [this, mul_pow]; exact mul_le_mul_of_nonneg_right h_le_hyp_7880 val_fld_1694
  have h_le_hyp_6580 : (8 : ℝ) ≤ β * T := by linarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hS := core_arithmetic_le_lem_3610 (c' := c') hT h_step_hyp_20156 h_step_hyp_14776 h_le_hyp_3344 h_step_hyp_37832
    have h_ne_zero_hyp_1368 : 0 ≤ ((k : ℝ) + 2) * ((MatrixLinearNs298 * G + R₀) + (MatrixLinearNs298 * G + (β * T) ^ c') + T ^ 2 + 100) := by positivity
    have hA : ((k : ℝ) + 2) * ((MatrixLinearNs298 * G + R₀) + (MatrixLinearNs298 * G + (β * T) ^ c') + T ^ 2 + 100) ≤
        G * (β * T) ^ (c' + 69) := by
      calc ((k : ℝ) + 2) * ((MatrixLinearNs298 * G + R₀) + (MatrixLinearNs298 * G + (β * T) ^ c') + T ^ 2 + 100)
          ≤ (β * T) ^ 62 * (8 * G * (β * T) ^ (c' + 6)) := by gcongr
        _ = G * (8 * (β * T) ^ (c' + 68)) := by ring
        _ ≤ G * ((β * T) * (β * T) ^ (c' + 68)) := by gcongr
        _ = G * (β * T) ^ (c' + 69) := by ring
    have h_ne_zero_hyp_138 := pow_le_pow_left₀ h_ne_zero_hyp_1368 hA 10
    have hsq : ((G * (β * T) ^ (c' + 69)) ^ 10) ^ 2 ≤ Λ ^ 2 := by
      calc ((G * (β * T) ^ (c' + 69)) ^ 10) ^ 2 = G ^ 20 * (β * T) ^ (20 * (c' + 69)) := by ring
        _ ≤ (G / e) ^ 20 * (β * T) ^ c :=
          mul_le_mul (pow_le_pow_left₀ h_ne_zero_hyp_1506 h_step_hyp_26470 20) (pow_le_pow_right₀ hx1 (by omega)) (by positivity)
            (by positivity)
        _ ≤ Λ * Λ := mul_le_mul h_step_hyp_58986 h_eq_hyp_5424 (by positivity) h_le_hyp_6862
        _ = Λ ^ 2 := by ring
    exact le_of_pow_le_pow_left₀ two_ne_zero h_le_hyp_6862 ((pow_le_pow_left₀ (by positivity) h_ne_zero_hyp_138 2).trans hsq)
  · have hS := core_arithmetic_le_lem_4672 (c' := c') hT h_step_hyp_20156 hQx h_step_hyp_37832
    have hB0 : 0 ≤ ((k : ℝ) + 2) * (((β * T ^ 2) ^ 2 * T ^ 2 + 1 + R₀) + (β * T) ^ c' + T + 100) := by positivity
    have hB : ((k : ℝ) + 2) * (((β * T ^ 2) ^ 2 * T ^ 2 + 1 + R₀) + (β * T) ^ c' + T + 100) ≤
        (β * T) ^ (c' + 69) := by
      calc ((k : ℝ) + 2) * (((β * T ^ 2) ^ 2 * T ^ 2 + 1 + R₀) + (β * T) ^ c' + T + 100)
          ≤ (β * T) ^ 62 * (8 * (β * T) ^ (c' + 6)) := by gcongr
        _ = 8 * (β * T) ^ (c' + 68) := by ring
        _ ≤ (β * T) * (β * T) ^ (c' + 68) := by gcongr
        _ = (β * T) ^ (c' + 69) := by ring
    calc (((k : ℝ) + 2) * (((β * T ^ 2) ^ 2 * T ^ 2 + 1 + R₀) + (β * T) ^ c' + T + 100)) ^ 80
        ≤ ((β * T) ^ (c' + 69)) ^ 80 := pow_le_pow_left₀ hB0 hB 80
      _ = (β * T) ^ (80 * (c' + 69)) := by ring
      _ ≤ (β * T) ^ c := pow_le_pow_right₀ hx1 (by omega)
      _ ≤ Λ := h_eq_hyp_5424
  · have h := core_arithmetic_le_lem_6236 hT hk h_le_hyp_9626
    have hε0 : 0 ≤ (T ^ 190)⁻¹ + 4 * ((k : ℝ) + 1) ^ 2 * (T ^ 2 + 1) / Λ := by positivity
    nlinarith
  · have h := core_arithmetic_le_lem_6236 hT hk h_le_hyp_9626
    linarith


theorem sqrt_le_lem_198 {T : ℝ} (hT : 0 < T) (n : ℕ) : Real.sqrt ((T ^ (2 * n))⁻¹) = (T ^ n)⁻¹ := by
  rw [pow_mul', ← inv_pow, Real.sqrt_sq (by positivity)]

theorem artin_galois_le_lem_4 {T : ℝ} (hT : 1 ≤ T) {m n : ℕ} (hmn : m ≤ n) : (T ^ n)⁻¹ ≤ (T ^ m)⁻¹ :=
  inv_anti₀ (by positivity) (pow_le_pow_right₀ hT hmn)

theorem artin_galois_le_lem_336 {T x : ℝ} (hT : 100 ≤ T) (hx0 : 0 ≤ x) (hx : x ≤ (T ^ 600)⁻¹) :
    coreArithmeticDef_620 x (3 * T ^ 2) ≤ (T ^ 122)⁻¹ := by
  have val_fld_2864 : 0 < T := by linarith
  have val_fld_5822 : 1 ≤ T := by linarith
  have hx1 : x < 1 := hx.trans_lt (inv_lt_one_of_one_lt₀ (one_lt_pow₀ (by linarith) (by norm_num)))
  have hsq : Real.sqrt x ≤ (T ^ 300)⁻¹ := by
    rw [← sqrt_le_lem_198 val_fld_2864 300]
    exact Real.sqrt_le_sqrt hx
  have hH := ConvexMeasureNs910.sqrt_le_lem_16 hx0 hx1
  have h1 : x * (3 * T ^ 2) ≤ 3 * (T ^ 598)⁻¹ := by
    calc x * (3 * T ^ 2) ≤ (T ^ 600)⁻¹ * (3 * T ^ 2) := by gcongr
      _ = 3 * (T ^ 598)⁻¹ := by field_simp
  have h_le_hyp_10710 : (T ^ 600)⁻¹ ≤ (T ^ 300)⁻¹ := artin_galois_le_lem_4 val_fld_5822 (by norm_num)
  have h_le_hyp_4010 : (T ^ 598)⁻¹ ≤ (T ^ 300)⁻¹ := artin_galois_le_lem_4 val_fld_5822 (by norm_num)
  have h_lt_hyp_26 : 6 * (T ^ 300)⁻¹ ≤ (T ^ 244)⁻¹ := by
    have h_le_hyp_3350 : (6 : ℝ) ≤ T ^ 56 := by
      have : (100 : ℝ) ≤ T ^ 56 := le_trans hT (by simpa using pow_le_pow_right₀ val_fld_5822 (by norm_num : 1 ≤ 56))
      linarith
    have : T ^ 300 = T ^ 244 * T ^ 56 := by ring
    rw [this, mul_inv, ← div_eq_mul_inv, mul_div_assoc', div_le_iff₀ (by positivity)]
    · calc 6 * (T ^ 244)⁻¹ ≤ T ^ 56 * (T ^ 244)⁻¹ := by gcongr
        _ = (T ^ 244)⁻¹ * T ^ 56 := by ring
  have hS : Real.binEntropy x + x * (3 * T ^ 2) ≤ (T ^ 244)⁻¹ := by linarith
  unfold coreArithmeticDef_620
  rw [← sqrt_le_lem_198 val_fld_2864 122]
  exact Real.sqrt_le_sqrt hS

theorem witt_subspace_le_of_log_exp_lem {T c : ℝ} (hT : 0 < T) {m n : ℕ} (hc : c ≤ T ^ n) :
    c * (T ^ (m + n))⁻¹ ≤ (T ^ m)⁻¹ := by
  have h1 : c * (T ^ n)⁻¹ ≤ 1 := by
    rw [← div_eq_mul_inv, div_le_one (by positivity)]; exact hc
  rw [pow_add, mul_inv]
  calc c * ((T ^ m)⁻¹ * (T ^ n)⁻¹) = (T ^ m)⁻¹ * (c * (T ^ n)⁻¹) := by ring
    _ ≤ (T ^ m)⁻¹ * 1 := by gcongr
    _ = (T ^ m)⁻¹ := mul_one _

theorem convex_measure_le_lem_2408 {T c : ℝ} (hT : 0 ≤ T) {m n : ℕ} (hc : c ≤ T ^ n) : c * T ^ m ≤ T ^ (n + m) := by
  rw [pow_add]; exact mul_le_mul_of_nonneg_right hc (by positivity)

theorem core_arithmetic_le_lem_1900 {T c : ℝ} (hT : 100 ≤ T) {n m : ℕ} (hc : c ≤ 100 ^ n) (hnm : n ≤ m) : c ≤ T ^ m :=
  (hc.trans (pow_le_pow_left₀ (by norm_num) hT n)).trans (pow_le_pow_right₀ (by linarith) hnm)

theorem core_arithmetic_le_lem_6080 {T β h_step_hyp_28944 : ℝ} {card k : ℕ} (hT : 100 ≤ T) (hβ : T ^ 1000 ≤ β) (hk : (k : ℝ) ≤ T ^ 61)
    (hcard : (card : ℝ) ≤ T) (h_le_hyp_10050 : 0 ≤ h_step_hyp_28944) (prop_fld_1744 : h_step_hyp_28944 ≤ (T ^ 900)⁻¹) :
    coreArithmeticDef_1628 (β * T ^ 2) T h_step_hyp_28944 (β * (T ^ 190)⁻¹) card k ≤ β ^ 2 * T ^ 30 ∧ 8 * card * h_step_hyp_28944 ≤ 1 / 2 := by
  have val_fld_2864 : 0 < T := by linarith
  have val_fld_5822 : 1 ≤ T := by linarith
  have h_le_hyp_2972 : 1 ≤ β := le_trans (one_le_pow₀ val_fld_5822) hβ
  have h_ne_zero_hyp_1696 : 0 < β := by linarith
  have hx0 : 0 ≤ 8 * (card : ℝ) * h_step_hyp_28944 := by positivity
  have h_le_hyp_6580 : 8 * (card : ℝ) * h_step_hyp_28944 ≤ 8 * (T ^ 899)⁻¹ := by
    calc 8 * (card : ℝ) * h_step_hyp_28944 ≤ 8 * T * (T ^ 900)⁻¹ := by gcongr
      _ = 8 * (T ^ 899)⁻¹ := by
        rw [show T ^ 900 = T * T ^ 899 by ring, mul_inv];      field_simp
  have h_dvd_hyp_98 : 8 * (T ^ 899)⁻¹ ≤ (T ^ 600)⁻¹ :=
    witt_subspace_le_of_log_exp_lem (m := 600) (n := 299) val_fld_2864 (core_arithmetic_le_lem_1900 (n := 1) hT (by norm_num) (by norm_num))
  have hx : 8 * (card : ℝ) * h_step_hyp_28944 ≤ (T ^ 600)⁻¹ := h_le_hyp_6580.trans h_dvd_hyp_98
  refine ⟨?_, ?_⟩
  · have hF := artin_galois_le_lem_336 hT hx0 hx
    have core_arithmetic_exists_lem_758 : (0 : ℝ) ≤ k := by positivity
    have core_arithmetic_eq_lem_1694 : (k : ℝ) ^ 2 ≤ T ^ 122 := by
      calc (k : ℝ) ^ 2 ≤ (T ^ 61) ^ 2 := by gcongr
        _ = T ^ 122 := by ring
    have h_step_hyp_11646 : (k : ℝ) ^ 2 * coreArithmeticDef_620 (8 * (card : ℝ) * h_step_hyp_28944) (3 * T ^ 2) ≤ 1 := by
      calc (k : ℝ) ^ 2 * coreArithmeticDef_620 (8 * (card : ℝ) * h_step_hyp_28944) (3 * T ^ 2) ≤ T ^ 122 * (T ^ 122)⁻¹ := by
            gcongr; exact Real.sqrt_nonneg _
        _ = 1 := mul_inv_cancel₀ (by positivity)
    have hb2 : 0 ≤ β ^ 2 := by positivity
    have t1 : 10 ^ 4 * (β * T ^ 2) ^ 2 * T ^ 4 * (1 + (k : ℝ) ^ 2 * coreArithmeticDef_620 (8 * (card : ℝ) * h_step_hyp_28944) (3 * T ^ 2)) ≤
        β ^ 2 * T ^ 29 := by
      have hc : (2 * 10 ^ 4 : ℝ) * T ^ 8 ≤ T ^ 29 :=
        convex_measure_le_lem_2408 (m := 8) (n := 21) val_fld_2864.le (core_arithmetic_le_lem_1900 (n := 3) hT (by norm_num) (by norm_num))
      calc 10 ^ 4 * (β * T ^ 2) ^ 2 * T ^ 4 * (1 + (k : ℝ) ^ 2 * coreArithmeticDef_620 (8 * (card : ℝ) * h_step_hyp_28944) (3 * T ^ 2))
          ≤ 10 ^ 4 * (β * T ^ 2) ^ 2 * T ^ 4 * 2 := by gcongr; linarith
        _ = β ^ 2 * ((2 * 10 ^ 4) * T ^ 8) := by ring
        _ ≤ β ^ 2 * T ^ 29 := by gcongr
    have h_step_hyp_61592 : 100 * (k : ℝ) ^ 2 * (β * (T ^ 190)⁻¹) * (β * T ^ 2) * T ≤ β ^ 2 * T ^ 29 := by
      have hc : 100 * T ^ 125 ≤ T ^ 190 := convex_measure_le_lem_2408 (m := 125) (n := 65) val_fld_2864.le (core_arithmetic_le_lem_1900 (n := 1) hT (by norm_num) (by norm_num))
      have hc' : 100 * T ^ 125 * (T ^ 190)⁻¹ ≤ 1 := by
        rw [← div_eq_mul_inv, div_le_one (by positivity)]; exact hc
      have h_step_hyp_53966 : (1 : ℝ) ≤ T ^ 29 := one_le_pow₀ val_fld_5822
      calc 100 * (k : ℝ) ^ 2 * (β * (T ^ 190)⁻¹) * (β * T ^ 2) * T
          = β ^ 2 * (100 * (k : ℝ) ^ 2 * T ^ 3 * (T ^ 190)⁻¹) := by ring
        _ ≤ β ^ 2 * (100 * T ^ 122 * T ^ 3 * (T ^ 190)⁻¹) := by gcongr
        _ = β ^ 2 * (100 * T ^ 125 * (T ^ 190)⁻¹) := by ring
        _ ≤ β ^ 2 * T ^ 29 := by gcongr; linarith
    have h_step_hyp_21554 : 300 * (k : ℝ) ^ 2 * β * T ^ 3 ≤ β ^ 2 * T ^ 29 := by
      have hc : 300 * T ^ 96 ≤ T ^ 98 := convex_measure_le_lem_2408 (m := 96) (n := 2) val_fld_2864.le (core_arithmetic_le_lem_1900 (n := 2) hT (by norm_num) (by norm_num))
      have h_le_hyp_15158 : T ^ 98 ≤ β := le_trans (pow_le_pow_right₀ val_fld_5822 (by norm_num)) hβ
      have norm_le_lem_26 : 300 * T ^ 125 ≤ β * T ^ 29 := by
        calc 300 * T ^ 125 = (300 * T ^ 96) * T ^ 29 := by ring
          _ ≤ β * T ^ 29 := by gcongr; linarith
      calc 300 * (k : ℝ) ^ 2 * β * T ^ 3 ≤ 300 * T ^ 122 * β * T ^ 3 := by gcongr
        _ = β * (300 * T ^ 125) := by ring
        _ ≤ β * (β * T ^ 29) := by gcongr
        _ = β ^ 2 * T ^ 29 := by ring
    have matrix_linear_le_lem_2088 : 10 * (β * T ^ 2) ^ 2 * T ≤ β ^ 2 * T ^ 29 := by
      have hc : (10 : ℝ) * T ^ 5 ≤ T ^ 29 := convex_measure_le_lem_2408 (m := 5) (n := 24) val_fld_2864.le (core_arithmetic_le_lem_1900 (n := 1) hT (by norm_num) (by norm_num))
      calc 10 * (β * T ^ 2) ^ 2 * T = β ^ 2 * (10 * T ^ 5) := by ring
        _ ≤ β ^ 2 * T ^ 29 := by gcongr
    have matrix_linear_lt_lem_352 : (1 : ℝ) ≤ β ^ 2 * T ^ 29 := by
      have : (1 : ℝ) ≤ β ^ 2 := one_le_pow₀ h_le_hyp_2972
      have h_step_hyp_53966 : (1 : ℝ) ≤ T ^ 29 := one_le_pow₀ val_fld_5822
      nlinarith
    have matrix_linear_eq_lem_12402 : 5 * (β ^ 2 * T ^ 29) ≤ β ^ 2 * T ^ 30 := by
      have hc : (5 : ℝ) * T ^ 29 ≤ T ^ 30 := convex_measure_le_lem_2408 (m := 29) (n := 1) val_fld_2864.le (by simp; linarith)
      calc 5 * (β ^ 2 * T ^ 29) = β ^ 2 * (5 * T ^ 29) := by ring
        _ ≤ β ^ 2 * T ^ 30 := by gcongr
    have key : coreArithmeticDef_1628 (β * T ^ 2) T h_step_hyp_28944 (β * (T ^ 190)⁻¹) card k =
        10 ^ 4 * (β * T ^ 2) ^ 2 * T ^ 4 * (1 + (k : ℝ) ^ 2 * coreArithmeticDef_620 (8 * (card : ℝ) * h_step_hyp_28944) (3 * T ^ 2)) +
        100 * (k : ℝ) ^ 2 * (β * (T ^ 190)⁻¹) * (β * T ^ 2) * T + 300 * (k : ℝ) ^ 2 * β * T ^ 3 +
        10 * (β * T ^ 2) ^ 2 * T + 1 := by
      unfold coreArithmeticDef_1628 coreArithmeticDef_1238; ring
    rw [key]; linarith
  · have h1 : (T ^ 600)⁻¹ ≤ 1 / 2 := by
      rw [inv_le_comm₀ (by positivity) (by norm_num)]
      exact core_arithmetic_le_lem_1900 (n := 1) hT (by norm_num) (by norm_num)
    linarith

theorem core_arithmetic_le_lem_1210 {T e τ AlgebraicNumbers CoreArithmeticNs3504 k q : ℝ} {c : ℕ} (hT : 100 ≤ T) (hc : 100000 ≤ c) (he0 : 0 < e)
    (he : e ≤ (T ^ c)⁻¹) (hτ : τ ≤ (e / T) ^ 4) (core_arithmetic_exists_lem_758 : 0 ≤ k) (hk : k ≤ T ^ 61) (polynomial_rings_eq_lem_1442 : 0 ≤ q) (hq : q ≤ T)
    (hQb : 0 < AlgebraicNumbers) (h_le_hyp_4876 : AlgebraicNumbers * T ^ c ≤ CoreArithmeticNs3504) : τ / 4 + (k + 2 + q) * AlgebraicNumbers / CoreArithmeticNs3504 ≤ (T ^ 900)⁻¹ := by
  have val_fld_2864 : 0 < T := by linarith
  have val_fld_5822 : 1 ≤ T := by linarith
  have h_mem_hyp_1064 : (T ^ c)⁻¹ ≤ (T ^ 1000)⁻¹ := inv_anti₀ (by positivity) (pow_le_pow_right₀ val_fld_5822 (by omega))
  have h_step_hyp_45072 : (T ^ c)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ val_fld_5822)
  have he1 : e ≤ 1 := he.trans h_step_hyp_45072
  have h_ideal_eq_hyp_18 : e / T ≤ e := div_le_self he0.le val_fld_5822
  have h_le_hyp_14606 : 0 ≤ e / T := by positivity
  have h_step_hyp_1286 : τ ≤ e := by
    calc τ ≤ (e / T) ^ 4 := hτ
      _ ≤ (e / T) ^ 1 := pow_le_pow_of_le_one h_le_hyp_14606 (h_ideal_eq_hyp_18.trans he1) (by norm_num)
      _ = e / T := pow_one _
      _ ≤ e := h_ideal_eq_hyp_18
  have hP : 0 < T ^ c := by positivity
  have val_fld_4070 : 0 < CoreArithmeticNs3504 := lt_of_lt_of_le (by positivity) h_le_hyp_4876
  have h2 : (k + 2 + q) * AlgebraicNumbers / CoreArithmeticNs3504 ≤ (k + 2 + q) * (T ^ c)⁻¹ := by
    rw [div_le_iff₀ val_fld_4070]
    calc (k + 2 + q) * AlgebraicNumbers = (k + 2 + q) * (T ^ c)⁻¹ * (AlgebraicNumbers * T ^ c) := by field_simp
      _ ≤ (k + 2 + q) * (T ^ c)⁻¹ * CoreArithmeticNs3504 := by gcongr
  have prop_fld_1940 : k + 2 + q ≤ 3 * T ^ 61 := by
    have : T ≤ T ^ 61 := by simpa using pow_le_pow_right₀ val_fld_5822 (by norm_num : 1 ≤ 61)
    linarith
  have h4 : 4 * T ^ 61 ≤ T ^ 100 := by
    have := convex_measure_le_lem_2408 (m := 61) (n := 39) val_fld_2864.le (core_arithmetic_le_lem_1900 (c := 4) (n := 1) hT (by norm_num) (by norm_num))
    simpa using this
  have h_step_hyp_54196 : (T ^ 1000)⁻¹ = (T ^ 900)⁻¹ * (T ^ 100)⁻¹ := by
    rw [← mul_inv, ← pow_add]
  have hfin : 4 * T ^ 61 * (T ^ 1000)⁻¹ ≤ (T ^ 900)⁻¹ := by
    rw [h_step_hyp_54196]
    calc 4 * T ^ 61 * ((T ^ 900)⁻¹ * (T ^ 100)⁻¹) = (T ^ 900)⁻¹ * (4 * T ^ 61 * (T ^ 100)⁻¹) := by ring
      _ ≤ (T ^ 900)⁻¹ * 1 := by
        gcongr
        rw [← div_eq_mul_inv, div_le_one (by positivity)]; exact h4
      _ = (T ^ 900)⁻¹ := mul_one _
  have h_le_hyp_1386 : 1 ≤ T ^ 61 := one_le_pow₀ val_fld_5822
  have hI : 0 ≤ (T ^ 1000)⁻¹ := by positivity
  calc τ / 4 + (k + 2 + q) * AlgebraicNumbers / CoreArithmeticNs3504 ≤ (T ^ 1000)⁻¹ + 3 * T ^ 61 * (T ^ 1000)⁻¹ := by
        have a1 : τ / 4 ≤ (T ^ 1000)⁻¹ := by linarith [h_step_hyp_1286.trans (he.trans h_mem_hyp_1064)]
        have a2 : (k + 2 + q) * (T ^ c)⁻¹ ≤ 3 * T ^ 61 * (T ^ 1000)⁻¹ := by
          gcongr
        linarith
    _ ≤ 4 * T ^ 61 * (T ^ 1000)⁻¹ := by nlinarith
    _ ≤ (T ^ 900)⁻¹ := hfin

end CoreArithmeticNs3166
end AnalyticZeroFree
