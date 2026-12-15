module
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section

noncomputable section

namespace ArtinDedekindLSeries.CutOutInWeight.CoreArithmeticNs872.CoreArithmeticNs3222

structure Base (T h Y h_step_hyp_47426 Θ η s c K : ℝ) (n : ℕ) : Prop where
  artin_galois_le_lem_1846 : 100 ≤ T
  prop_fld_662 : s = T ^ (1 / 100000 : ℝ)
  prop_fld_1688 : T ^ 100 ≤ h
  prop_fld_12 : h * T ≤ Y
  prop_fld_1494 : 100 ≤ h_step_hyp_47426
  prop_fld_430 : h_step_hyp_47426 ≤ Θ
  prop_fld_342 : Θ ^ 100 ≤ s
  cn : c * Real.log (h * T) ≤ n
  coreArithmeticDef_1150 : n * Real.log Y ≤ h_step_hyp_47426
  prop_fld_1388 : 4 * K ^ 2 + 100 ≤ c
  prop_fld_420 : 1 ≤ K
  prop_fld_2204 : 2 ≤ n
  val_fld_6058 : 0 < η
  prop_fld_1006 : η * h_step_hyp_47426 ^ 100 ≤ 1
  prop_fld_820 : T ^ (-(1 / 2 : ℝ)) ≤ η

namespace Base

variable {T h Y h_step_hyp_47426 Θ η s c K : ℝ} {n : ℕ} (b : Base T h Y h_step_hyp_47426 Θ η s c K n)
include b

theorem core_arithmetic_le_lem_58 : 0 < T := by linarith [b.artin_galois_le_lem_1846]

theorem core_arithmetic_le_lem_2842 : 1 ≤ h := by
  have := b.artin_galois_le_lem_1846
  have h1 : (1 : ℝ) ≤ T ^ 100 := one_le_pow₀ (by linarith)
  linarith [b.prop_fld_1688]

theorem log_le_lem_1484 : T ≤ h :=
  le_trans (le_self_pow₀ (by linarith [b.artin_galois_le_lem_1846]) (by norm_num)) b.prop_fld_1688

theorem log_exp_le_lem_138 : 1 ≤ Real.log T := by
  rw [Real.le_log_iff_exp_le b.core_arithmetic_le_lem_58]; linarith [Real.exp_one_lt_d9, b.artin_galois_le_lem_1846]

theorem log_le_lem_1470 : 0 < h * T := mul_pos (by linarith [b.core_arithmetic_le_lem_2842]) b.core_arithmetic_le_lem_58

theorem log_le_lem_1572 : Real.log T ≤ Real.log (h * T) :=
  Real.log_le_log b.core_arithmetic_le_lem_58 (by nlinarith [b.core_arithmetic_le_lem_2842, b.artin_galois_le_lem_1846])

theorem log_le_lem_208 : Real.log h ≤ Real.log (h * T) :=
  Real.log_le_log (by linarith [b.core_arithmetic_le_lem_2842]) (by nlinarith [b.core_arithmetic_le_lem_2842, b.artin_galois_le_lem_1846])

theorem log_le_lem_310 : Real.log (h * T) ≤ Real.log Y := Real.log_le_log b.log_le_lem_1470 b.prop_fld_12

theorem core_arithmetic_le_lem_890 : K ≤ c := by nlinarith [b.prop_fld_1388, b.prop_fld_420]

theorem log_le_lem_966 : 100 ≤ c := by nlinarith [b.prop_fld_1388]

theorem log_le_lem_342 : c * Real.log T ≤ n :=
  le_trans (mul_le_mul_of_nonneg_left b.log_le_lem_1572 (by linarith [b.log_le_lem_966])) b.cn

theorem inj_le_lem_42 : (n : ℝ) ≤ h_step_hyp_47426 := by
  have h1 : 1 ≤ Real.log Y := le_trans b.log_exp_le_lem_138 (b.log_le_lem_1572.trans b.log_le_lem_310)
  nlinarith [b.coreArithmeticDef_1150, mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg (α := ℝ) n)]

theorem log_le_lem_1412 : Real.log (h * T) ≤ n := by
  have h1 : 1 ≤ Real.log (h * T) := b.log_exp_le_lem_138.trans b.log_le_lem_1572
  nlinarith [b.cn, b.log_le_lem_966, mul_le_mul_of_nonneg_right b.log_le_lem_966 (by linarith : (0 : ℝ) ≤ Real.log (h * T))]

theorem core_arithmetic_le_lem_1066 : c ≤ h_step_hyp_47426 := by
  have h1 : 1 ≤ Real.log (h * T) := b.log_exp_le_lem_138.trans b.log_le_lem_1572
  nlinarith [b.cn, b.inj_le_lem_42, mul_le_mul_of_nonneg_left h1 (by linarith [b.log_le_lem_966] : (0 : ℝ) ≤ c)]

theorem log_le_lem_224 : 100 * Real.log T ≤ n := by
  nlinarith [b.log_le_lem_342, mul_le_mul_of_nonneg_right b.log_le_lem_966 (by linarith [b.log_exp_le_lem_138] : (0 : ℝ) ≤ Real.log T)]

theorem log_le_lem_616 : K * Real.log T ≤ n :=
  le_trans (mul_le_mul_of_nonneg_right b.core_arithmetic_le_lem_890 (by linarith [b.log_exp_le_lem_138])) b.log_le_lem_342

theorem log_le_lem_772 : Real.log T ≤ h_step_hyp_47426 := by nlinarith [b.log_le_lem_224, b.inj_le_lem_42, b.log_exp_le_lem_138]

theorem log_le_lem_906 : Real.log (h * T) ≤ h_step_hyp_47426 := b.log_le_lem_1412.trans b.inj_le_lem_42

theorem core_arithmetic_le_lem_686 : 100 ≤ Θ := le_trans b.prop_fld_1494 b.prop_fld_430

theorem core_arithmetic_le_lem_5556 {k : ℕ} (hk : k ≤ 100) : Θ ^ k ≤ s :=
  le_trans (pow_le_pow_right₀ (by linarith [b.core_arithmetic_le_lem_686]) hk) b.prop_fld_342

theorem core_arithmetic_le_lem_2346 : 100 ≤ s := le_trans b.core_arithmetic_le_lem_686 ((pow_one Θ).symm.le.trans (b.core_arithmetic_le_lem_5556 (by norm_num)))

theorem mvpoly_poly_submodule_eventually_lem (k : ℕ) : s ^ k = T ^ ((k : ℝ) * (1 / 100000)) := by
  rw [b.prop_fld_662, ← Real.rpow_natCast, ← Real.rpow_mul b.core_arithmetic_le_lem_58.le, mul_comm]

theorem core_arithmetic_le_lem_5860 {k : ℕ} (hk : 2 ≤ k) : 100 * s ≤ s ^ k := by
  have := b.core_arithmetic_le_lem_2346
  calc 100 * s ≤ s * s := by nlinarith
    _ = s ^ 2 := by ring
    _ ≤ s ^ k := pow_le_pow_right₀ (by linarith) hk

theorem core_arithmetic_le_lem_892 {k : ℕ} (hk : 1 ≤ k) : s ≤ s ^ k := le_self_pow₀ (by linarith [b.core_arithmetic_le_lem_2346]) (by omega)

theorem abs_eq_lem_6 : T = s ^ 100000 := by rw [b.mvpoly_poly_submodule_eventually_lem]; norm_num

theorem log_le_lem_1548 : s ≤ T := by rw [b.abs_eq_lem_6]; exact b.core_arithmetic_le_lem_892 (by norm_num)

theorem abelian_heights_le_lem_58 {a : ℝ} {m : ℕ} (ha : a * Real.log T ≤ m * Real.log 2) : T ^ a ≤ (2 : ℝ) ^ m := by
  rw [← Real.log_le_log_iff (Real.rpow_pos_of_pos b.core_arithmetic_le_lem_58 a) (by positivity), Real.log_rpow b.core_arithmetic_le_lem_58,
    Real.log_pow]
  exact ha

theorem log_le_lem_614 {k : ℕ} (hk : (k : ℝ) ≤ c) : T ^ k ≤ (2 : ℝ) ^ (2 * n) := by
  rw [← Real.rpow_natCast]
  refine b.abelian_heights_le_lem_58 ?_
  have hl : (0.69 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  push_cast
  nlinarith [b.log_le_lem_342, mul_le_mul_of_nonneg_right hk (by linarith [b.log_exp_le_lem_138] : (0 : ℝ) ≤ Real.log T),
    mul_le_mul_of_nonneg_left hl (by positivity : (0 : ℝ) ≤ 2 * n)]

end Base

namespace Base

variable {T h Y h_step_hyp_47426 Θ η s c K : ℝ} {n : ℕ} (b : Base T h Y h_step_hyp_47426 Θ η s c K n)
include b

theorem core_arithmetic_le_lem_522 : K ≤ Θ := b.core_arithmetic_le_lem_890.trans (b.core_arithmetic_le_lem_1066.trans b.prop_fld_430)

theorem sqrt_le_lem_194 : T ^ (-(1 / 2 : ℝ)) = (s ^ 50000)⁻¹ := by
  rw [Real.rpow_neg b.core_arithmetic_le_lem_58.le, b.mvpoly_poly_submodule_eventually_lem]; norm_num

theorem sqrt_le_lem_196 : (s ^ 25000)⁻¹ ≤ Real.sqrt η := by
  have h1 : ((s ^ 25000)⁻¹) ^ 2 ≤ η := by
    have := b.prop_fld_820
    rw [b.sqrt_le_lem_194] at this
    calc ((s ^ 25000)⁻¹) ^ 2 = (s ^ 50000)⁻¹ := by rw [inv_pow, ← pow_mul]
      _ ≤ η := this
  calc (s ^ 25000)⁻¹ = Real.sqrt (((s ^ 25000)⁻¹) ^ 2) := by
        rw [Real.sqrt_sq (by have := b.core_arithmetic_le_lem_2346; positivity)]
    _ ≤ Real.sqrt η := Real.sqrt_le_sqrt h1

theorem core_arithmetic_le_lem_5094 : η ≤ 1 := by
  have h1 : (1 : ℝ) ≤ h_step_hyp_47426 ^ 100 := one_le_pow₀ (by linarith [b.prop_fld_1494])
  nlinarith [b.prop_fld_1006, b.val_fld_6058]

theorem sqrt_le_lem_146 : η ≤ Real.sqrt η := by
  have h := b.core_arithmetic_le_lem_5094
  have h0 := b.val_fld_6058
  calc η = Real.sqrt η * Real.sqrt η := (Real.mul_self_sqrt h0.le).symm
    _ ≤ Real.sqrt η * 1 := by
        gcongr
        exact Real.sqrt_le_one.mpr h
    _ = Real.sqrt η := mul_one _

theorem sqrt_le_lem_70 {x : ℝ} (hx : x ≤ K * Θ ^ 2) : x * T ^ (-(1 / 2 : ℝ)) ≤ Real.sqrt η / 100 := by
  rw [b.sqrt_le_lem_194]
  have hs := b.core_arithmetic_le_lem_2346
  have hΘ := b.core_arithmetic_le_lem_686
  have hK := b.core_arithmetic_le_lem_522
  have h1 : 100 * (K * Θ ^ 2) ≤ s ^ 25000 := by
    calc 100 * (K * Θ ^ 2) ≤ Θ * (Θ * Θ ^ 2) := by
          have hK0 : 0 ≤ K := by linarith [b.prop_fld_420]
          have h2 : 0 ≤ Θ ^ 2 := sq_nonneg _
          nlinarith [mul_le_mul_of_nonneg_right hK h2, mul_nonneg hK0 h2]
      _ = Θ ^ 4 := by ring
      _ ≤ s := b.core_arithmetic_le_lem_5556 (by norm_num)
      _ ≤ s ^ 25000 := b.core_arithmetic_le_lem_892 (by norm_num)
  have hpos : 0 < s ^ 25000 := by positivity
  have e : (s ^ 50000)⁻¹ = (s ^ 25000)⁻¹ * (s ^ 25000)⁻¹ := by
    rw [← mul_inv, ← pow_add]
  rw [e]
  have hsq := b.sqrt_le_lem_196
  have hinv : 0 ≤ (s ^ 25000)⁻¹ := by positivity
  by_cases hx0 : x ≤ 0
  · have : x * ((s ^ 25000)⁻¹ * (s ^ 25000)⁻¹) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hx0 (by positivity)
    have : 0 ≤ Real.sqrt η := Real.sqrt_nonneg _
    linarith
  push_neg at hx0
  have h2 : x * (s ^ 25000)⁻¹ ≤ 1 / 100 := by
    rw [← div_eq_mul_inv, div_le_iff₀ hpos]; linarith
  calc x * ((s ^ 25000)⁻¹ * (s ^ 25000)⁻¹) = (x * (s ^ 25000)⁻¹) * (s ^ 25000)⁻¹ := by ring
    _ ≤ (1 / 100) * Real.sqrt η := by gcongr
    _ = Real.sqrt η / 100 := by ring

theorem sqrt_le_lem_202 : K * η * h_step_hyp_47426 ≤ Real.sqrt η / 100 := by
  have h0 := b.val_fld_6058
  have h_mem_hyp_3464 := b.prop_fld_1494
  have hK : K ≤ h_step_hyp_47426 := b.core_arithmetic_le_lem_890.trans b.core_arithmetic_le_lem_1066
  have hq : Real.sqrt η * h_step_hyp_47426 ^ 50 ≤ 1 := by
    have h1 : (Real.sqrt η * h_step_hyp_47426 ^ 50) ^ 2 ≤ 1 := by
      rw [mul_pow, Real.sq_sqrt h0.le, ← pow_mul]; exact b.prop_fld_1006
    nlinarith [sq_nonneg (Real.sqrt η * h_step_hyp_47426 ^ 50 - 1), Real.sqrt_nonneg η, pow_pos (by linarith : (0:ℝ) < h_step_hyp_47426) 50]
  have h3 : 100 * K * h_step_hyp_47426 ≤ h_step_hyp_47426 ^ 50 := by
    calc 100 * K * h_step_hyp_47426 ≤ h_step_hyp_47426 * h_step_hyp_47426 * h_step_hyp_47426 := by
          have hK0 : 0 ≤ K := by linarith [b.prop_fld_420]
          nlinarith [mul_le_mul h_mem_hyp_3464 hK (by linarith) (by linarith)]
      _ = h_step_hyp_47426 ^ 3 := by ring
      _ ≤ h_step_hyp_47426 ^ 50 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have hsq : 0 ≤ Real.sqrt η := Real.sqrt_nonneg _
  have e : η = Real.sqrt η * Real.sqrt η := (Real.mul_self_sqrt h0.le).symm
  have h4 : 100 * K * h_step_hyp_47426 * Real.sqrt η ≤ 1 := by nlinarith
  calc K * η * h_step_hyp_47426 = (100 * K * h_step_hyp_47426 * Real.sqrt η) * Real.sqrt η / 100 := by linear_combination (K * h_step_hyp_47426) * e
    _ ≤ 1 * Real.sqrt η / 100 := by gcongr
    _ = Real.sqrt η / 100 := by ring

theorem sqrt_le_lem_48 {core_arithmetic_eq_lem_2660 e : ℝ} (h_eq_hyp_32 : Θ ^ 100 * core_arithmetic_eq_lem_2660 ≤ η) (he : e ≤ core_arithmetic_eq_lem_2660) (he0 : 0 ≤ e) : K * e ≤ Real.sqrt η / 100 := by
  have hK := b.core_arithmetic_le_lem_522
  have hΘ := b.core_arithmetic_le_lem_686
  have h1 : 100 * K ≤ Θ ^ 100 := by
    calc 100 * K ≤ Θ * Θ := by nlinarith [b.prop_fld_420]
      _ = Θ ^ 2 := by ring
      _ ≤ Θ ^ 100 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have h2 : 100 * K * e ≤ η := by
    calc 100 * K * e ≤ Θ ^ 100 * core_arithmetic_eq_lem_2660 := mul_le_mul h1 he he0 (by positivity)
      _ ≤ η := h_eq_hyp_32
  linarith [b.sqrt_le_lem_146]

theorem core_arithmetic_le_lem_3866 : T⁻¹ ≤ T ^ (-(1 / 2 : ℝ)) := by
  rw [← Real.rpow_neg_one]
  exact Real.rpow_le_rpow_of_exponent_le (by linarith [b.artin_galois_le_lem_1846]) (by norm_num)

end Base

end ArtinDedekindLSeries.CutOutInWeight.CoreArithmeticNs872.CoreArithmeticNs3222
