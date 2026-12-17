module
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section

noncomputable section

namespace aux_sym_10207.AuxNs200.AuxNs1625.AuxNs5500

structure Base (T h Y h_step_41925 Θ η s c K : ℝ) (n : ℕ) : Prop where
  aux_sym_5686 : 100 ≤ T
  fld_894 : s = T ^ (1 / 100000 : ℝ)
  fld_2143 : T ^ 100 ≤ h
  fld_19 : h * T ≤ Y
  fld_1884 : 100 ≤ h_step_41925
  fld_583 : h_step_41925 ≤ Θ
  fld_443 : Θ ^ 100 ≤ s
  cn : c * Real.log (h * T) ≤ n
  aux_sym_4386 : n * Real.log Y ≤ h_step_41925
  fld_1772 : 4 * K ^ 2 + 100 ≤ c
  fld_568 : 1 ≤ K
  fld_2754 : 2 ≤ n
  fld_2681 : 0 < η
  fld_1293 : η * h_step_41925 ^ 100 ≤ 1
  fld_1083 : T ^ (-(1 / 2 : ℝ)) ≤ η

namespace Base

variable {T h Y h_step_41925 Θ η s c K : ℝ} {n : ℕ} (b : Base T h Y h_step_41925 Θ η s c K n)
include b

theorem aux_lt_lem_14 : 0 < T := by linarith [b.aux_sym_5686]

theorem aux_le_lem_4314 : 1 ≤ h := by
  have := b.aux_sym_5686
  have h1 : (1 : ℝ) ≤ T ^ 100 := one_le_pow₀ (by linarith)
  linarith [b.fld_2143]

theorem aux_le_lem_9575 : T ≤ h :=
  le_trans (le_self_pow₀ (by linarith [b.aux_sym_5686]) (by norm_num)) b.fld_2143

theorem log_le_lem_547 : 1 ≤ Real.log T := by
  rw [Real.le_log_iff_exp_le b.aux_lt_lem_14]; linarith [Real.exp_one_lt_d9, b.aux_sym_5686]

theorem aux_lt_lem_1193 : 0 < h * T := mul_pos (by linarith [b.aux_le_lem_4314]) b.aux_lt_lem_14

theorem aux_sym_10458 : Real.log T ≤ Real.log (h * T) :=
  Real.log_le_log b.aux_lt_lem_14 (by nlinarith [b.aux_le_lem_4314, b.aux_sym_5686])

theorem aux_sym_1510 : Real.log h ≤ Real.log (h * T) :=
  Real.log_le_log (by linarith [b.aux_le_lem_4314]) (by nlinarith [b.aux_le_lem_4314, b.aux_sym_5686])

theorem log_le_lem_156 : Real.log (h * T) ≤ Real.log Y := Real.log_le_log b.aux_lt_lem_1193 b.fld_19

theorem aux_le_lem_1258 : K ≤ c := by nlinarith [b.fld_1772, b.fld_568]

theorem aux_le_lem_6168 : 100 ≤ c := by nlinarith [b.fld_1772]

theorem log_le_lem_174 : c * Real.log T ≤ n :=
  le_trans (mul_le_mul_of_nonneg_left b.aux_sym_10458 (by linarith [b.aux_le_lem_6168])) b.cn

theorem aux_sym_9024 : (n : ℝ) ≤ h_step_41925 := by
  have h1 : 1 ≤ Real.log Y := le_trans b.log_le_lem_547 (b.aux_sym_10458.trans b.log_le_lem_156)
  nlinarith [b.aux_sym_4386, mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg (α := ℝ) n)]

theorem log_le_lem_760 : Real.log (h * T) ≤ n := by
  have h1 : 1 ≤ Real.log (h * T) := b.log_le_lem_547.trans b.aux_sym_10458
  nlinarith [b.cn, b.aux_le_lem_6168, mul_le_mul_of_nonneg_right b.aux_le_lem_6168 (by linarith : (0 : ℝ) ≤ Real.log (h * T))]

theorem aux_sym_1813 : c ≤ h_step_41925 := by
  have h1 : 1 ≤ Real.log (h * T) := b.log_le_lem_547.trans b.aux_sym_10458
  nlinarith [b.cn, b.aux_sym_9024, mul_le_mul_of_nonneg_left h1 (by linarith [b.aux_le_lem_6168] : (0 : ℝ) ≤ c)]

theorem log_le_lem_113 : 100 * Real.log T ≤ n := by
  nlinarith [b.log_le_lem_174, mul_le_mul_of_nonneg_right b.aux_le_lem_6168 (by linarith [b.log_le_lem_547] : (0 : ℝ) ≤ Real.log T)]

theorem log_le_lem_306 : K * Real.log T ≤ n :=
  le_trans (mul_le_mul_of_nonneg_right b.aux_le_lem_1258 (by linarith [b.log_le_lem_547])) b.log_le_lem_174

theorem log_le_lem_407 : Real.log T ≤ h_step_41925 := by nlinarith [b.log_le_lem_113, b.aux_sym_9024, b.log_le_lem_547]

theorem log_le_lem_474 : Real.log (h * T) ≤ h_step_41925 := b.log_le_lem_760.trans b.aux_sym_9024

theorem aux_sym_1209 : 100 ≤ Θ := le_trans b.fld_1884 b.fld_583

theorem aux_le_lem_8722 {k : ℕ} (hk : k ≤ 100) : Θ ^ k ≤ s :=
  le_trans (pow_le_pow_right₀ (by linarith [b.aux_sym_1209]) hk) b.fld_443

theorem aux_le_lem_3544 : 100 ≤ s := le_trans b.aux_sym_1209 ((pow_one Θ).symm.le.trans (b.aux_le_lem_8722 (by norm_num)))

theorem aux_lem_6498 (k : ℕ) : s ^ k = T ^ ((k : ℝ) * (1 / 100000)) := by
  rw [b.fld_894, ← Real.rpow_natCast, ← Real.rpow_mul b.aux_lt_lem_14.le, mul_comm]

theorem aux_le_lem_9228 {k : ℕ} (hk : 2 ≤ k) : 100 * s ≤ s ^ k := by
  have := b.aux_le_lem_3544
  calc 100 * s ≤ s * s := by nlinarith
    _ = s ^ 2 := by ring
    _ ≤ s ^ k := pow_le_pow_right₀ (by linarith) hk

theorem aux_le_lem_1259 {k : ℕ} (hk : 1 ≤ k) : s ≤ s ^ k := le_self_pow₀ (by linarith [b.aux_le_lem_3544]) (by omega)

theorem aux_lem_167 : T = s ^ 100000 := by rw [b.aux_lem_6498]; norm_num

theorem aux_le_lem_9971 : s ≤ T := by rw [b.aux_lem_167]; exact b.aux_le_lem_1259 (by norm_num)

theorem aux_le_lem_523 {a : ℝ} {m : ℕ} (ha : a * Real.log T ≤ m * Real.log 2) : T ^ a ≤ (2 : ℝ) ^ m := by
  rw [← Real.log_le_log_iff (Real.rpow_pos_of_pos b.aux_lt_lem_14 a) (by positivity), Real.log_rpow b.aux_lt_lem_14,
    Real.log_pow]
  exact ha

theorem aux_le_lem_3940 {k : ℕ} (hk : (k : ℝ) ≤ c) : T ^ k ≤ (2 : ℝ) ^ (2 * n) := by
  rw [← Real.rpow_natCast]
  refine b.aux_le_lem_523 ?_
  have hl : (0.69 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  push_cast
  nlinarith [b.log_le_lem_174, mul_le_mul_of_nonneg_right hk (by linarith [b.log_le_lem_547] : (0 : ℝ) ≤ Real.log T),
    mul_le_mul_of_nonneg_left hl (by positivity : (0 : ℝ) ≤ 2 * n)]

end Base

namespace Base

variable {T h Y h_step_41925 Θ η s c K : ℝ} {n : ℕ} (b : Base T h Y h_step_41925 Θ η s c K n)
include b

theorem aux_le_lem_687 : K ≤ Θ := b.aux_le_lem_1258.trans (b.aux_sym_1813.trans b.fld_583)

theorem aux_eq_lem_14551 : T ^ (-(1 / 2 : ℝ)) = (s ^ 50000)⁻¹ := by
  rw [Real.rpow_neg b.aux_lt_lem_14.le, b.aux_lem_6498]; norm_num

theorem sqrt_le_lem_93 : (s ^ 25000)⁻¹ ≤ Real.sqrt η := by
  have h1 : ((s ^ 25000)⁻¹) ^ 2 ≤ η := by
    have := b.fld_1083
    rw [b.aux_eq_lem_14551] at this
    calc ((s ^ 25000)⁻¹) ^ 2 = (s ^ 50000)⁻¹ := by rw [inv_pow, ← pow_mul]
      _ ≤ η := this
  calc (s ^ 25000)⁻¹ = Real.sqrt (((s ^ 25000)⁻¹) ^ 2) := by
        rw [Real.sqrt_sq (by have := b.aux_le_lem_3544; positivity)]
    _ ≤ Real.sqrt η := Real.sqrt_le_sqrt h1

theorem aux_le_lem_7876 : η ≤ 1 := by
  have h1 : (1 : ℝ) ≤ h_step_41925 ^ 100 := one_le_pow₀ (by linarith [b.fld_1884])
  nlinarith [b.fld_1293, b.fld_2681]

theorem sqrt_le_lem_68 : η ≤ Real.sqrt η := by
  have h := b.aux_le_lem_7876
  have h0 := b.fld_2681
  calc η = Real.sqrt η * Real.sqrt η := (Real.mul_self_sqrt h0.le).symm
    _ ≤ Real.sqrt η * 1 := by
        gcongr
        exact Real.sqrt_le_one.mpr h
    _ = Real.sqrt η := mul_one _

theorem sqrt_le_lem_37 {x : ℝ} (hx : x ≤ K * Θ ^ 2) : x * T ^ (-(1 / 2 : ℝ)) ≤ Real.sqrt η / 100 := by
  rw [b.aux_eq_lem_14551]
  have hs := b.aux_le_lem_3544
  have hΘ := b.aux_sym_1209
  have hK := b.aux_le_lem_687
  have h1 : 100 * (K * Θ ^ 2) ≤ s ^ 25000 := by
    calc 100 * (K * Θ ^ 2) ≤ Θ * (Θ * Θ ^ 2) := by
          have hK0 : 0 ≤ K := by linarith [b.fld_568]
          have h2 : 0 ≤ Θ ^ 2 := sq_nonneg _
          nlinarith [mul_le_mul_of_nonneg_right hK h2, mul_nonneg hK0 h2]
      _ = Θ ^ 4 := by ring
      _ ≤ s := b.aux_le_lem_8722 (by norm_num)
      _ ≤ s ^ 25000 := b.aux_le_lem_1259 (by norm_num)
  have hpos : 0 < s ^ 25000 := by positivity
  have e : (s ^ 50000)⁻¹ = (s ^ 25000)⁻¹ * (s ^ 25000)⁻¹ := by
    rw [← mul_inv, ← pow_add]
  rw [e]
  have hsq := b.sqrt_le_lem_93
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

theorem sqrt_le_lem_95 : K * η * h_step_41925 ≤ Real.sqrt η / 100 := by
  have h0 := b.fld_2681
  have h_step_44881 := b.fld_1884
  have hK : K ≤ h_step_41925 := b.aux_le_lem_1258.trans b.aux_sym_1813
  have hq : Real.sqrt η * h_step_41925 ^ 50 ≤ 1 := by
    have h1 : (Real.sqrt η * h_step_41925 ^ 50) ^ 2 ≤ 1 := by
      rw [mul_pow, Real.sq_sqrt h0.le, ← pow_mul]; exact b.fld_1293
    nlinarith [sq_nonneg (Real.sqrt η * h_step_41925 ^ 50 - 1), Real.sqrt_nonneg η, pow_pos (by linarith : (0:ℝ) < h_step_41925) 50]
  have h3 : 100 * K * h_step_41925 ≤ h_step_41925 ^ 50 := by
    calc 100 * K * h_step_41925 ≤ h_step_41925 * h_step_41925 * h_step_41925 := by
          have hK0 : 0 ≤ K := by linarith [b.fld_568]
          nlinarith [mul_le_mul h_step_44881 hK (by linarith) (by linarith)]
      _ = h_step_41925 ^ 3 := by ring
      _ ≤ h_step_41925 ^ 50 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have hsq : 0 ≤ Real.sqrt η := Real.sqrt_nonneg _
  have e : η = Real.sqrt η * Real.sqrt η := (Real.mul_self_sqrt h0.le).symm
  have h4 : 100 * K * h_step_41925 * Real.sqrt η ≤ 1 := by nlinarith
  calc K * η * h_step_41925 = (100 * K * h_step_41925 * Real.sqrt η) * Real.sqrt η / 100 := by linear_combination (K * h_step_41925) * e
    _ ≤ 1 * Real.sqrt η / 100 := by gcongr
    _ = Real.sqrt η / 100 := by ring

theorem sqrt_le_lem_25 {aux_sym_1340 e : ℝ} (h_step_256 : Θ ^ 100 * aux_sym_1340 ≤ η) (he : e ≤ aux_sym_1340) (he0 : 0 ≤ e) : K * e ≤ Real.sqrt η / 100 := by
  have hK := b.aux_le_lem_687
  have hΘ := b.aux_sym_1209
  have h1 : 100 * K ≤ Θ ^ 100 := by
    calc 100 * K ≤ Θ * Θ := by nlinarith [b.fld_568]
      _ = Θ ^ 2 := by ring
      _ ≤ Θ ^ 100 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have h2 : 100 * K * e ≤ η := by
    calc 100 * K * e ≤ Θ ^ 100 * aux_sym_1340 := mul_le_mul h1 he he0 (by positivity)
      _ ≤ η := h_step_256
  linarith [b.sqrt_le_lem_68]

theorem aux_le_lem_5910 : T⁻¹ ≤ T ^ (-(1 / 2 : ℝ)) := by
  rw [← Real.rpow_neg_one]
  exact Real.rpow_le_rpow_of_exponent_le (by linarith [b.aux_sym_5686]) (by norm_num)

end Base

end aux_sym_10207.AuxNs200.AuxNs1625.AuxNs5500
