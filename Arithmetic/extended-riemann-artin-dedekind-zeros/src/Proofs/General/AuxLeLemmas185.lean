module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Sqrt

@[expose] public section

noncomputable section

namespace aux_sym_10207.AuxNs1824.AuxNs2463

theorem aux_le_lem_2874 {N r r' H ε e κ : ℝ} {K : ℕ} (hN : 1 ≤ N) (hr : 1 ≤ r) (hr' : 1 ≤ r')
    (hH : 0 ≤ H) (hε : 0 < ε) (aux_sym_3785 : ε ≤ 1) (he : 0 < e) (h_step_41769 : e ≤ (ε / (40 * N * r * r')) ^ 4)
    (hκ : 0 ≤ κ)
    (hK1 : 152 * (N * (H + 1) * r * r' / e) ^ (152 : ℝ) * ((K + 1) * κ ^ (1 / 4 : ℝ)) ≤ 1)
    (hK2 : 152 * (N * (H + 1) * r * r' / e) ^ (152 : ℝ) ≤ K) :
    e + 2 * κ ≤ 1 ∧
    2 * N * r * r' + ε / 2 + 2 * κ * N * (8 * N * r * r' / e) ≤ 8 * N * r * r' / e * e ∧
    2 * N * (κ + r * (5 * √r' * (e + 2 * κ) ^ (1 / 4 : ℝ))) + 2 * κ * N * (8 * N * r * r' / e) ≤
      ε / 2 ∧
    8 * N * r * r' / e * (N * H) + N * (H + r * r) + N * (r * r) < K * (ε / 2) := by
  have aux_sym_6804 : 0 ≤ N := by linarith
  have hr0 : 0 ≤ r := by linarith
  have h_step_23892 : 0 ≤ r' := by linarith
  have aux_sym_3331 : N ≤ N * r := le_mul_of_one_le_right aux_sym_6804 hr
  have h_step_5428 : N * r ≤ N * r * r' := le_mul_of_one_le_right (by linarith) hr'
  have h_step_16770 : r ≤ N * r := le_mul_of_one_le_left hr0 hN
  have hM1 : 1 ≤ N * r * r' := by linarith
  have hG : N * r * r' ≤ N * (H + 1) * r * r' := by
    rw [show N * (H + 1) * r * r' = N * r * r' * (H + 1) by ring]
    exact le_mul_of_one_le_right (by linarith) (by linarith)
  have h_step_3066 : N * (H + 1) ≤ N * (H + 1) * r * r' := by
    rw [show N * (H + 1) * r * r' = N * (H + 1) * (r * r') by ring]
    exact le_mul_of_one_le_right (mul_nonneg aux_sym_6804 (by linarith)) (one_le_mul_of_one_le_of_one_le hr hr')
  have hden : (0 : ℝ) < 40 * N * r * r' := by linarith
  have aux_sym_9449 : 0 < ε / (40 * N * r * r') := div_pos hε hden
  have h_step_15519 : ε / (40 * N * r * r') ≤ ε / 40 :=
    div_le_div_of_nonneg_left hε.le (by norm_num) (by linarith)
  have aux_sym_799 : ε / (40 * N * r * r') ≤ 1 := by linarith
  have aux_sym_4785 : (ε / (40 * N * r * r')) ^ 4 ≤ ε / (40 * N * r * r') :=
    pow_le_of_le_one aux_sym_9449.le aux_sym_799 (by norm_num)
  have h_step_27984 : 40 * e ≤ ε := by linarith
  have he1 : e ≤ 1 / 40 := by linarith
  obtain ⟨X, h_step_47152⟩ : ∃ X, X = N * (H + 1) * r * r' / e := ⟨_, rfl⟩
  rw [← h_step_47152] at hK1 hK2
  have hXe : X * e = N * (H + 1) * r * r' := by
    rw [h_step_47152]
    exact div_mul_cancel₀ _ he.ne'
  have hGX : N * (H + 1) * r * r' ≤ X := by
    rw [h_step_47152, le_div_iff₀ he]
    nlinarith
  have hX1 : 1 ≤ X := by linarith
  have h_step_54353 : 0 < X := by linarith
  have hX2 : X ^ 2 ≤ X ^ 4 := pow_le_pow_right₀ hX1 (by norm_num)
  have h_step_31342 : X ^ 3 ≤ X ^ 4 := pow_le_pow_right₀ hX1 (by norm_num)
  have h_step_21443 : X ^ 2 ≤ X ^ 3 := pow_le_pow_right₀ hX1 (by norm_num)
  have h_step_670 : X ^ 1 ≤ X ^ 3 := pow_le_pow_right₀ hX1 (by norm_num)
  have h_step_37558 : X ^ 1 ≤ X ^ 2 := pow_le_pow_right₀ hX1 (by norm_num)
  have h_step_15949 : 1 ≤ X ^ 4 := one_le_pow₀ hX1
  have h_step_24747 : 1 ≤ X ^ 3 := one_le_pow₀ hX1
  have hXC : X ^ 4 ≤ X ^ (152 : ℝ) := by
    have h := Real.rpow_le_rpow_of_exponent_le hX1 (show (4 : ℝ) ≤ 152 by norm_num)
    rwa [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at h
  obtain ⟨q, h_step_4024⟩ : ∃ q, q = κ ^ (1 / 4 : ℝ) := ⟨_, rfl⟩
  rw [← h_step_4024] at hK1
  have aux_sym_2439 : 0 ≤ q := h_step_4024 ▸ Real.rpow_nonneg hκ _
  have h_step_8464 : κ = q ^ 4 := by
    rw [h_step_4024, ← Real.rpow_natCast, ← Real.rpow_mul hκ]
    norm_num
  have hK0 : (0 : ℝ) ≤ K := Nat.cast_nonneg K
  have h_step_26473 : 152 * X ^ 4 * q ≤ 1 := by
    have h1 : q ≤ (K + 1) * q := le_mul_of_one_le_left aux_sym_2439 (by linarith)
    have h2 : 152 * X ^ 4 ≤ 152 * X ^ (152 : ℝ) := by linarith
    calc 152 * X ^ 4 * q ≤ 152 * X ^ (152 : ℝ) * ((K + 1) * q) :=
          mul_le_mul h2 h1 aux_sym_2439 (by linarith)
      _ ≤ 1 := hK1
  have aux_sym_1386 : q ≤ 1 / 152 := by nlinarith [mul_le_mul_of_nonneg_right h_step_15949 aux_sym_2439]
  have h_step_25404 : κ ≤ q := by
    rw [h_step_8464]
    exact pow_le_of_le_one aux_sym_2439 (by linarith) (by norm_num)
  have hKX : 152 * X ^ 4 ≤ K := by linarith
  have ha0 : 0 ≤ 8 * N * r * r' / e := div_nonneg (by linarith) he.le
  have hae : 8 * N * r * r' / e * e = 8 * N * r * r' := div_mul_cancel₀ _ he.ne'
  have h_step_51493 : 8 * N * r * r' / e ≤ 8 * X := by
    rw [h_step_47152, div_le_iff₀ he,
      show 8 * (N * (H + 1) * r * r' / e) * e = 8 * (N * (H + 1) * r * r') by
        rw [mul_assoc, div_mul_cancel₀ _ he.ne']]
    linarith
  have hNX : N ≤ X := by linarith
  have h_step_39776 : N * H ≤ X := by linarith
  have aux_sym_8470 : N * r * r' ≤ X := by linarith
  have hrX : r ≤ X := by linarith
  have h_step_6803 : N * r ≤ X := by linarith
  have h_step_28925 : 40 ≤ ε * X := by
    have h := mul_le_mul_of_nonneg_right h_step_27984 h_step_54353.le
    linarith
  have h_step_44580 : κ * N * (8 * N * r * r' / e) ≤ q * X * (8 * X) :=
    mul_le_mul (mul_le_mul h_step_25404 hNX aux_sym_6804 aux_sym_2439) h_step_51493 ha0 (mul_nonneg aux_sym_2439 h_step_54353.le)
  have h_step_28240 := mul_le_mul_of_nonneg_right hX2 aux_sym_2439
  have h_step_49128 := mul_le_mul_of_nonneg_right h_step_31342 aux_sym_2439
  have hsq : √r' ≤ r' := by
    have h := Real.sqrt_le_sqrt (show r' ≤ r' ^ 2 by nlinarith)
    rwa [Real.sqrt_sq h_step_23892] at h
  have h_step_27875 : 0 ≤ √r' := Real.sqrt_nonneg _
  obtain ⟨t, h_step_40009⟩ : ∃ t, t = ε / (40 * N * r * r') := ⟨_, rfl⟩
  rw [← h_step_40009] at aux_sym_9449 aux_sym_4785 h_step_41769
  have h_step_14942 : N * r * r' * t * 40 = ε := by
    rw [h_step_40009, show N * r * r' * (ε / (40 * N * r * r')) * 40 =
      ε / (40 * N * r * r') * (40 * N * r * r') by ring]
    exact div_mul_cancel₀ ε hden.ne'
  have h4 : e + 2 * κ ≤ (t + 2 * q) ^ 4 := by
    have aux_sym_4200 : (t + 2 * q) ^ 4 =
        t ^ 4 + 16 * q ^ 4 + (8 * (t ^ 3 * q) + 24 * (t ^ 2 * q ^ 2) + 32 * (t * q ^ 3)) := by ring
    have h3 := mul_nonneg (pow_nonneg aux_sym_9449.le 3) aux_sym_2439
    have h2 := mul_nonneg (pow_nonneg aux_sym_9449.le 2) (pow_nonneg aux_sym_2439 2)
    have h1 := mul_nonneg aux_sym_9449.le (pow_nonneg aux_sym_2439 3)
    have h0 := pow_nonneg aux_sym_2439 4
    rw [aux_sym_4200, h_step_8464]
    linarith
  have hw : (e + 2 * κ) ^ (1 / 4 : ℝ) ≤ t + 2 * q := by
    have h_step_24143 : (1 / 4 : ℝ) = ((4 : ℕ) : ℝ)⁻¹ := by norm_num
    calc (e + 2 * κ) ^ (1 / 4 : ℝ) ≤ ((t + 2 * q) ^ 4) ^ (1 / 4 : ℝ) :=
          Real.rpow_le_rpow (by linarith) h4 (by norm_num)
      _ = t + 2 * q := by
          rw [h_step_24143]
          exact Real.pow_rpow_inv_natCast (by linarith) (by norm_num)
  have hA1 : N * r * √r' * (e + 2 * κ) ^ (1 / 4 : ℝ) ≤ N * r * √r' * (t + 2 * q) :=
    mul_le_mul_of_nonneg_left hw (mul_nonneg (mul_nonneg aux_sym_6804 hr0) h_step_27875)
  have hA2 : N * r * √r' ≤ N * r * r' := mul_le_mul_of_nonneg_left hsq (mul_nonneg aux_sym_6804 hr0)
  have aux_sym_5044 : N * r * √r' * t ≤ N * r * r' * t := mul_le_mul_of_nonneg_right hA2 aux_sym_9449.le
  have aux_sym_9466 : N * r * √r' * q ≤ X * q := mul_le_mul_of_nonneg_right (hA2.trans aux_sym_8470) aux_sym_2439
  have aux_sym_1810 : N * κ ≤ X * q := mul_le_mul hNX h_step_25404 hκ h_step_54353.le
  have h_step_55556 : (22 * X * q + 16 * X ^ 2 * q) * X ≤ 38 * (X ^ 4 * q) := by linarith
  have h_step_15758 : 22 * X * q + 16 * X ^ 2 * q ≤ ε / 4 := by
    have h : (22 * X * q + 16 * X ^ 2 * q) * X ≤ ε / 4 * X := by linarith
    exact le_of_mul_le_mul_right h h_step_54353
  have hB1 : 8 * N * r * r' / e * (N * H) ≤ 8 * X * X :=
    mul_le_mul h_step_51493 h_step_39776 (mul_nonneg aux_sym_6804 hH) (by linarith)
  have aux_sym_4104 : N * (r * r) ≤ X * X := by
    rw [show N * (r * r) = N * r * r by ring]
    exact mul_le_mul h_step_6803 hrX hr0 h_step_54353.le
  have aux_sym_8842 := mul_le_mul_of_nonneg_left h_step_28925 (pow_nonneg h_step_54353.le 3)
  have aux_sym_5852 := mul_le_mul_of_nonneg_right hKX hε.le
  refine ⟨by linarith, ?_, by linarith, by linarith⟩
  rw [hae]
  linarith

end aux_sym_10207.AuxNs1824.AuxNs2463

