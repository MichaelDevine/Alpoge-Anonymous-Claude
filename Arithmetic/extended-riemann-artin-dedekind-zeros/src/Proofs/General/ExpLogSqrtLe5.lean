module

public import Proofs.Galois.GaloisNumberFieldRingHomLt2

@[expose] public section

noncomputable section

namespace aux_sym_10207

theorem log_le_of_exp_lem_31 {θ Z : ℝ} {m : ℕ} (aux_sym_5944 : 0 ≤ Z) (h_step_54337 : 0 ≤ θ)
    (hθ : θ ≤ Real.exp (Z ^ m)) : Real.log (1 + θ) ≤ 1 + Z ^ m := by
  have he : 1 ≤ Real.exp (Z ^ m) := Real.one_le_exp (pow_nonneg aux_sym_5944 m)
  have h2 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num); linarith
  calc Real.log (1 + θ) ≤ Real.log (2 * Real.exp (Z ^ m)) :=
        Real.log_le_log (by linarith) (by linarith)
    _ = Real.log 2 + Z ^ m := by rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp]
    _ ≤ 1 + Z ^ m := by linarith

theorem log_sqrt_le_lem_21 {h : ℝ} (hh : 1 ≤ h) : Real.log h ^ 2 ≤ 16 * Real.sqrt h := by
  have h0 : 0 ≤ h := by linarith
  set r := Real.sqrt (Real.sqrt h) with hr
  have hr0 : 0 < r := Real.sqrt_pos.2 (Real.sqrt_pos.2 (by linarith))
  have aux_sym_4352 : r ^ 2 = Real.sqrt h := Real.sq_sqrt (Real.sqrt_nonneg h)
  have h_step_45546 : r ^ 4 = h := by
    rw [show r ^ 4 = (r ^ 2) ^ 2 by ring, aux_sym_4352, Real.sq_sqrt h0]
  have aux_sym_5417 : Real.log h = 4 * Real.log r := by
    rw [← h_step_45546, Real.log_pow]; norm_num
  have hlr : Real.log r ≤ r := by
    have := Real.log_le_sub_one_of_pos hr0; linarith
  have h_step_17229 : 0 ≤ Real.log h := Real.log_nonneg hh
  have h_step_37945 : 0 ≤ Real.log r := by linarith
  calc Real.log h ^ 2 = 16 * Real.log r ^ 2 := by rw [aux_sym_5417]; ring
    _ ≤ 16 * r ^ 2 := by gcongr
    _ = 16 * Real.sqrt h := by rw [aux_sym_4352]

theorem log_le_of_exp_lem_5 (C Z h θ x s aux_sym_9065 : ℝ) (m : ℕ) (aux_sym_5944 : 100 ≤ Z) (h_step_48370 : 6000 * |C| + 2 ≤ Z) (hx : 1 ≤ x)
    (h_step_48475 : x ≤ Z) (h_step_54337 : 0 ≤ θ) (hθ : θ ≤ Real.exp (Z ^ m)) (aux_sym_10160 : |aux_sym_9065| ≤ Z)
    (hh : Z ^ (10 * m + 100) ≤ h) (hs0 : 0 ≤ s) (aux_sym_6589 : x ^ 6 * s ≤ Z) :
    C * aux_sym_9065 * Z ^ 20 * Real.log (Z ^ 20 * (1 + θ + h * x * x ^ 5 * s) / (x * (1 + θ))⁻¹) ^ 2 + 10 ≤ h := by
  have aux_sym_1266 : 1 ≤ Z := by linarith
  have h_step_1054 : 0 < Z := by linarith
  have h_step_23650 : 1 ≤ h := le_trans (one_le_pow₀ aux_sym_1266) hh
  have aux_sym_8602 : 0 < h := by linarith
  have hx0 : 0 < x := by linarith
  have hw0 : 0 ≤ h * x * x ^ 5 * s := by positivity
  have hy : Z ^ 20 * (1 + θ + h * x * x ^ 5 * s) / (x * (1 + θ))⁻¹ =
      Z ^ 20 * (1 + θ + h * x * x ^ 5 * s) * (x * (1 + θ)) := by rw [div_inv_eq_mul]
  have aux_sym_5417 : Real.log (Z ^ 20 * (1 + θ + h * x * x ^ 5 * s) / (x * (1 + θ))⁻¹) =
      20 * Real.log Z + Real.log (1 + θ + h * x * x ^ 5 * s) + (Real.log x + Real.log (1 + θ)) := by
    rw [hy, Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity), Real.log_pow]
    push_cast; ring
  have h_step_37881 : Real.log Z ≤ Z := by have := Real.log_le_sub_one_of_pos h_step_1054; linarith
  have h_step_13788 : Real.log x ≤ Z := by have := Real.log_le_sub_one_of_pos hx0; linarith
  have h_step_25862 := log_le_of_exp_lem_31 h_step_1054.le h_step_54337 hθ
  have aux_sym_10642 : 0 ≤ x ^ 6 * s := by positivity
  have h_step_45958 : Real.log (1 + θ + h * x * x ^ 5 * s) ≤ Real.log (1 + θ) + Real.log h + Z := by
    have hle : 1 + θ + h * x * x ^ 5 * s ≤ (1 + θ) * (h * (1 + x ^ 6 * s)) := by
      have e : h * x * x ^ 5 * s = h * (x ^ 6 * s) := by ring
      have e2 : (1 + θ) * (h * (1 + x ^ 6 * s)) = h + h * (x ^ 6 * s) + θ * h + θ * (h * (x ^ 6 * s)) := by ring
      rw [e, e2]
      have t1 := mul_nonneg h_step_54337 (mul_nonneg aux_sym_8602.le aux_sym_10642)
      have t2 := mul_le_mul_of_nonneg_left h_step_23650 h_step_54337
      rw [mul_one] at t2
      linarith
    have aux_sym_2961 : Real.log (1 + x ^ 6 * s) ≤ x ^ 6 * s := by
      have := Real.log_le_sub_one_of_pos (show 0 < 1 + x ^ 6 * s by linarith); linarith
    calc Real.log (1 + θ + h * x * x ^ 5 * s) ≤ Real.log ((1 + θ) * (h * (1 + x ^ 6 * s))) :=
          Real.log_le_log (by positivity) hle
      _ = Real.log (1 + θ) + (Real.log h + Real.log (1 + x ^ 6 * s)) := by
          rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity)]
      _ ≤ Real.log (1 + θ) + Real.log h + Z := by linarith
  have h_step_45230 : 0 ≤ Real.log Z := Real.log_nonneg aux_sym_1266
  have h_step_47654 : 0 ≤ Real.log x := Real.log_nonneg hx
  have h_step_29310 : 0 ≤ Real.log (1 + θ) := Real.log_nonneg (by linarith)
  have h_step_52347 : 0 ≤ Real.log (1 + θ + h * x * x ^ 5 * s) := Real.log_nonneg (by linarith)
  have h_step_19391 : 0 ≤ Real.log h := Real.log_nonneg h_step_23650
  set M : ℝ := Z ^ (m + 1) with hM
  have h_step_1794 : Z ≤ M := by
    calc Z = Z ^ 1 := (pow_one Z).symm
      _ ≤ Z ^ (m + 1) := pow_le_pow_right₀ aux_sym_1266 (by omega)
  have h_step_52133 : Z ^ m ≤ M := pow_le_pow_right₀ aux_sym_1266 (by omega)
  have hM1 : 1 ≤ M := le_trans aux_sym_1266 h_step_1794
  generalize hΛ : Real.log (Z ^ 20 * (1 + θ + h * x * x ^ 5 * s) / (x * (1 + θ))⁻¹) = Λ at aux_sym_5417 ⊢
  have h_step_24673 : 0 ≤ Λ := by rw [aux_sym_5417]; positivity
  have h_step_22425 : Λ ≤ Real.log h + 26 * M := by rw [aux_sym_5417]; linarith
  have h_step_18591 : Λ ^ 2 ≤ 32 * Real.sqrt h + 1352 * M ^ 2 := by
    have h1 : Λ ^ 2 ≤ (Real.log h + 26 * M) ^ 2 := pow_le_pow_left₀ h_step_24673 h_step_22425 2
    have h2 := log_sqrt_le_lem_21 h_step_23650
    have e : (Real.log h + 26 * M) ^ 2 + (Real.log h - 26 * M) ^ 2 = 2 * Real.log h ^ 2 + 1352 * M ^ 2 := by ring
    have t := sq_nonneg (Real.log h - 26 * M)
    linarith
  have h_step_43250 : C * aux_sym_9065 * Z ^ 20 ≤ |C| * Z ^ 21 := by
    calc C * aux_sym_9065 * Z ^ 20 ≤ |C * aux_sym_9065 * Z ^ 20| := le_abs_self _
      _ = |C| * |aux_sym_9065| * Z ^ 20 := by rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ Z ^ 20)]
      _ ≤ |C| * Z * Z ^ 20 := by gcongr
      _ = |C| * Z ^ 21 := by ring
  have h_step_24137 : 0 ≤ Λ ^ 2 := sq_nonneg _
  have h_step_31760 : C * aux_sym_9065 * Z ^ 20 * Λ ^ 2 ≤ |C| * Z ^ 21 * (32 * Real.sqrt h + 1352 * M ^ 2) := by
    calc C * aux_sym_9065 * Z ^ 20 * Λ ^ 2 ≤ |C| * Z ^ 21 * Λ ^ 2 := mul_le_mul_of_nonneg_right h_step_43250 h_step_24137
      _ ≤ |C| * Z ^ 21 * (32 * Real.sqrt h + 1352 * M ^ 2) := by gcongr
  have hsq : Z ^ 50 ≤ Real.sqrt h := by
    refine Real.le_sqrt_of_sq_le ?_
    calc (Z ^ 50) ^ 2 = Z ^ 100 := by ring
      _ ≤ Z ^ (10 * m + 100) := pow_le_pow_right₀ aux_sym_1266 (by omega)
      _ ≤ h := hh
  have aux_sym_9176 : 0 ≤ |C| := abs_nonneg C
  have h_step_43615 : 64 * |C| * Z ^ 21 ≤ Z ^ 50 := by
    have : 64 * |C| ≤ Z ^ 29 := by
      calc 64 * |C| ≤ Z := by linarith
        _ = Z ^ 1 := (pow_one Z).symm
        _ ≤ Z ^ 29 := pow_le_pow_right₀ aux_sym_1266 (by omega)
    calc 64 * |C| * Z ^ 21 ≤ Z ^ 29 * Z ^ 21 := by gcongr
      _ = Z ^ 50 := by ring
  have h_step_45126 : Real.sqrt h * Real.sqrt h = h := Real.mul_self_sqrt aux_sym_8602.le
  have h_step_38280 : |C| * Z ^ 21 * (32 * Real.sqrt h) ≤ h / 2 := by
    have h_step_52723 : 0 ≤ Real.sqrt h := Real.sqrt_nonneg h
    have : 64 * |C| * Z ^ 21 * Real.sqrt h ≤ Real.sqrt h * Real.sqrt h :=
      mul_le_mul_of_nonneg_right (le_trans h_step_43615 hsq) h_step_52723
    have e : |C| * Z ^ 21 * (32 * Real.sqrt h) = (64 * |C| * Z ^ 21 * Real.sqrt h) / 2 := by ring
    rw [e]
    linarith
  have hM2 : Z ^ 21 * M ^ 2 = Z ^ (2 * m + 23) := by rw [hM]; ring
  have h_step_34892 : Z ^ (2 * m + 24) ≤ h :=
    le_trans (pow_le_pow_right₀ aux_sym_1266 (by omega)) hh
  have h_step_31714 : Z ≤ Z ^ (2 * m + 24) := by
    calc Z = Z ^ 1 := (pow_one Z).symm
      _ ≤ Z ^ (2 * m + 24) := pow_le_pow_right₀ aux_sym_1266 (by omega)
  have aux_sym_5406 : Z ^ (2 * m + 24) = Z * Z ^ (2 * m + 23) := by ring
  have hP0 : 0 ≤ Z ^ (2 * m + 23) := by positivity
  have h_step_37819 : |C| * Z ^ 21 * (1352 * M ^ 2) + 10 ≤ h / 2 := by
    have e : |C| * Z ^ 21 * (1352 * M ^ 2) = 1352 * |C| * Z ^ (2 * m + 23) := by
      rw [← hM2]; ring
    rw [e]
    have h_step_24004 : 5408 * |C| * Z ^ (2 * m + 23) ≤ Z * Z ^ (2 * m + 23) :=
      mul_le_mul_of_nonneg_right (by linarith) hP0
    rw [← aux_sym_5406] at h_step_24004
    linarith
  have e : |C| * Z ^ 21 * (32 * Real.sqrt h + 1352 * M ^ 2) =
      |C| * Z ^ 21 * (32 * Real.sqrt h) + |C| * Z ^ 21 * (1352 * M ^ 2) := by ring
  linarith
  
end aux_sym_10207
