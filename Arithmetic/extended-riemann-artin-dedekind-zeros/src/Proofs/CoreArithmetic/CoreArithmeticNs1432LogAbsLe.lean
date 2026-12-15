module
public import Proofs.CoreArithmetic.CoreArithmeticNs2566LogAbsLe

@[expose] public section

noncomputable section
namespace ArtinDedekindLSeries.ConvexMeasureNs1532.CoreArithmeticNs1432

theorem log_abs_le_lem_30 (CP ϑ artinGaloisDef_152 A' h₀ B : ℝ) (cG cS IsZmodLePred10 : ℕ) (val_fld_2606 : 0 < ϑ) (matrix_linear_eq_lem_13314 : 12 ≤ artinGaloisDef_152) (hh₀ : 2 * A' + 60 ≤ h₀)
    (h_eq_hyp_6320 : 1000 * (⌈A'⌉₊ + ⌈artinGaloisDef_152⌉₊ + cG + cS + 20) ≤ IsZmodLePred10) :
    ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x → ∀ n : ℕ, x ^ ϑ ≤ n → (n : ℝ) ≤ x ^ (0.95 : ℝ) → ∀ T : ℝ, x ^ IsZmodLePred10 ≤ T →
      1 ≤ x ∧ 1 ≤ Real.log x ∧ 1 ≤ (n : ℝ) ∧ (n : ℝ) ≤ x ∧ 10 ^ 9 ≤ (n : ℝ) ^ 4 ∧
      2 * Real.log x ^ 3 / Real.log 2 ≤ n ∧ max CP 0 * Real.log x + 1 ≤ n ∧ |B| * Real.log x ≤ n ∧
      (cG : ℝ) + cS + 2 ≤ n ∧ 0 < T ∧ Real.log 5 ≤ Real.log T ∧
      T ^ (-(3 / 4 : ℝ)) ≤ T ^ (-(1 / 2 : ℝ)) / 2 ∧ 2 * n * Real.log x ^ 3 ≤ T ^ (1 / 2000 : ℝ) ∧
      T ^ (1 / 1000 : ℝ) / 3 + 30 * Real.log T ≤ T ^ (1 / 1000 : ℝ) ∧
      2 * T ^ (1 / 2000 : ℝ) + ((n : ℝ) ^ 4) ^ 3 ≤ T ^ (1 / 1000 : ℝ) / 3 ∧
      12 * ((n : ℝ) ^ 4) ^ 3 ≤ T ^ (1 / 1000 : ℝ) ∧ T ^ (1 / 1000 : ℝ) / 3 + 30 * Real.log T ≤ T / 4 ∧
      x ^ artinGaloisDef_152 * ((n : ℝ) + 1) * (4 * (n : ℝ) ^ 4) ≤ T ^ (1 / 1000 : ℝ) ∧ ((n : ℝ) ^ 4) ^ 3 ≤ x ^ artinGaloisDef_152 ∧
      2 * T ^ (-(3 / 4 : ℝ)) + T⁻¹ ≤ T ^ (-(7 / 10 : ℝ)) ∧
      ∀ η : ℝ, 0 < η → η ≤ x ^ (-h₀) →
        2 * x ^ (-(A' + 1)) + ((n : ℝ) ^ 4) ^ 6 * (T ^ (-(3 / 4 : ℝ)) + T ^ (-((1 / 3 : ℝ) ^ 5)) + Real.sqrt η) ≤
          x ^ (-A') := by
  obtain ⟨MatrixLinearNs1506, h5⟩ := CoreArithmeticNs2566.log_le_lem_884 ϑ val_fld_2606 0 0 ((10 : ℝ) ^ 9)
  obtain ⟨MatrixLinearNs2642, core_arithmetic_eq_lem_23628⟩ := CoreArithmeticNs2566.log_le_lem_884 ϑ val_fld_2606 3 (2 / Real.log 2) 0
  obtain ⟨MatrixLinearNs2746, h7⟩ := CoreArithmeticNs2566.log_le_lem_884 ϑ val_fld_2606 1 (max CP 0) 1
  obtain ⟨MatrixLinearNs1990, h_dvd_hyp_98⟩ := CoreArithmeticNs2566.log_le_lem_884 ϑ val_fld_2606 1 |B| 0
  obtain ⟨MatrixLinearNs888, h_eq_hyp_32⟩ := CoreArithmeticNs2566.log_le_lem_884 ϑ val_fld_2606 0 0 ((cG : ℝ) + cS + 2)
  obtain ⟨h_step_hyp_30670, h13⟩ := CoreArithmeticNs2566.log_abs_le_lem_96 3 1 0
  obtain ⟨h_step_hyp_49374, h_step_hyp_27294⟩ := CoreArithmeticNs2566.log_abs_le_lem_96 1 45000 0
  refine ⟨max (max (max 64 (Real.exp 1)) (max MatrixLinearNs1506 MatrixLinearNs2642)) (max (max MatrixLinearNs2746 MatrixLinearNs1990) (max MatrixLinearNs888 (max h_step_hyp_30670 h_step_hyp_49374))), ?_⟩
  intro x hx n hxn hnx T hT
  simp only [max_le_iff] at hx
  obtain ⟨⟨⟨h_le_hyp_118, hex⟩, val_fld_3076, h_le_hyp_9180⟩, ⟨val_fld_5110, h_le_hyp_6158⟩, h_step_hyp_3350, h_step_hyp_36626, h_step_hyp_24764⟩ := hx
  have hx1 : 1 ≤ x := by linarith
  have hx0 : 0 < x := by linarith
  have h_step_hyp_15620 : 1 ≤ Real.log x := by rw [Real.le_log_iff_exp_le hx0]; exact hex
  have hn1 : (1 : ℝ) ≤ n := (Real.one_le_rpow hx1 val_fld_2606.le).trans hxn
  have h_step_hyp_45944 : (n : ℝ) ≤ x := hnx.trans (by
    calc x ^ (0.95 : ℝ) ≤ x ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)
      _ = x := Real.rpow_one x)
  have core_arithmetic_le_lem_1142 : (0 : ℝ) ≤ n := by linarith
  have core_arithmetic_le_lem_5312 : (10 : ℝ) ^ 9 ≤ (n : ℝ) ^ 4 := by
    have := h5 x val_fld_3076
    simp only [zero_mul, zero_add] at this
    exact (this.trans hxn).trans (le_self_pow₀ hn1 (by norm_num))
  have core_arithmetic_le_lem_5848 : 2 * Real.log x ^ 3 / Real.log 2 ≤ n := by
    have := core_arithmetic_eq_lem_23628 x h_le_hyp_9180
    have e : 2 * Real.log x ^ 3 / Real.log 2 = 2 / Real.log 2 * Real.log x ^ 3 := by ring
    rw [e]; linarith
  have core_arithmetic_le_lem_5370 : max CP 0 * Real.log x + 1 ≤ n := by
    have := h7 x val_fld_5110; rw [pow_one] at this; linarith
  have core_arithmetic_le_lem_5186 : |B| * Real.log x ≤ n := by
    have := h_dvd_hyp_98 x h_le_hyp_6158; rw [pow_one] at this; linarith
  have core_arithmetic_le_lem_2266 : (cG : ℝ) + cS + 2 ≤ n := by
    have := h_eq_hyp_32 x h_step_hyp_3350
    simp only [zero_mul, zero_add] at this
    linarith
  have val_fld_2864 : 0 < T := lt_of_lt_of_le (pow_pos hx0 _) hT
  have h_le_hyp_10932 : (1000 : ℝ) * (⌈A'⌉₊ + ⌈artinGaloisDef_152⌉₊ + cG + cS + 20) ≤ IsZmodLePred10 := by exact_mod_cast h_eq_hyp_6320
  have hA : A' ≤ (⌈A'⌉₊ : ℝ) := Nat.le_ceil A'
  have hAC : artinGaloisDef_152 ≤ (⌈artinGaloisDef_152⌉₊ : ℝ) := Nat.le_ceil artinGaloisDef_152
  have h_ne_zero_hyp_1368 : (0 : ℝ) ≤ ⌈A'⌉₊ := Nat.cast_nonneg _
  have h_ne_zero_hyp_1506 : (0 : ℝ) ≤ cG := Nat.cast_nonneg _
  have hS0 : (0 : ℝ) ≤ cS := Nat.cast_nonneg _
  have h_le_hyp_11908 : (1000 : ℝ) * (⌈A'⌉₊ + 32) ≤ IsZmodLePred10 := by linarith
  have h_le_hyp_12674 : artinGaloisDef_152 + 20 ≤ (IsZmodLePred10 : ℝ) * (1 / 1000) := by linarith
  have h_step_hyp_16180 : x ≤ T := (le_self_pow₀ hx1 (by omega : IsZmodLePred10 ≠ 0)).trans hT
  have val_fld_5822 : 1 ≤ T := by linarith
  have core_arithmetic_le_lem_1468 : Real.log 5 ≤ Real.log T := Real.log_le_log (by norm_num) (by linarith)
  have core_arithmetic_le_lem_5274 : T ^ (-(3 / 4 : ℝ)) ≤ T ^ (-(1 / 2 : ℝ)) / 2 := by
    have q : x ^ 1 ≤ T ^ (1 / 4 : ℝ) :=
      CoreArithmeticNs2566.core_arithmetic_le_lem_1362 (k := 1) hx1 hT (r := 1 / 4) (by norm_num) (by push_cast; linarith)
    rw [pow_one] at q
    have e : T ^ (-(1 / 2 : ℝ)) = T ^ (1 / 4 : ℝ) * T ^ (-(3 / 4 : ℝ)) := by
      rw [← Real.rpow_add val_fld_2864]; norm_num
    rw [e]
    have h0 := Real.rpow_nonneg val_fld_2864.le (-(3 / 4 : ℝ))
    have := mul_le_mul_of_nonneg_right (show (2 : ℝ) ≤ T ^ (1 / 4 : ℝ) by linarith) h0
    linarith
  have val_fld_4420 : Real.log x ^ 3 ≤ x := by have := h13 x h_step_hyp_36626; linarith
  have hx3 : x ^ 3 ≤ T ^ (1 / 2000 : ℝ) :=
    CoreArithmeticNs2566.core_arithmetic_le_lem_1362 (k := 3) hx1 hT (r := 1 / 2000) (by norm_num) (by push_cast; linarith)
  have core_arithmetic_le_lem_3478 : 2 * n * Real.log x ^ 3 ≤ T ^ (1 / 2000 : ℝ) := by
    have h_ne_zero_hyp_608 : 0 ≤ Real.log x ^ 3 := pow_nonneg (by linarith) 3
    have a1 : 2 * (n : ℝ) * Real.log x ^ 3 ≤ 2 * x * x := mul_le_mul (by linarith) val_fld_4420 h_ne_zero_hyp_608 (by linarith)
    have a2 := mul_le_mul_of_nonneg_left (show (2 : ℝ) ≤ x by linarith) (sq_nonneg x)
    linarith
  have hz : x ≤ T ^ (1 / 2000 : ℝ) := by
    have h1 : x ^ 1 ≤ T ^ (1 / 2000 : ℝ) :=
      CoreArithmeticNs2566.core_arithmetic_le_lem_1362 (k := 1) hx1 hT (r := 1 / 2000) (by norm_num) (by push_cast; linarith)
    rwa [pow_one] at h1
  have hyx : x ≤ T ^ (1 / 1000 : ℝ) := by
    have h1 : x ^ 1 ≤ T ^ (1 / 1000 : ℝ) :=
      CoreArithmeticNs2566.core_arithmetic_le_lem_1362 (k := 1) hx1 hT (r := 1 / 1000) (by norm_num) (by push_cast; linarith)
    rwa [pow_one] at h1
  have hyz : T ^ (1 / 2000 : ℝ) * T ^ (1 / 2000 : ℝ) = T ^ (1 / 1000 : ℝ) := by
    rw [← Real.rpow_add val_fld_2864]; norm_num
  have h_le_hyp_6748 : x ^ 32 ≤ T ^ (1 / 1000 : ℝ) :=
    CoreArithmeticNs2566.core_arithmetic_le_lem_1362 (k := 32) hx1 hT (r := 1 / 1000) (by norm_num) (by push_cast; linarith)
  have core_arithmetic_le_lem_2594 : T ^ (1 / 1000 : ℝ) / 3 + 30 * Real.log T ≤ T ^ (1 / 1000 : ℝ) := by
    have h1 := h_step_hyp_27294 (T ^ (1 / 1000 : ℝ)) (h_step_hyp_24764.trans hyx)
    rw [pow_one, Real.log_rpow val_fld_2864] at h1
    linarith
  have h_step_hyp_20410 : ((n : ℝ) ^ 4) ^ 3 ≤ x ^ 12 := by
    rw [← pow_mul]; exact pow_le_pow_left₀ core_arithmetic_le_lem_1142 h_step_hyp_45944 _
  have h_step_hyp_41014 : 18 * x ^ 12 ≤ T ^ (1 / 1000 : ℝ) := by
    have a1 : x ≤ x ^ 20 := le_self_pow₀ hx1 (by norm_num)
    have a2 := mul_le_mul_of_nonneg_left (show (18 : ℝ) ≤ x ^ 20 by linarith) (pow_nonneg hx0.le 12)
    have e : x ^ 12 * x ^ 20 = x ^ 32 := by ring
    linarith
  have h_step_hyp_21172 : 0 ≤ T ^ (1 / 2000 : ℝ) := Real.rpow_nonneg val_fld_2864.le _
  have core_arithmetic_le_lem_488 : 2 * T ^ (1 / 2000 : ℝ) + ((n : ℝ) ^ 4) ^ 3 ≤ T ^ (1 / 1000 : ℝ) / 3 := by
    have := mul_le_mul_of_nonneg_right (show (36 : ℝ) ≤ T ^ (1 / 2000 : ℝ) by linarith) h_step_hyp_21172
    linarith
  have core_arithmetic_le_lem_6274 : 12 * ((n : ℝ) ^ 4) ^ 3 ≤ T ^ (1 / 1000 : ℝ) := by linarith
  have core_arithmetic_eq_lem_4596 : T ^ (1 / 1000 : ℝ) / 3 + 30 * Real.log T ≤ T / 4 := by
    have q : x ^ 1 ≤ T ^ (999 / 1000 : ℝ) :=
      CoreArithmeticNs2566.core_arithmetic_le_lem_1362 (k := 1) hx1 hT (r := 999 / 1000) (by norm_num) (by push_cast; linarith)
    rw [pow_one] at q
    have e : T ^ (1 / 1000 : ℝ) * T ^ (999 / 1000 : ℝ) = T := by
      rw [← Real.rpow_add val_fld_2864]; norm_num
    have hy0 : 0 ≤ T ^ (1 / 1000 : ℝ) := Real.rpow_nonneg val_fld_2864.le _
    have := mul_le_mul_of_nonneg_left (show (4 : ℝ) ≤ T ^ (999 / 1000 : ℝ) by linarith) hy0
    linarith
  have hxa : 0 ≤ x ^ artinGaloisDef_152 := Real.rpow_nonneg hx0.le _
  have core_arithmetic_le_lem_336 : x ^ artinGaloisDef_152 * ((n : ℝ) + 1) * (4 * (n : ℝ) ^ 4) ≤ T ^ (1 / 1000 : ℝ) := by
    have a1 : (n : ℝ) ^ 4 ≤ x ^ 4 := pow_le_pow_left₀ core_arithmetic_le_lem_1142 h_step_hyp_45944 4
    have a2 : ((n : ℝ) + 1) * (4 * (n : ℝ) ^ 4) ≤ (2 * x) * (4 * x ^ 4) :=
      mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
    have a3 : x ≤ x ^ 10 := le_self_pow₀ hx1 (by norm_num)
    have polynomial_rings_le_lem_1128 := mul_le_mul_of_nonneg_left (show (8 : ℝ) ≤ x ^ 10 by linarith) (pow_nonneg hx0.le 5)
    have polynomial_rings_le_lem_1056 : ((n : ℝ) + 1) * (4 * (n : ℝ) ^ 4) ≤ x ^ 15 := by linarith
    have h_exp_hyp_20 : x ^ (15 : ℝ) = x ^ (15 : ℕ) := by exact_mod_cast Real.rpow_natCast x 15
    calc x ^ artinGaloisDef_152 * ((n : ℝ) + 1) * (4 * (n : ℝ) ^ 4) = x ^ artinGaloisDef_152 * (((n : ℝ) + 1) * (4 * (n : ℝ) ^ 4)) := by ring
      _ ≤ x ^ artinGaloisDef_152 * x ^ 15 := mul_le_mul_of_nonneg_left polynomial_rings_le_lem_1056 hxa
      _ = x ^ (artinGaloisDef_152 + 15) := by rw [Real.rpow_add hx0, h_exp_hyp_20]
      _ ≤ T ^ (1 / 1000 : ℝ) := CoreArithmeticNs2566.core_arithmetic_le_lem_1626 hx1 hT (by norm_num) (by linarith)
  have core_arithmetic_le_lem_4968 : ((n : ℝ) ^ 4) ^ 3 ≤ x ^ artinGaloisDef_152 := by
    have h_eq_hyp_8098 : x ^ (12 : ℝ) = x ^ (12 : ℕ) := by exact_mod_cast Real.rpow_natCast x 12
    calc ((n : ℝ) ^ 4) ^ 3 ≤ x ^ 12 := h_step_hyp_20410
      _ = x ^ (12 : ℝ) := h_eq_hyp_8098.symm
      _ ≤ x ^ artinGaloisDef_152 := Real.rpow_le_rpow_of_exponent_le hx1 matrix_linear_eq_lem_13314
  have hxi : 8 * x⁻¹ ≤ 1 := by
    have := mul_le_mul_of_nonneg_right (show (8 : ℝ) ≤ x by linarith) (inv_nonneg.2 hx0.le)
    rwa [mul_inv_cancel₀ hx0.ne'] at this
  have h_step_hyp_23596 : x ^ (-(1 : ℝ)) = x⁻¹ := Real.rpow_neg_one x
  have abs_le_lem_1948 : 2 * T ^ (-(3 / 4 : ℝ)) + T⁻¹ ≤ T ^ (-(7 / 10 : ℝ)) := by
    have hw := Real.rpow_nonneg val_fld_2864.le (-(7 / 10 : ℝ))
    have e1 : T ^ (-(3 / 4 : ℝ)) = T ^ (-(7 / 10 : ℝ)) * T ^ (-(1 / 20 : ℝ)) := by
      rw [← Real.rpow_add val_fld_2864]; norm_num
    have e2 : T⁻¹ = T ^ (-(7 / 10 : ℝ)) * T ^ (-(3 / 10 : ℝ)) := by
      rw [← Real.rpow_add val_fld_2864, ← Real.rpow_neg_one T]; norm_num
    have mvpoly_poly_eq_lem_1986 : T ^ (-(1 / 20 : ℝ)) ≤ x ^ (-(1 : ℝ)) :=
      CoreArithmeticNs2566.core_arithmetic_le_lem_1858 hx1 hT (by norm_num) (by linarith)
    have polynomial_rings_eq_lem_4406 : T ^ (-(3 / 10 : ℝ)) ≤ x ^ (-(1 : ℝ)) :=
      CoreArithmeticNs2566.core_arithmetic_le_lem_1858 hx1 hT (by norm_num) (by linarith)
    rw [h_step_hyp_23596] at mvpoly_poly_eq_lem_1986 polynomial_rings_eq_lem_4406
    rw [e1, e2]
    have c1 := mul_le_mul_of_nonneg_left mvpoly_poly_eq_lem_1986 hw
    have c2 := mul_le_mul_of_nonneg_left polynomial_rings_eq_lem_4406 hw
    have matrix_linear_eq_lem_12938 := mul_le_mul_of_nonneg_left hxi hw
    linarith
  refine ⟨hx1, h_step_hyp_15620, hn1, h_step_hyp_45944, core_arithmetic_le_lem_5312, core_arithmetic_le_lem_5848, core_arithmetic_le_lem_5370, core_arithmetic_le_lem_5186, core_arithmetic_le_lem_2266, val_fld_2864, core_arithmetic_le_lem_1468, core_arithmetic_le_lem_5274, core_arithmetic_le_lem_3478, core_arithmetic_le_lem_2594, core_arithmetic_le_lem_488, core_arithmetic_le_lem_6274, core_arithmetic_eq_lem_4596, core_arithmetic_le_lem_336, core_arithmetic_le_lem_4968, abs_le_lem_1948, ?_⟩
  intro η hη h_le_hyp_13594
  have hP := Real.rpow_nonneg hx0.le (-A')
  have f1 : x ^ (-(A' + 1)) = x ^ (-A') * x⁻¹ := by
    rw [show -(A' + 1) = -A' + -1 by ring, Real.rpow_add hx0, h_step_hyp_23596]
  have hR := Real.rpow_nonneg hx0.le (-(A' + 30))
  have f2 : x ^ (24 : ℕ) * x ^ (-(A' + 30)) ≤ x ^ (-(A' + 1)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_add hx0]
    exact Real.rpow_le_rpow_of_exponent_le hx1 (by push_cast; linarith)
  have g1 : T ^ (-(3 / 4 : ℝ)) ≤ T ^ (-((1 / 3 : ℝ) ^ 5)) := Real.rpow_le_rpow_of_exponent_le val_fld_5822 (by norm_num)
  have g2 : T ^ (-((1 / 3 : ℝ) ^ 5)) ≤ x ^ (-(A' + 30)) :=
    CoreArithmeticNs2566.core_arithmetic_le_lem_1858 hx1 hT (by positivity) (by norm_num; linarith)
  have coreArithmeticDef_2204 : Real.sqrt η ≤ x ^ (-(A' + 30)) := by
    have s1 : Real.sqrt (x ^ (-h₀)) = x ^ (-h₀ * (1 / 2)) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hx0.le]
    calc Real.sqrt η ≤ Real.sqrt (x ^ (-h₀)) := Real.sqrt_le_sqrt h_le_hyp_13594
      _ = x ^ (-h₀ * (1 / 2)) := s1
      _ ≤ x ^ (-(A' + 30)) := Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
  have h_lt_hyp_1542 : 0 ≤ T ^ (-(3 / 4 : ℝ)) + T ^ (-((1 / 3 : ℝ) ^ 5)) + Real.sqrt η :=
    add_nonneg (add_nonneg (Real.rpow_nonneg val_fld_2864.le _) (Real.rpow_nonneg val_fld_2864.le _)) (Real.sqrt_nonneg _)
  have h_le_hyp_11330 : ((n : ℝ) ^ 4) ^ 6 ≤ x ^ (24 : ℕ) := by
    rw [← pow_mul]; exact pow_le_pow_left₀ core_arithmetic_le_lem_1142 h_step_hyp_45944 _
  have h_le_hyp_4398 : ((n : ℝ) ^ 4) ^ 6 * (T ^ (-(3 / 4 : ℝ)) + T ^ (-((1 / 3 : ℝ) ^ 5)) + Real.sqrt η) ≤
      x ^ (24 : ℕ) * (3 * x ^ (-(A' + 30))) :=
    mul_le_mul h_le_hyp_11330 (by linarith) h_lt_hyp_1542 (pow_nonneg hx0.le _)
  have matrix_linear_eq_lem_12938 := mul_le_mul_of_nonneg_left hxi hP
  rw [f1] at f2 ⊢
  linarith

end ArtinDedekindLSeries.ConvexMeasureNs1532.CoreArithmeticNs1432
