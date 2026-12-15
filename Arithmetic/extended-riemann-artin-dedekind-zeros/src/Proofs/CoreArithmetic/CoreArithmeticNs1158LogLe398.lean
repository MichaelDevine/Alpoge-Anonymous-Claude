module
public import Proofs.ConvexMeasure.CutOutInWeightMapConvexMeasure68

@[expose] public section

noncomputable section

namespace ArtinDedekindLSeries.CutOutInWeight.CoreArithmeticNs3244.CoreArithmeticNs1158

open ArtinDedekindLSeries.CutOutInWeight

theorem log_le_lem_398 {T : ℝ} (hT : (10 : ℝ) ^ 5000 ≤ T) : (5000 : ℝ) ≤ Real.log T := by
  have h_step_hyp_48100 : (1 : ℝ) ≤ Real.log 10 := by
    rw [Real.le_log_iff_exp_le (by norm_num)]
    exact (Real.exp_one_lt_d9.trans (by norm_num)).le
  have h1 := Real.log_le_log (by positivity) hT
  rw [Real.log_pow] at h1
  have h2 : (5000 : ℝ) * 1 ≤ ((5000 : ℕ) : ℝ) * Real.log 10 := by
    push_cast; exact mul_le_mul_of_nonneg_left h_step_hyp_48100 (by norm_num)
  linarith

theorem abelian_heights_le_lem_58 {T : ℝ} (hT : 0 < T) (diff_on_diff_exists_lem_8 : 0 ≤ Real.log T) {a n N : ℕ}
    (h : ((2 * a : ℕ) : ℝ) * Real.log T ≤ n) (hN : n ≤ N) : T ^ a ≤ (2 : ℝ) ^ N := by
  have polynomial_rings_mem_of_mvpoly_poly_lem_170 : (1 / 2 : ℝ) ≤ Real.log 2 := by have := Real.log_two_gt_d9; linarith
  have e1 : T ^ a = Real.exp (a * Real.log T) := by
    rw [← Real.exp_log (pow_pos hT a), Real.log_pow]
  have e2 : (2 : ℝ) ^ N = Real.exp (N * Real.log 2) := by
    rw [← Real.exp_log (pow_pos two_pos N), Real.log_pow]
  rw [e1, e2]
  apply Real.exp_le_exp.mpr
  have hN' : (n : ℝ) ≤ N := Nat.cast_le.mpr hN
  have h3 : (N : ℝ) * (1 / 2) ≤ N * Real.log 2 := mul_le_mul_of_nonneg_left polynomial_rings_mem_of_mvpoly_poly_lem_170 (Nat.cast_nonneg _)
  push_cast at h
  linarith

theorem core_arithmetic_le_lem_3180 {n : ℕ} {h_step_hyp_47426 : ℝ} (hn : (n : ℝ) * 5000 ≤ h_step_hyp_47426) (h_mem_hyp_3464 : 100 ≤ h_step_hyp_47426) :
    (convexMeasureDef_68 (1 / 20) n : ℝ) + 1 ≤ h_step_hyp_47426 := by
  have h1 : (convexMeasureDef_68 (1 / 20) n : ℝ) < 60 * (n : ℝ) / (1 / 20) + 1 := Nat.ceil_lt_add_one (by positivity)
  have h2 : 60 * (n : ℝ) / (1 / 20) = 1200 * n := by ring
  linarith

theorem card_le_lem_1054 {Φ : Type} [Fintype Φ] {n : ℕ} {Θ : ℝ}
    (hM : (Fintype.card (Φ × Fin (n + 1)) : ℝ) ≤ Θ) (hr : (convexMeasureDef_68 (1 / 20) n : ℝ) + 1 ≤ Θ) :
    (Fintype.card (ArtinGaloisNs1314 Φ (1 / 20) n) : ℝ) ≤ Θ ^ 2 := by
  show (Fintype.card ((Φ × Fin (n + 1)) × Fin (convexMeasureDef_68 (1 / 20) n + 1)) : ℝ) ≤ Θ ^ 2
  simp only [Fintype.card_prod, Fintype.card_fin] at hM ⊢
  push_cast at hM ⊢
  rw [pow_two]
  exact mul_le_mul hM hr (by positivity) (le_trans (by positivity) hM)

theorem log_le_lem_494 {η : ℝ} (hη : 0 < η) : ((logDef_50 η : ℤ) : ℝ) * η ≤ Real.log 2 + η := by
  have h1 := Int.ceil_lt_add_one (Real.log 2 / η)
  unfold logDef_50
  have h2 : ((⌈Real.log 2 / η⌉ : ℤ) : ℝ) * η < (Real.log 2 / η + 1) * η := mul_lt_mul_of_pos_right h1 hη
  rw [add_mul, div_mul_cancel₀ _ hη.ne'] at h2
  linarith

theorem exp_le_lem_34 {η : ℝ} (hη : 0 < η) (val_fld_128 : η ≤ 1 / 10000) : Real.exp (((logDef_50 η : ℤ) : ℝ) * η) ≤ 5 / 2 := by
  have h_le_hyp_12678 : Real.exp η ≤ 5 / 4 := by
    have h1 : η ≤ Real.log (5 / 4) := by
      have := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 5 / 4)
      norm_num at this
      linarith
    calc Real.exp η ≤ Real.exp (Real.log (5 / 4)) := Real.exp_le_exp.mpr h1
      _ = 5 / 4 := Real.exp_log (by norm_num)
  calc _ ≤ Real.exp (Real.log 2 + η) := Real.exp_le_exp.mpr (log_le_lem_494 hη)
    _ = 2 * Real.exp η := by rw [Real.exp_add, Real.exp_log (by norm_num)]
    _ ≤ 5 / 2 := by linarith

theorem core_arithmetic_le_lem_1984 {η Θ : ℝ} (hη : 0 < η) (h_le_hyp_4440 : η⁻¹ ≤ Θ) : ((logDef_50 η : ℤ) : ℝ) ≤ Θ + 1 := by
  have h1 := Int.ceil_lt_add_one (Real.log 2 / η)
  have hl : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2); linarith
  have h2 : Real.log 2 / η ≤ Θ := by
    rw [div_eq_mul_inv]
    calc Real.log 2 * η⁻¹ ≤ 1 * Θ := mul_le_mul hl h_le_hyp_4440 (inv_nonneg.mpr hη.le) (by norm_num)
      _ = Θ := one_mul Θ
  unfold logDef_50
  linarith

theorem core_arithmetic_le_of_exp_lem {η Θ : ℝ} {k₀ : ℤ} (hη : 0 < η) (h_le_hyp_4440 : η⁻¹ ≤ Θ) (hk : k₀ ≤ 0)
    (hX : Real.exp (-(k₀ * η)) ≤ Θ) : -(k₀ : ℝ) ≤ Θ ^ 2 := by
  have hk' : (k₀ : ℝ) ≤ 0 := by exact_mod_cast hk
  have h0 : (0 : ℝ) ≤ -((k₀ : ℝ) * η) := by nlinarith
  have h1 : -((k₀ : ℝ) * η) ≤ Θ := by
    have h3 := Real.log_le_sub_one_of_pos (Real.exp_pos (-((k₀ : ℝ) * η)))
    rw [Real.log_exp] at h3
    linarith
  have h2 : -(k₀ : ℝ) = -((k₀ : ℝ) * η) * η⁻¹ := by field_simp
  rw [h2, pow_two]
  exact mul_le_mul h1 h_le_hyp_4440 (inv_nonneg.mpr hη.le) (le_trans h0 h1)

theorem core_arithmetic_le_of_exp_lem_22 {η Θ T : ℝ} {k₀ : ℤ} (hη : 0 < η) (h_le_hyp_4440 : η⁻¹ ≤ Θ) (hk : k₀ ≤ 0)
    (hX : Real.exp (-(k₀ * η)) ≤ Θ) (hΘ : 3 ≤ Θ) (hT : Θ ^ 3 ≤ T) : ((logDef_50 η - k₀ : ℤ) : ℝ) ≤ T := by
  have h1 := core_arithmetic_le_lem_1984 hη h_le_hyp_4440
  have h2 := core_arithmetic_le_of_exp_lem hη h_le_hyp_4440 hk hX
  push_cast
  nlinarith

theorem core_arithmetic_le_lem_4094 {X : ℝ} (hX : 1 ≤ X) {q₀ : ℕ} (hlo : ⌈3 * X⌉₊ < q₀) (hhi : q₀ ≤ 2 * ⌈3 * X⌉₊) :
    3 * X < q₀ ∧ (q₀ : ℝ) ≤ 8 * X := by
  refine ⟨lt_of_le_of_lt (Nat.le_ceil _) (by exact_mod_cast hlo), ?_⟩
  have h1 : (q₀ : ℝ) ≤ 2 * (⌈3 * X⌉₊ : ℕ) := by exact_mod_cast hhi
  have h2 : ((⌈3 * X⌉₊ : ℕ) : ℝ) < 3 * X + 1 := Nat.ceil_lt_add_one (by positivity)
  linarith

theorem exp_le_lem_218 {η T : ℝ} {k₀ : ℤ} {q₀ : ℕ} (hη : 0 < η) (val_fld_128 : η ≤ 1 / 10000)
    (hq : 3 * Real.exp (-(k₀ * η)) < q₀) (hT : 10 ≤ T) :
    Real.exp ((((logDef_50 η : ℤ) : ℝ) - k₀) * η) ≤ q₀ * (1 - 1 / T) := by
  have e1 : Real.exp ((((logDef_50 η : ℤ) : ℝ) - k₀) * η) =
      Real.exp (((logDef_50 η : ℤ) : ℝ) * η) * Real.exp (-(k₀ * η)) := by
    rw [← Real.exp_add]; ring_nf
  have h_ne_zero_hyp_2010 : 1 / T ≤ 1 / 10 := one_div_le_one_div_of_le (by norm_num) hT
  have hX := Real.exp_pos (-(k₀ * η))
  rw [e1]
  calc Real.exp (((logDef_50 η : ℤ) : ℝ) * η) * Real.exp (-(k₀ * η)) ≤ 5 / 2 * Real.exp (-(k₀ * η)) :=
        mul_le_mul_of_nonneg_right (exp_le_lem_34 hη val_fld_128) hX.le
    _ ≤ 3 * Real.exp (-(k₀ * η)) * (1 - 1 / 10) := by nlinarith
    _ ≤ q₀ * (1 - 1 / T) := mul_le_mul hq.le (by linarith) (by norm_num) (by positivity)

theorem exp_le_lem_216 {h T τ η : ℝ} {k₀ : ℤ} (hh : 0 < h) (hτ : T * h⁻¹ ≤ τ) (hX : Real.exp (-(k₀ * η)) ≤ T) :
    (h * Real.exp (k₀ * η))⁻¹ ≤ τ := by
  rw [mul_inv, ← Real.exp_neg]
  calc h⁻¹ * Real.exp (-(k₀ * η)) ≤ h⁻¹ * T := mul_le_mul_of_nonneg_left hX (inv_nonneg.mpr hh.le)
    _ = T * h⁻¹ := mul_comm _ _
    _ ≤ τ := hτ

theorem log_le_lem_302 {U Θ T t : ℝ} (hU : U ≤ t / 2) (htT : t ^ 2 ≤ T) (ht : 400 ≤ t) (diff_on_diff_exists_lem_8 : Real.log T ≤ t)
    (hΘ : 0 ≤ Θ) : U - 3 * Θ ^ 2 + 30 * Real.log T ≤ T / 4 := by
  nlinarith

theorem core_arithmetic_le_lem_360 {n : ℕ} {c val_fld_2586 h_le_hyp_13528 : ℝ} (hc : c * h_le_hyp_13528 ≤ n) (hn : (2 : ℝ) ≤ n) (hY : 1 ≤ val_fld_2586) :
    ((n : ℝ) + 2) * val_fld_2586 + c * h_le_hyp_13528 ≤ 3 * n * val_fld_2586 := by
  nlinarith


theorem tot_deg_le_lem_36 {e T : ℝ} {a C : ℕ} (he : e ≤ (T ^ C)⁻¹) (hC : a ≤ C) (hT : 1 ≤ T) : e ≤ (T ^ a)⁻¹ :=
  he.trans (inv_anti₀ (pow_pos (by linarith) a) (pow_le_pow_right₀ hT hC))

theorem sqrt_le_lem_32 {n t : ℝ} (hn : 1 ≤ n) (ht : n ≤ t) : Real.sqrt n ≤ t := by
  have : Real.sqrt n ≤ n := by
    rw [Real.sqrt_le_left (by linarith)]
    nlinarith
  linarith

theorem sum_le_lem_402 {T : ℝ} {a e N E : ℕ} (h : T ^ a ≤ (2 : ℝ) ^ N) (hE : e + N = E) :
    ((2 ^ e : ℕ) : ℝ) * T ^ a ≤ ((2 ^ E : ℕ) : ℝ) := by
  rw [← hE]
  push_cast
  rw [pow_add]
  exact mul_le_mul_of_nonneg_left h (by positivity)

theorem log_exists_lem_20 (E : ℕ) : Real.log ((2 ^ E : ℕ) : ℝ) = E * Real.log 2 := by
  push_cast
  rw [Real.log_pow]

theorem log_le_lem_618 {n e E q₀ : ℕ} {X c h_le_hyp_13528 : ℝ} (hq₀ : 0 < q₀) (hq : (q₀ : ℝ) ≤ 8 * X) (hc : c * h_le_hyp_13528 ≤ n)
    (hX : (n : ℝ) * Real.log (8 * X) + n ≤ e * Real.log 2) (hE : e ≤ E) :
    (n : ℝ) * Real.log q₀ + c * h_le_hyp_13528 ≤ Real.log ((2 ^ E : ℕ) : ℝ) := by
  rw [log_exists_lem_20]
  have h1 : Real.log q₀ ≤ Real.log (8 * X) := Real.log_le_log (by exact_mod_cast hq₀) hq
  have h2 : (n : ℝ) * Real.log q₀ ≤ n * Real.log (8 * X) := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)
  have h3 : (e : ℝ) * Real.log 2 ≤ E * Real.log 2 :=
    mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hE) (Real.log_nonneg (by norm_num))
  linarith

theorem core_arithmetic_le_lem_2532 {n : ℕ} {lq c h_le_hyp_13528 val_fld_2586 : ℝ} (hq : lq ≤ val_fld_2586) (hc : c * h_le_hyp_13528 ≤ n) (hY : 1 ≤ val_fld_2586) :
    (n : ℝ) * lq + c * h_le_hyp_13528 ≤ 3 * n * val_fld_2586 := by
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have h1 : (n : ℝ) * lq ≤ n * val_fld_2586 := mul_le_mul_of_nonneg_left hq hn
  have h2 : (n : ℝ) * 1 ≤ n * val_fld_2586 := mul_le_mul_of_nonneg_left hY hn
  nlinarith

theorem exp_abs_eq_zero_lem {a b U Θ : ℝ} (ha : a ≤ 3 * Θ) (hb : b ≤ 3 * Θ) (hU : Θ ^ 8 / 16 ≤ U)
    (h_dvd_hyp_98 : 10 ^ 6 * Θ ^ 2 ≤ Θ ^ 8) (h2 : 100 * Θ ≤ Θ ^ 2) : a + b ≤ U - 3 * Θ ^ 2 := by
  nlinarith

theorem log_le_lem_686 {U Θ T t : ℝ} (hU : U ≤ t / 2) (diff_on_diff_exists_lem_8 : Real.log T ≤ Θ) (ht : 60 * Θ ≤ t) (hΘ : 0 ≤ Θ) :
    U - 3 * Θ ^ 2 + 30 * Real.log T ≤ t := by
  nlinarith

theorem witt_subspace_le_lem_780 {W E : ℕ} {Θ : ℝ} (hW : (W : ℝ) ≤ Θ ^ 2) (hE : (E : ℝ) * Real.log 2 ≤ Θ) (hΘ : 100 ≤ Θ) :
    (1 : ℝ) ≤ (W : ℝ) * E + 1 ∧ (W : ℝ) * E + 1 ≤ Θ ^ 4 ∧
      (W : ℝ) * (E * Real.log 2) ≤ ((W : ℝ) * E + 1) ^ 2 := by
  have polynomial_rings_mem_of_mvpoly_poly_lem_170 : (1 / 2 : ℝ) ≤ Real.log 2 := by have := Real.log_two_gt_d9; linarith
  have h_log_eq_hyp_10 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2); linarith
  have h_prod_ne_zero_hyp_6 : (0 : ℝ) ≤ W := Nat.cast_nonneg _
  have h_step_hyp_4904 : (0 : ℝ) ≤ E := Nat.cast_nonneg _
  have val_fld_1674 : (E : ℝ) ≤ 2 * Θ := by nlinarith
  have h_le_hyp_7008 : (W : ℝ) * E ≤ Θ ^ 2 * (2 * Θ) := mul_le_mul hW val_fld_1674 h_step_hyp_4904 (by positivity)
  refine ⟨by nlinarith, ?_, ?_⟩
  · have matrix_linear_eq_lem_662 : Θ ^ 4 = Θ * Θ ^ 3 := by ring
    have h3 : (1 : ℝ) ≤ Θ ^ 3 := one_le_pow₀ (by linarith)
    have h_le_hyp_11280 : 100 * Θ ^ 3 ≤ Θ * Θ ^ 3  := mul_le_mul_of_nonneg_right hΘ (by positivity)
    have matrix_linear_eq_lem_9940 : Θ ^ 2 * (2 * Θ) = 2 * Θ ^ 3 := by ring
    rw [matrix_linear_eq_lem_662]
    linarith
  · have h1 : (W : ℝ) * (E * Real.log 2) ≤ W * E := by
      have := mul_le_mul_of_nonneg_left h_log_eq_hyp_10 h_step_hyp_4904
      nlinarith
    nlinarith

theorem core_arithmetic_eventually_lem_2 {θ s T Θ : ℝ} (h_ne_zero_hyp_2022 : 0 ≤ θ) (hθ : θ ≤ 1) (hs1 : 1 ≤ s) (hs : s ≤ Θ ^ 4) (hT : 1 ≤ T)
    (diff_on_diff_exists_lem_8 : Real.log T ≤ Θ) (hΘ : 100 ≤ Θ) :
    (Θ ^ 2) ^ 6 + 20 * (θ + 1) * s * (1 + Real.log (s / T⁻¹)) + 3 ≤ Θ ^ 13 := by
  have h_step_hyp_59286 : Real.log (s / T⁻¹) ≤ s - 1 + Θ := by
    rw [div_inv_eq_mul, Real.log_mul (by linarith) (by linarith : (0 : ℝ) < T).ne']
    have := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < s)
    linarith
  have h_le_hyp_10286 : (1 : ℝ) ≤ Θ := by linarith
  have h4 : Θ ≤ Θ ^ 4 := le_self_pow₀ h_le_hyp_10286 (by norm_num)
  have hb : 1 + Real.log (s / T⁻¹) ≤ 2 * Θ ^ 4 := by linarith
  have polynomial_rings_eq_lem_496 : 0 ≤ 1 + Real.log (s / T⁻¹) := by
    have := Real.log_nonneg (show (1 : ℝ) ≤ s / T⁻¹ by
      rw [div_inv_eq_mul]; exact one_le_mul_of_one_le_of_one_le hs1 hT)
    linarith
  have h_le_hyp_11598 : 20 * (θ + 1) * s * (1 + Real.log (s / T⁻¹)) ≤ 40 * Θ ^ 4 * (2 * Θ ^ 4) := by
    have e1 : 20 * (θ + 1) * s ≤ 40 * Θ ^ 4 := by nlinarith
    exact mul_le_mul e1 hb polynomial_rings_eq_lem_496 (by positivity)
  have h_dvd_hyp_98 : Θ ^ 8 ≤ Θ ^ 12 := pow_le_pow_right₀ h_le_hyp_10286 (by norm_num)
  have h0 : (1 : ℝ) ≤ Θ ^ 8 := one_le_pow₀ h_le_hyp_10286
  have h_step_hyp_31906 : Θ ^ 13 = Θ * Θ ^ 12 := by ring
  have h_eq_hyp_8098 : (Θ ^ 2) ^ 6 = Θ ^ 12 := by ring
  have witt_subspace_eq_lem_2668 : 40 * Θ ^ 4 * (2 * Θ ^ 4) = 80 * Θ ^ 8 := by ring
  rw [h_step_hyp_31906, h_eq_hyp_8098]
  nlinarith

theorem log_le_lem_506 {θ s T Θ : ℝ} (h_ne_zero_hyp_2022 : 0 ≤ θ) (hθ : θ ≤ 1) (hs1 : 1 ≤ s) (hs : s ≤ Θ ^ 4) (hT : 1 ≤ T)
    (diff_on_diff_exists_lem_8 : Real.log T ≤ Θ) (hΘ : 100 ≤ Θ) :
    (Θ ^ 2) ^ 6 + 20 * θ * s * (1 + Real.log (s / T⁻¹)) + 1 ≤ Θ ^ 13 := by
  have hr := core_arithmetic_eventually_lem_2 h_ne_zero_hyp_2022 hθ hs1 hs hT diff_on_diff_exists_lem_8 hΘ
  have polynomial_rings_eq_lem_496 : 0 ≤ 1 + Real.log (s / T⁻¹) := by
    have := Real.log_nonneg (show (1 : ℝ) ≤ s / T⁻¹ by
      rw [div_inv_eq_mul]; exact one_le_mul_of_one_le_of_one_le hs1 hT)
    linarith
  have : 0 ≤ s * (1 + Real.log (s / T⁻¹)) := mul_nonneg (by linarith) polynomial_rings_eq_lem_496
  nlinarith

theorem core_arithmetic_le_lem_1316 {a U Θ : ℝ} (ha : a ≤ 50 * Θ) (hU : Θ ^ 8 / 16 ≤ U) (h_dvd_hyp_98 : 10 ^ 6 * Θ ^ 2 ≤ Θ ^ 8)
    (h2 : 100 * Θ ≤ Θ ^ 2) : a ≤ U - 3 * Θ ^ 2 := by
  nlinarith

theorem log_le_lem_328 {A lo U : ℝ} (hA : 1 ≤ A) (hAU : Real.log A ≤ U - 1) (hlo : lo ≤ U - 1) :
    ∃ Q : ℕ, 0 < Q ∧ A ≤ Q ∧ lo ≤ Real.log Q ∧ Real.log Q ≤ U := by
  have hM1 : 1 ≤ max A (Real.exp lo) := hA.trans (le_max_left _ _)
  have h_lt_hyp_2154 : 0 < max A (Real.exp lo) := by linarith
  refine ⟨⌈max A (Real.exp lo)⌉₊, Nat.ceil_pos.mpr h_lt_hyp_2154, (le_max_left _ _).trans (Nat.le_ceil _), ?_, ?_⟩
  · have hle : Real.exp lo ≤ (⌈max A (Real.exp lo)⌉₊ : ℝ) := (le_max_right _ _).trans (Nat.le_ceil _)
    calc lo = Real.log (Real.exp lo) := (Real.log_exp lo).symm
      _ ≤ _ := Real.log_le_log (Real.exp_pos lo) hle
  · have norm_le_lem_26 : (⌈max A (Real.exp lo)⌉₊ : ℝ) ≤ 2 * max A (Real.exp lo) := by
      have := Nat.ceil_lt_add_one h_lt_hyp_2154.le; linarith
    have hcpos : (0 : ℝ) < (⌈max A (Real.exp lo)⌉₊ : ℝ) := Nat.cast_pos.mpr (Nat.ceil_pos.mpr h_lt_hyp_2154)
    have h_le_hyp_3986 : Real.log (max A (Real.exp lo)) ≤ U - 1 := by
      rcases le_total A (Real.exp lo) with hh | hh
      · rw [max_eq_right hh, Real.log_exp]; exact hlo
      · rw [max_eq_left hh]; exact hAU
    have polynomial_rings_mem_of_mvpoly_poly_lem_170 : Real.log 2 ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2); linarith
    calc Real.log (⌈max A (Real.exp lo)⌉₊ : ℝ) ≤ Real.log (2 * max A (Real.exp lo)) := Real.log_le_log hcpos norm_le_lem_26
      _ = Real.log 2 + Real.log (max A (Real.exp lo)) := Real.log_mul (by norm_num) h_lt_hyp_2154.ne'
      _ ≤ U := by linarith

theorem core_arithmetic_le_lem_5952 {ν M E : ℝ} (hM : 1 ≤ M) (h : ν ^ 2 ≤ M * E) : 0 ≤ E := by
  nlinarith [sq_nonneg ν]

theorem core_arithmetic_le_lem_1734 {C Θ : ℝ} (hΘ : 2 ≤ Θ) : C ≤ Θ ^ ⌈C⌉₊ := by
  have h1 : C ≤ (⌈C⌉₊ : ℝ) := Nat.le_ceil C
  have h2 : (⌈C⌉₊ : ℝ) ≤ 2 ^ ⌈C⌉₊ := by exact_mod_cast (Nat.lt_two_pow_self).le
  have h3 : (2 : ℝ) ^ ⌈C⌉₊ ≤ Θ ^ ⌈C⌉₊ := pow_le_pow_left₀ (by norm_num) hΘ _
  linarith

theorem log_le_lem_568 {R o θ s T Θ : ℝ} (hR : R ≤ (Θ ^ 2) ^ 6) (ho : o ≤ Θ ^ 2 + 1) (h_ne_zero_hyp_2022 : 0 ≤ θ) (hθ : θ ≤ 1)
    (hs1 : 1 ≤ s) (hs : s ≤ Θ ^ 4) (hT : 1 ≤ T) (diff_on_diff_exists_lem_8 : Real.log T ≤ Θ) (hΘ : 100 ≤ Θ) (h_le_hyp_13310 : Θ ^ 28 ≤ T) :
    R + 20 * θ * s * (1 + Real.log (s / T⁻¹)) + 1 + (o + (2 * θ + 3) * T⁻¹) ≤ T ^ (1 / 2 : ℝ) := by
  have hr := core_arithmetic_eventually_lem_2 h_ne_zero_hyp_2022 hθ hs1 hs hT diff_on_diff_exists_lem_8 hΘ
  have polynomial_rings_eq_lem_496 : 0 ≤ 1 + Real.log (s / T⁻¹) := by
    have := Real.log_nonneg (show (1 : ℝ) ≤ s / T⁻¹ by
      rw [div_inv_eq_mul]; exact one_le_mul_of_one_le_of_one_le hs1 hT)
    linarith
  have h1 : 20 * θ * s * (1 + Real.log (s / T⁻¹)) ≤ 20 * (θ + 1) * s * (1 + Real.log (s / T⁻¹)) := by
    have : 0 ≤ s * (1 + Real.log (s / T⁻¹)) := mul_nonneg (by linarith) polynomial_rings_eq_lem_496
    nlinarith
  have hTi : T⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hT
  have h_le_hyp_10286 : (1 : ℝ) ≤ Θ := by linarith
  have h2 : Θ ^ 2 ≤ Θ ^ 13 := pow_le_pow_right₀ h_le_hyp_10286 (by norm_num)
  have h13 : 2 * Θ ^ 13 ≤ Θ ^ 14 := by
    have e : Θ ^ 14 = Θ * Θ ^ 13 := by ring
    rw [e]; nlinarith [one_le_pow₀ (n := 13) h_le_hyp_10286]
  have hsq : Θ ^ 14 ≤ T ^ (1 / 2 : ℝ) := by
    rw [← Real.sqrt_eq_rpow, Real.le_sqrt (by positivity) (by linarith)]
    calc (Θ ^ 14) ^ 2 = Θ ^ 28 := by ring
      _ ≤ T := h_le_hyp_13310
  have h_step_hyp_19684 : (2 * θ + 3) * T⁻¹ ≤ 5 := by
    have : (2 * θ + 3) * T⁻¹ ≤ 5 * 1 := mul_le_mul (by linarith) hTi (inv_nonneg.mpr (by linarith)) (by norm_num)
    linarith
  have h_le_hyp_8494 : (10 : ℝ) ≤ Θ ^ 13 := le_trans (by linarith) (le_self_pow₀ h_le_hyp_10286 (by norm_num : (13 : ℕ) ≠ 0))
  nlinarith

end ArtinDedekindLSeries.CutOutInWeight.CoreArithmeticNs3244.CoreArithmeticNs1158

end
