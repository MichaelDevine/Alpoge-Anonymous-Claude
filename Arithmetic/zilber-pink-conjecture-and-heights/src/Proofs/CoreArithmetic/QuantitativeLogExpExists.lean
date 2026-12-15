module
public import Mathlib

@[expose] public section

noncomputable section
namespace AnalyticZeroFree.Field.Quantitative

theorem log_exp_exists_lem_2 (c c' : ℕ) {u T : ℝ} (hu : 200 ≤ u) (hT : 50 * u ^ (c' + 1) ≤ T) {q₀ : ℕ}
    (hq : u ^ (c + c' + 4) ≤ q₀) :
    ∃ (η : ℝ) (Lp K : ℕ), 0 < η ∧ η ≤ 1 / 50 ∧ η ≤ (u ^ c')⁻¹ ∧ η ≤ u⁻¹ ∧ T⁻¹ ≤ η ∧
      q₀ * (1 - 6 / u) ≤ Real.exp (Lp * η) ∧ Real.exp (Lp * η) ≤ q₀ * (1 - 4 / u) ∧
      Real.exp (Lp * η) ≤ q₀ * (1 - 1 / T) ∧ Real.log q₀ ≤ Lp * η + 7 / u ∧
      u ^ c' ≤ Real.exp (Lp * η) ∧ 2 ≤ Real.exp (Lp * η) ∧ K ≤ 2 * Lp ∧
      4 * u ^ (c + 2) * Real.exp (Lp * η) ≤ Real.exp (K * η) ∧
      Real.exp (K * η) ≤ 8 * u ^ (c + 2) * q₀ ∧ (K : ℝ) ≤ 100 * u ^ (c' + 1) * Real.log q₀ := by
  have hu1 : 1 ≤ u := by linarith
  have hu0 : 0 < u := by linarith
  have h_step_hyp_37632 : ∀ n : ℕ, 1 ≤ u ^ n := fun n => one_le_pow₀ hu1
  have h_lt_hyp_156 : ∀ n : ℕ, 0 < u ^ n := fun n => pow_pos hu0 n
  have hui : 0 < u⁻¹ := inv_pos.2 hu0
  have h_le_hyp_7736 : u⁻¹ ≤ 1 / 200 := by
    rw [show (1 : ℝ) / 200 = (200 : ℝ)⁻¹ by norm_num]; exact inv_anti₀ (by norm_num) hu
  have h_step_hyp_22974 : 4 / u = 4 * u⁻¹ := by ring
  have h_step_hyp_25458 : 6 / u = 6 * u⁻¹ := by ring
  have h_step_hyp_7968 : 7 / u = 7 * u⁻¹ := by ring
  set P : ℝ := u ^ (c' + 1) with hP
  have hP0 : 0 < P := h_lt_hyp_156 (c' + 1)
  set η : ℝ := (50 * P)⁻¹ with hη
  have hP1 : u ^ c' ≤ P := pow_le_pow_right₀ hu1 (Nat.le_succ c')
  have hP2 : u ≤ P := by
    calc u = u ^ 1 := (pow_one u).symm
      _ ≤ P := pow_le_pow_right₀ hu1 (by omega)
  have h_lt_hyp_1032 : 0 < η := inv_pos.2 (by linarith)
  have h_le_hyp_1548 : η ≤ 1 / 50 := by
    rw [hη, show (1 : ℝ) / 50 = (50 : ℝ)⁻¹ by norm_num]
    exact inv_anti₀ (by norm_num) (by linarith [h_step_hyp_37632 (c' + 1)])
  have h_le_hyp_13782 : η ≤ (u ^ c')⁻¹ := by
    rw [hη]; exact inv_anti₀ (h_lt_hyp_156 c') (by linarith)
  have h_mem_hyp_272 : η ≤ u⁻¹ := by
    rw [hη]; exact inv_anti₀ hu0 (by linarith)
  have h_le_hyp_342 : T⁻¹ ≤ η := by
    rw [hη]; exact inv_anti₀ (by linarith) hT
  have h_mem_hyp_338 : η⁻¹ = 50 * P := by rw [hη, inv_inv]
  have h_eq_hyp_3954 : u ^ (c + 3) ≤ (q₀ : ℝ) := le_trans (pow_le_pow_right₀ hu1 (by omega)) hq
  have h_sqrt_le_hyp_30 : u ^ (c' + 1) ≤ (q₀ : ℝ) := le_trans (pow_le_pow_right₀ hu1 (by omega)) hq
  have polynomial_rings_eq_lem_1442 : (0 : ℝ) < q₀ := lt_of_lt_of_le (h_lt_hyp_156 _) hq
  set s : ℝ := 1 - 4 / u with hs
  have hs1 : s ≤ 1 := by rw [hs, h_step_hyp_22974]; linarith
  have det_eq_lem_132 : 1 / 2 ≤ s := by rw [hs, h_step_hyp_22974]; linarith
  have hs0 : 0 < s := by linarith
  have h_ne_zero_hyp_1066 : 0 < (q₀ : ℝ) * s := mul_pos polynomial_rings_eq_lem_1442 hs0
  have h_le_hyp_5178 : (q₀ : ℝ) / 2 ≤ q₀ * s := by
    have := mul_le_mul_of_nonneg_left det_eq_lem_132 polynomial_rings_eq_lem_1442.le
    linarith
  set v : ℝ := Real.log (q₀ * s) with core_arithmetic_eq_lem_15176
  have abs_sum_le_lem_246 : 0 ≤ v := Real.log_nonneg (by linarith [h_step_hyp_37632 (c' + 1)])
  have h_exp_hyp_168 : Real.exp v = q₀ * s := Real.exp_log h_ne_zero_hyp_1066
  have h_le_hyp_120 : v ≤ Real.log q₀ := by
    rw [core_arithmetic_eq_lem_15176, Real.log_mul polynomial_rings_eq_lem_1442.ne' hs0.ne']; linarith [Real.log_nonpos hs0.le hs1]
  set Lp : ℕ := ⌊v / η⌋₊ with hL
  have h_le_hyp_4022 : (Lp : ℝ) ≤ v / η := Nat.floor_le (div_nonneg abs_sum_le_lem_246 h_lt_hyp_1032.le)
  have val_fld_5668 : (Lp : ℝ) * η ≤ v := (le_div_iff₀ h_lt_hyp_1032).1 h_le_hyp_4022
  have hL2 : v < ((Lp : ℝ) + 1) * η := (div_lt_iff₀ h_lt_hyp_1032).1 (Nat.lt_floor_add_one _)
  have h_log_height_hyp_48 : v < (Lp : ℝ) * η + η := by rw [add_mul, one_mul] at hL2; exact hL2
  have mvpoly_poly_ideal_exists_lem_42 : Real.exp (Lp * η) ≤ q₀ * s := by rw [← h_exp_hyp_168]; exact Real.exp_le_exp.2 val_fld_5668
  have polynomial_rings_le_of_mvpoly_poly_lem_152 : (q₀ : ℝ) * (1 - 6 / u) ≤ Real.exp (Lp * η) := by
    have h1 : Real.exp (v + -η) ≤ Real.exp (Lp * η) := Real.exp_le_exp.2 (by linarith)
    have h2 : 1 - η ≤ Real.exp (-η) := by have := Real.add_one_le_exp (-η); linarith
    rw [Real.exp_add, h_exp_hyp_168] at h1
    have hs' : s = 1 - 4 * u⁻¹ := by rw [hs, h_step_hyp_22974]
    have h3 : 1 - 6 / u ≤ s * (1 - η) := by
      rw [mul_sub, mul_one, h_step_hyp_25458]; linarith [mul_le_of_le_one_left h_lt_hyp_1032.le hs1]
    have h4 : (q₀ : ℝ) * (s * (1 - η)) ≤ q₀ * s * Real.exp (-η) := by
      rw [← mul_assoc]; exact mul_le_mul_of_nonneg_left h2 h_ne_zero_hyp_1066.le
    calc (q₀ : ℝ) * (1 - 6 / u) ≤ q₀ * (s * (1 - η)) := mul_le_mul_of_nonneg_left h3 polynomial_rings_eq_lem_1442.le
      _ ≤ _ := h4
      _ ≤ _ := h1
  have h_le_hyp_1738 : (q₀ : ℝ) / 2 ≤ Real.exp (Lp * η) := by
    have h1 : (1 : ℝ) / 2 ≤ 1 - 6 / u := by rw [h_step_hyp_25458]; linarith
    have := mul_le_mul_of_nonneg_left h1 polynomial_rings_eq_lem_1442.le
    linarith
  set w : ℝ := Real.log (4 * u ^ (c + 2)) with hw
  have h_le_hyp_11948 : 1 ≤ 4 * u ^ (c + 2) := by linarith [h_step_hyp_37632 (c + 2)]
  have hw0 : 0 ≤ w := Real.log_nonneg h_le_hyp_11948
  have h_exp_hyp_132 : Real.exp w = 4 * u ^ (c + 2) := Real.exp_log (by linarith)
  set J : ℕ := ⌈w / η⌉₊ with matrix_eq_zero_lem_168
  have hJ1 : w ≤ (J : ℝ) * η := (div_le_iff₀ h_lt_hyp_1032).1 (Nat.le_ceil _)
  have hJ2 : (J : ℝ) * η < w + η := by
    have := Nat.ceil_lt_add_one (div_nonneg hw0 h_lt_hyp_1032.le)
    rw [← matrix_eq_zero_lem_168] at this
    have h := mul_lt_mul_of_pos_right this h_lt_hyp_1032
    rw [add_mul, div_mul_cancel₀ _ h_lt_hyp_1032.ne', one_mul] at h
    exact h
  set K : ℕ := Lp + J with hK
  have h_le_hyp_7728 : (K : ℝ) * η = Lp * η + J * η := by rw [hK]; push_cast; ring
  have hwv : w + 2 * η ≤ v := by
    have polynomial_rings_mem_of_mvpoly_poly_lem_170 : 2 * η ≤ Real.log 2 := by have := Real.log_two_gt_d9; linarith
    have h_dvd_hyp_98 : 4 * u ^ (c + 2) * 2 ≤ q₀ * s := by
      have h4 : u ^ (c + 3) = u ^ (c + 2) * u := pow_succ u (c + 2)
      have h5 := mul_le_mul_of_nonneg_left (show (16 : ℝ) ≤ u by linarith) (h_lt_hyp_156 (c + 2)).le
      linarith
    have h_step_hyp_11456 : Real.log (4 * u ^ (c + 2) * 2) ≤ v :=
      Real.log_le_log (by linarith [h_lt_hyp_156 (c + 2)]) h_dvd_hyp_98
    rw [Real.log_mul (by linarith [h_lt_hyp_156 (c + 2)] : (0 : ℝ) < 4 * u ^ (c + 2)).ne' (by norm_num)] at h_step_hyp_11456
    rw [hw]; linarith
  have h_le_hyp_7098 : J ≤ Lp := by
    have h1 : (J : ℝ) * η < (Lp : ℝ) * η := by linarith
    have h2 : (J : ℝ) < Lp := lt_of_mul_lt_mul_right h1 h_lt_hyp_1032.le
    exact_mod_cast h2.le
  refine ⟨η, Lp, K, h_lt_hyp_1032, h_le_hyp_1548, h_le_hyp_13782, h_mem_hyp_272, h_le_hyp_342, polynomial_rings_le_of_mvpoly_poly_lem_152, mvpoly_poly_ideal_exists_lem_42, ?_, ?_, ?_, ?_, by omega, ?_, ?_, ?_⟩
  ·
    have : s ≤ 1 - 1 / T := by rw [hs, h_step_hyp_22974, one_div]; linarith
    exact le_trans mvpoly_poly_ideal_exists_lem_42 (mul_le_mul_of_nonneg_left this polynomial_rings_eq_lem_1442.le)
  ·
    set r : ℝ := 1 - 6 / u with hr
    have hr0 : 0 < r := by rw [hr, h_step_hyp_25458]; linarith
    have hlr : Real.log (q₀ * r) ≤ Lp * η := by
      have := Real.log_le_log (mul_pos polynomial_rings_eq_lem_1442 hr0) polynomial_rings_le_of_mvpoly_poly_lem_152
      rwa [Real.log_exp] at this
    rw [Real.log_mul polynomial_rings_eq_lem_1442.ne' hr0.ne'] at hlr
    have hinv : r⁻¹ ≤ 1 + 7 * u⁻¹ := by
      have hmul : 1 ≤ r * (1 + 7 * u⁻¹) := by
        have e : (1 - 6 * u⁻¹) * (1 + 7 * u⁻¹) = 1 + u⁻¹ - 42 * (u⁻¹ * u⁻¹) := by ring
        have := mul_le_mul_of_nonneg_left h_le_hyp_7736 hui.le
        rw [hr, h_step_hyp_25458, e]; linarith
      calc r⁻¹ ≤ r⁻¹ * (r * (1 + 7 * u⁻¹)) := le_mul_of_one_le_right (inv_nonneg.2 hr0.le) hmul
        _ = 1 + 7 * u⁻¹ := by field_simp
    have := Real.one_sub_inv_le_log_of_pos hr0
    rw [h_step_hyp_7968]; linarith
  ·
    have h4 : u ^ (c' + 1) = u ^ c' * u := pow_succ u c'
    have h5 := mul_le_mul_of_nonneg_left (show (2 : ℝ) ≤ u by linarith) (h_lt_hyp_156 c').le
    linarith
  · linarith
  · have h1 : Real.exp (Lp * η + w) ≤ Real.exp (K * η) := Real.exp_le_exp.2 (by rw [h_le_hyp_7728]; linarith)
    rw [Real.exp_add, h_exp_hyp_132] at h1
    linarith
  · have h1 : Real.exp (K * η) ≤ Real.exp (v + w + η) := Real.exp_le_exp.2 (by rw [h_le_hyp_7728]; linarith)
    rw [Real.exp_add, Real.exp_add, h_exp_hyp_168, h_exp_hyp_132] at h1
    have he : Real.exp η ≤ 2 := by
      have h2 : η ≤ Real.log 2 := by have := Real.log_two_gt_d9; linarith
      calc Real.exp η ≤ Real.exp (Real.log 2) := Real.exp_le_exp.2 h2
        _ = 2 := Real.exp_log (by norm_num)
    have h_mem_hyp_1042 : (q₀ : ℝ) * s ≤ q₀ := mul_le_of_le_one_right polynomial_rings_eq_lem_1442.le hs1
    calc Real.exp (K * η) ≤ q₀ * s * (4 * u ^ (c + 2)) * Real.exp η := h1
      _ ≤ q₀ * (4 * u ^ (c + 2)) * 2 := by gcongr
      _ = 8 * u ^ (c + 2) * q₀ := by ring
  ·
    have hK2 : (K : ℝ) ≤ 2 * Lp := by exact_mod_cast (show K ≤ 2 * Lp by omega)
    have h_step_hyp_62280 : (Lp : ℝ) ≤ 50 * P * v := by rw [div_eq_mul_inv, h_mem_hyp_338] at h_le_hyp_4022; linarith
    have := mul_le_mul_of_nonneg_left h_le_hyp_120 (by linarith : (0 : ℝ) ≤ 100 * P)
    linarith

end AnalyticZeroFree.Field.Quantitative
