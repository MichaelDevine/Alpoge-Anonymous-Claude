module
public import Mathlib

@[expose] public section

noncomputable section
namespace aux_sym_9833.Field.AuxNs305

theorem exp_log_le_lem_55 (c c' : ℕ) {u T : ℝ} (hu : 200 ≤ u) (hT : 50 * u ^ (c' + 1) ≤ T) {q₀ : ℕ}
    (hq : u ^ (c + c' + 4) ≤ q₀) :
    ∃ (η : ℝ) (Lp K : ℕ), 0 < η ∧ η ≤ 1 / 50 ∧ η ≤ (u ^ c')⁻¹ ∧ η ≤ u⁻¹ ∧ T⁻¹ ≤ η ∧
      q₀ * (1 - 6 / u) ≤ Real.exp (Lp * η) ∧ Real.exp (Lp * η) ≤ q₀ * (1 - 4 / u) ∧
      Real.exp (Lp * η) ≤ q₀ * (1 - 1 / T) ∧ Real.log q₀ ≤ Lp * η + 7 / u ∧
      u ^ c' ≤ Real.exp (Lp * η) ∧ 2 ≤ Real.exp (Lp * η) ∧ K ≤ 2 * Lp ∧
      4 * u ^ (c + 2) * Real.exp (Lp * η) ≤ Real.exp (K * η) ∧
      Real.exp (K * η) ≤ 8 * u ^ (c + 2) * q₀ ∧ (K : ℝ) ≤ 100 * u ^ (c' + 1) * Real.log q₀ := by
  have hu1 : 1 ≤ u := by linarith
  have hu0 : 0 < u := by linarith
  have h_step_33229 : ∀ n : ℕ, 1 ≤ u ^ n := fun n => one_le_pow₀ hu1
  have h_step_4220 : ∀ n : ℕ, 0 < u ^ n := fun n => pow_pos hu0 n
  have hui : 0 < u⁻¹ := inv_pos.2 hu0
  have h_step_27685 : u⁻¹ ≤ 1 / 200 := by
    rw [show (1 : ℝ) / 200 = (200 : ℝ)⁻¹ by norm_num]; exact inv_anti₀ (by norm_num) hu
  have h_step_20352 : 4 / u = 4 * u⁻¹ := by ring
  have h_step_22523 : 6 / u = 6 * u⁻¹ := by ring
  have h_step_7000 : 7 / u = 7 * u⁻¹ := by ring
  set P : ℝ := u ^ (c' + 1) with hP
  have hP0 : 0 < P := h_step_4220 (c' + 1)
  set η : ℝ := (50 * P)⁻¹ with hη
  have hP1 : u ^ c' ≤ P := pow_le_pow_right₀ hu1 (Nat.le_succ c')
  have hP2 : u ≤ P := by
    calc u = u ^ 1 := (pow_one u).symm
      _ ≤ P := pow_le_pow_right₀ hu1 (by omega)
  have h_step_25833 : 0 < η := inv_pos.2 (by linarith)
  have h_step_5704 : η ≤ 1 / 50 := by
    rw [hη, show (1 : ℝ) / 50 = (50 : ℝ)⁻¹ by norm_num]
    exact inv_anti₀ (by norm_num) (by linarith [h_step_33229 (c' + 1)])
  have h_step_49961 : η ≤ (u ^ c')⁻¹ := by
    rw [hη]; exact inv_anti₀ (h_step_4220 c') (by linarith)
  have h_step_2896 : η ≤ u⁻¹ := by
    rw [hη]; exact inv_anti₀ hu0 (by linarith)
  have h_step_1213 : T⁻¹ ≤ η := by
    rw [hη]; exact inv_anti₀ (by linarith) hT
  have h_step_3894 : η⁻¹ = 50 * P := by rw [hη, inv_inv]
  have h_step_22354 : u ^ (c + 3) ≤ (q₀ : ℝ) := le_trans (pow_le_pow_right₀ hu1 (by omega)) hq
  have h_step_18138 : u ^ (c' + 1) ≤ (q₀ : ℝ) := le_trans (pow_le_pow_right₀ hu1 (by omega)) hq
  have aux_sym_2439 : (0 : ℝ) < q₀ := lt_of_lt_of_le (h_step_4220 _) hq
  set s : ℝ := 1 - 4 / u with hs
  have hs1 : s ≤ 1 := by rw [hs, h_step_20352]; linarith
  have aux_sym_4074 : 1 / 2 ≤ s := by rw [hs, h_step_20352]; linarith
  have hs0 : 0 < s := by linarith
  have h_step_29278 : 0 < (q₀ : ℝ) * s := mul_pos aux_sym_2439 hs0
  have h_step_18582 : (q₀ : ℝ) / 2 ≤ q₀ * s := by
    have := mul_le_mul_of_nonneg_left aux_sym_4074 aux_sym_2439.le
    linarith
  set v : ℝ := Real.log (q₀ * s) with aux_sym_6589
  have aux_sym_10642 : 0 ≤ v := Real.log_nonneg (by linarith [h_step_33229 (c' + 1)])
  have h_step_49342 : Real.exp v = q₀ * s := Real.exp_log h_step_29278
  have h_step_508 : v ≤ Real.log q₀ := by
    rw [aux_sym_6589, Real.log_mul aux_sym_2439.ne' hs0.ne']; linarith [Real.log_nonpos hs0.le hs1]
  set Lp : ℕ := ⌊v / η⌋₊ with hL
  have h_step_14704 : (Lp : ℝ) ≤ v / η := Nat.floor_le (div_nonneg aux_sym_10642 h_step_25833.le)
  have aux_sym_9303 : (Lp : ℝ) * η ≤ v := (le_div_iff₀ h_step_25833).1 h_step_14704
  have hL2 : v < ((Lp : ℝ) + 1) * η := (div_lt_iff₀ h_step_25833).1 (Nat.lt_floor_add_one _)
  have h_step_27117 : v < (Lp : ℝ) * η + η := by rw [add_mul, one_mul] at hL2; exact hL2
  have aux_sym_10764 : Real.exp (Lp * η) ≤ q₀ * s := by rw [← h_step_49342]; exact Real.exp_le_exp.2 aux_sym_9303
  have aux_sym_8976 : (q₀ : ℝ) * (1 - 6 / u) ≤ Real.exp (Lp * η) := by
    have h1 : Real.exp (v + -η) ≤ Real.exp (Lp * η) := Real.exp_le_exp.2 (by linarith)
    have h2 : 1 - η ≤ Real.exp (-η) := by have := Real.add_one_le_exp (-η); linarith
    rw [Real.exp_add, h_step_49342] at h1
    have hs' : s = 1 - 4 * u⁻¹ := by rw [hs, h_step_20352]
    have h3 : 1 - 6 / u ≤ s * (1 - η) := by
      rw [mul_sub, mul_one, h_step_22523]; linarith [mul_le_of_le_one_left h_step_25833.le hs1]
    have h4 : (q₀ : ℝ) * (s * (1 - η)) ≤ q₀ * s * Real.exp (-η) := by
      rw [← mul_assoc]; exact mul_le_mul_of_nonneg_left h2 h_step_29278.le
    calc (q₀ : ℝ) * (1 - 6 / u) ≤ q₀ * (s * (1 - η)) := mul_le_mul_of_nonneg_left h3 aux_sym_2439.le
      _ ≤ _ := h4
      _ ≤ _ := h1
  have h_step_6520 : (q₀ : ℝ) / 2 ≤ Real.exp (Lp * η) := by
    have h1 : (1 : ℝ) / 2 ≤ 1 - 6 / u := by rw [h_step_22523]; linarith
    have := mul_le_mul_of_nonneg_left h1 aux_sym_2439.le
    linarith
  set w : ℝ := Real.log (4 * u ^ (c + 2)) with hw
  have h_step_42878 : 1 ≤ 4 * u ^ (c + 2) := by linarith [h_step_33229 (c + 2)]
  have hw0 : 0 ≤ w := Real.log_nonneg h_step_42878
  have h_step_42599 : Real.exp w = 4 * u ^ (c + 2) := Real.exp_log (by linarith)
  set J : ℕ := ⌈w / η⌉₊ with aux_sym_5952
  have hJ1 : w ≤ (J : ℝ) * η := (div_le_iff₀ h_step_25833).1 (Nat.le_ceil _)
  have hJ2 : (J : ℝ) * η < w + η := by
    have := Nat.ceil_lt_add_one (div_nonneg hw0 h_step_25833.le)
    rw [← aux_sym_5952] at this
    have h := mul_lt_mul_of_pos_right this h_step_25833
    rw [add_mul, div_mul_cancel₀ _ h_step_25833.ne', one_mul] at h
    exact h
  set K : ℕ := Lp + J with hK
  have h_step_27655 : (K : ℝ) * η = Lp * η + J * η := by rw [hK]; push_cast; ring
  have hwv : w + 2 * η ≤ v := by
    have aux_sym_7560 : 2 * η ≤ Real.log 2 := by have := Real.log_two_gt_d9; linarith
    have h_step_21241 : 4 * u ^ (c + 2) * 2 ≤ q₀ * s := by
      have h4 : u ^ (c + 3) = u ^ (c + 2) * u := pow_succ u (c + 2)
      have h5 := mul_le_mul_of_nonneg_left (show (16 : ℝ) ≤ u by linarith) (h_step_4220 (c + 2)).le
      linarith
    have h_step_10053 : Real.log (4 * u ^ (c + 2) * 2) ≤ v :=
      Real.log_le_log (by linarith [h_step_4220 (c + 2)]) h_step_21241
    rw [Real.log_mul (by linarith [h_step_4220 (c + 2)] : (0 : ℝ) < 4 * u ^ (c + 2)).ne' (by norm_num)] at h_step_10053
    rw [hw]; linarith
  have h_step_25441 : J ≤ Lp := by
    have h1 : (J : ℝ) * η < (Lp : ℝ) * η := by linarith
    have h2 : (J : ℝ) < Lp := lt_of_mul_lt_mul_right h1 h_step_25833.le
    exact_mod_cast h2.le
  refine ⟨η, Lp, K, h_step_25833, h_step_5704, h_step_49961, h_step_2896, h_step_1213, aux_sym_8976, aux_sym_10764, ?_, ?_, ?_, ?_, by omega, ?_, ?_, ?_⟩
  ·
    have : s ≤ 1 - 1 / T := by rw [hs, h_step_20352, one_div]; linarith
    exact le_trans aux_sym_10764 (mul_le_mul_of_nonneg_left this aux_sym_2439.le)
  ·
    set r : ℝ := 1 - 6 / u with hr
    have hr0 : 0 < r := by rw [hr, h_step_22523]; linarith
    have hlr : Real.log (q₀ * r) ≤ Lp * η := by
      have := Real.log_le_log (mul_pos aux_sym_2439 hr0) aux_sym_8976
      rwa [Real.log_exp] at this
    rw [Real.log_mul aux_sym_2439.ne' hr0.ne'] at hlr
    have hinv : r⁻¹ ≤ 1 + 7 * u⁻¹ := by
      have hmul : 1 ≤ r * (1 + 7 * u⁻¹) := by
        have e : (1 - 6 * u⁻¹) * (1 + 7 * u⁻¹) = 1 + u⁻¹ - 42 * (u⁻¹ * u⁻¹) := by ring
        have := mul_le_mul_of_nonneg_left h_step_27685 hui.le
        rw [hr, h_step_22523, e]; linarith
      calc r⁻¹ ≤ r⁻¹ * (r * (1 + 7 * u⁻¹)) := le_mul_of_one_le_right (inv_nonneg.2 hr0.le) hmul
        _ = 1 + 7 * u⁻¹ := by field_simp
    have := Real.one_sub_inv_le_log_of_pos hr0
    rw [h_step_7000]; linarith
  ·
    have h4 : u ^ (c' + 1) = u ^ c' * u := pow_succ u c'
    have h5 := mul_le_mul_of_nonneg_left (show (2 : ℝ) ≤ u by linarith) (h_step_4220 c').le
    linarith
  · linarith
  · have h1 : Real.exp (Lp * η + w) ≤ Real.exp (K * η) := Real.exp_le_exp.2 (by rw [h_step_27655]; linarith)
    rw [Real.exp_add, h_step_42599] at h1
    linarith
  · have h1 : Real.exp (K * η) ≤ Real.exp (v + w + η) := Real.exp_le_exp.2 (by rw [h_step_27655]; linarith)
    rw [Real.exp_add, Real.exp_add, h_step_49342, h_step_42599] at h1
    have he : Real.exp η ≤ 2 := by
      have h2 : η ≤ Real.log 2 := by have := Real.log_two_gt_d9; linarith
      calc Real.exp η ≤ Real.exp (Real.log 2) := Real.exp_le_exp.2 h2
        _ = 2 := Real.exp_log (by norm_num)
    have h_step_12916 : (q₀ : ℝ) * s ≤ q₀ := mul_le_of_le_one_right aux_sym_2439.le hs1
    calc Real.exp (K * η) ≤ q₀ * s * (4 * u ^ (c + 2)) * Real.exp η := h1
      _ ≤ q₀ * (4 * u ^ (c + 2)) * 2 := by gcongr
      _ = 8 * u ^ (c + 2) * q₀ := by ring
  ·
    have hK2 : (K : ℝ) ≤ 2 * Lp := by exact_mod_cast (show K ≤ 2 * Lp by omega)
    have h_step_55136 : (Lp : ℝ) ≤ 50 * P * v := by rw [div_eq_mul_inv, h_step_3894] at h_step_14704; linarith
    have := mul_le_mul_of_nonneg_left h_step_508 (by linarith : (0 : ℝ) ≤ 100 * P)
    linarith

end aux_sym_9833.Field.AuxNs305
