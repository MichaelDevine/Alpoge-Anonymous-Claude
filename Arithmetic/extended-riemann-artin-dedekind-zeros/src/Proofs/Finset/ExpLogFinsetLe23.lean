module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

@[expose] public section

noncomputable section

namespace aux_sym_10207.AuxNs1824.AuxNs5669

theorem exp_le_lem_171 {E : ℝ} (hE : 2 ≤ E) : 7 ≤ Real.exp E := by
  have h1 := Real.sum_le_exp_of_nonneg (x := 2) (by norm_num) 6
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h1
  norm_num at h1
  have h3 : Real.exp 2 ≤ Real.exp E := Real.exp_le_exp.mpr hE
  linarith

theorem log_le_of_exp_lem_13 {G E aux_sym_9065 R' aux_sym_10112 aux_sym_2246 : ℝ} {K : ℕ} (hG : Real.exp E = G) (hE : 2 ≤ E) (aux_sym_2752 : 1 ≤ aux_sym_2246)
    (aux_sym_10160 : 1 ≤ aux_sym_9065) (h_step_52163 : aux_sym_9065 ≤ G) (hR' : 1 ≤ R') (h_step_4626 : R' ≤ G ^ 2) (hB : 0 ≤ aux_sym_10112) (h_step_27561 : aux_sym_10112 ≤ G) :
    aux_sym_2246 * aux_sym_9065 ^ 2 * R' * (aux_sym_10112 + 1 + Real.log (2 * R' * (1 + 2 * K * (4 * G ^ 7)) /
      (((K : ℝ) + 1) ^ 8 * G ^ 80)⁻¹)) ^ 2 ≤ 10 ^ 4 * aux_sym_2246 * G ^ 6 * (1 + Real.log ((K : ℝ) + 1)) ^ 2 := by
  have aux_sym_7004 : 7 ≤ G := hG ▸ exp_le_lem_171 hE
  have h_step_41509 : 0 < G := by linarith
  have h_step_52749 : E ≤ G := by have := Real.add_one_le_exp E; linarith
  have h_step_46111 : Real.log G = E := by rw [← hG, Real.log_exp]
  have h_step_21385 : (0 : ℝ) ≤ K := Nat.cast_nonneg K
  have hK1 : (1 : ℝ) ≤ K + 1 := by linarith
  have hℓ : 0 ≤ Real.log ((K : ℝ) + 1) := Real.log_nonneg hK1
  have h_step_39025 : 0 < G ^ 7 := pow_pos h_step_41509 7
  have hmid : 0 ≤ 2 * (K : ℝ) * (4 * G ^ 7) := by positivity
  have hX : 2 * R' * (1 + 2 * (K : ℝ) * (4 * G ^ 7)) / (((K : ℝ) + 1) ^ 8 * G ^ 80)⁻¹ =
      2 * R' * (1 + 2 * (K : ℝ) * (4 * G ^ 7)) * (((K : ℝ) + 1) ^ 8 * G ^ 80) := div_inv_eq_mul _ _
  rw [hX]
  have hX1 : 1 ≤ 2 * R' * (1 + 2 * (K : ℝ) * (4 * G ^ 7)) * (((K : ℝ) + 1) ^ 8 * G ^ 80) :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (by linarith) (by linarith))
      (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hK1) (one_le_pow₀ (by linarith)))
  have h_step_53387 : 2 * R' * (1 + 2 * (K : ℝ) * (4 * G ^ 7)) * (((K : ℝ) + 1) ^ 8 * G ^ 80) ≤
      16 * ((K : ℝ) + 1) ^ 9 * G ^ 89 := by
    have h1 : 1 + 2 * (K : ℝ) * (4 * G ^ 7) ≤ 8 * G ^ 7 * ((K : ℝ) + 1) := by
      have : (1 : ℝ) ≤ G ^ 7 := one_le_pow₀ (by linarith)
      nlinarith
    calc 2 * R' * (1 + 2 * (K : ℝ) * (4 * G ^ 7)) * (((K : ℝ) + 1) ^ 8 * G ^ 80)
        ≤ 2 * G ^ 2 * (8 * G ^ 7 * ((K : ℝ) + 1)) * (((K : ℝ) + 1) ^ 8 * G ^ 80) :=
          mul_le_mul_of_nonneg_right (mul_le_mul (by linarith) h1 (by linarith) (by positivity))
            (by positivity)
      _ = 16 * ((K : ℝ) + 1) ^ 9 * G ^ 89 := by ring
  have h_step_19400 : Real.log (2 * R' * (1 + 2 * (K : ℝ) * (4 * G ^ 7)) * (((K : ℝ) + 1) ^ 8 * G ^ 80)) ≤
      15 + 9 * Real.log ((K : ℝ) + 1) + 89 * E := by
    calc _ ≤ Real.log (16 * ((K : ℝ) + 1) ^ 9 * G ^ 89) := Real.log_le_log (by linarith) h_step_53387
      _ = Real.log 16 + 9 * Real.log ((K : ℝ) + 1) + 89 * E := by
        rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by norm_num) (by positivity),
          Real.log_pow, Real.log_pow, h_step_46111]
        push_cast; ring
      _ ≤ 15 + 9 * Real.log ((K : ℝ) + 1) + 89 * E := by
        have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 16 by norm_num); linarith
  have h_step_46413 := Real.log_nonneg hX1
  have hB0 : 0 ≤ aux_sym_10112 + 1 + Real.log (2 * R' * (1 + 2 * (K : ℝ) * (4 * G ^ 7)) *
      (((K : ℝ) + 1) ^ 8 * G ^ 80)) := by linarith
  have h_step_50523 : aux_sym_10112 + 1 + Real.log (2 * R' * (1 + 2 * (K : ℝ) * (4 * G ^ 7)) *
      (((K : ℝ) + 1) ^ 8 * G ^ 80)) ≤ 93 * G * (1 + Real.log ((K : ℝ) + 1)) := by
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ G - 1) hℓ]
  have hc : aux_sym_2246 * aux_sym_9065 ^ 2 * R' ≤ aux_sym_2246 * G ^ 4 := by
    have h1 : aux_sym_9065 ^ 2 ≤ G ^ 2 := pow_le_pow_left₀ (by linarith) h_step_52163 2
    have h2 : aux_sym_9065 ^ 2 * R' ≤ G ^ 2 * G ^ 2 := mul_le_mul h1 h_step_4626 (by linarith) (by positivity)
    calc aux_sym_2246 * aux_sym_9065 ^ 2 * R' = aux_sym_2246 * (aux_sym_9065 ^ 2 * R') := by ring
      _ ≤ aux_sym_2246 * (G ^ 2 * G ^ 2) := mul_le_mul_of_nonneg_left          h2 (by linarith)
      _ = aux_sym_2246 * G ^ 4 := by ring
  have hsq := pow_le_pow_left₀ hB0 h_step_50523 2
  have aux_sym_9176 : 0 ≤ aux_sym_2246 * G ^ 6 * (1 + Real.log ((K : ℝ) + 1)) ^ 2 :=
    mul_nonneg (mul_nonneg (by linarith) (by positivity)) (by positivity)
  calc _ ≤ aux_sym_2246 * G ^ 4 * (93 * G * (1 + Real.log ((K : ℝ) + 1))) ^ 2 :=
        mul_le_mul hc hsq (sq_nonneg _) (mul_nonneg (by linarith) (by positivity))
    _ = 8649 * (aux_sym_2246 * G ^ 6 * (1 + Real.log ((K : ℝ) + 1)) ^ 2) := by ring
    _ ≤ 10 ^ 4 * (aux_sym_2246 * G ^ 6 * (1 + Real.log ((K : ℝ) + 1)) ^ 2) :=
        mul_le_mul_of_nonneg_right (by norm_num) aux_sym_9176
    _ = _ := by ring

theorem log_le_lem_572 {G aux_sym_2246 H : ℝ} {K : ℕ} (hG : 7 ≤ G) (aux_sym_2752 : 1 ≤ aux_sym_2246)
    (hH : H = 10 ^ 4 * aux_sym_2246 * G ^ 7 * (1 + Real.log ((K : ℝ) + 1)) ^ 2) :
    0 ≤ 4 * G * (H + 1) * (2 * G ^ 2) * (4 * G ^ 7) / (10 ^ 6 * G ^ 13)⁻¹ ^ 4 ∧
      4 * G * (H + 1) * (2 * G ^ 2) * (4 * G ^ 7) / (10 ^ 6 * G ^ 13)⁻¹ ^ 4 ≤
        10 ^ 30 * aux_sym_2246 * G ^ 69 * (1 + Real.log ((K : ℝ) + 1)) ^ 2 := by
  have h_step_41509 : 0 < G := by linarith
  have aux_sym_9176 : 0 < aux_sym_2246 := by linarith
  have hK1 : (1 : ℝ) ≤ K + 1 := by have := Nat.cast_nonneg (α := ℝ) K; linarith
  have hℓ : 0 ≤ Real.log ((K : ℝ) + 1) := Real.log_nonneg hK1
  have hL : 4 * G * (H + 1) * (2 * G ^ 2) * (4 * G ^ 7) / (10 ^ 6 * G ^ 13)⁻¹ ^ 4 =
      32 * 10 ^ 24 * G ^ 62 * (H + 1) := by
    rw [inv_pow, div_inv_eq_mul]; ring
  have aux_sym_9572 : 1 ≤ 10 ^ 4 * aux_sym_2246 * G ^ 7 * (1 + Real.log ((K : ℝ) + 1)) ^ 2 :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (by norm_num) aux_sym_2752) (one_le_pow₀ (by linarith)))
      (one_le_pow₀ (by linarith))
  have h_step_8519 : 0 ≤ H := by rw [hH]; linarith
  have h_step_6656 : H + 1 ≤ 2 * (10 ^ 4 * aux_sym_2246 * G ^ 7 * (1 + Real.log ((K : ℝ) + 1)) ^ 2) := by
    rw [hH]; linarith
  rw [hL]
  refine ⟨by positivity, ?_⟩
  calc 32 * 10 ^ 24 * G ^ 62 * (H + 1)
      ≤ 32 * 10 ^ 24 * G ^ 62 * (2 * (10 ^ 4 * aux_sym_2246 * G ^ 7 * (1 + Real.log ((K : ℝ) + 1)) ^ 2)) :=
        mul_le_mul_of_nonneg_left h_step_6656 (by positivity)
    _ = 64 * 10 ^ 28 * (aux_sym_2246 * G ^ 69 * (1 + Real.log ((K : ℝ) + 1)) ^ 2) := by ring
    _ ≤ 10 ^ 30 * (aux_sym_2246 * G ^ 69 * (1 + Real.log ((K : ℝ) + 1)) ^ 2) :=
        mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
    _ = _ := by ring

theorem aux_lem_33320 {G A h_step_52365 δ κ : ℝ} {K : ℕ} (hG : 7 ≤ G) (hA : 1 ≤ A) (h_step_26352 : A ≤ G)
    (hδ1 : h_step_52365 = (((K : ℝ) + 1) ^ 8 * G ^ 80)⁻¹) (hδ : 0 ≤ δ) (h_step_9427 : δ ≤ h_step_52365)
    (hκ : κ = A * δ * (4 * G ^ 7)) :
    0 ≤ κ ∧ κ ≤ (((K : ℝ) + 1) ^ 8)⁻¹ ∧ (10 ^ 6 * G ^ 13)⁻¹ ^ 4 + 2 * κ ≤ ((200 * G ^ 9)⁻¹) ^ 4 ∧
      h_step_52365 ≤ G⁻¹ ∧ h_step_52365 ≤ 1 ∧ 0 < h_step_52365 := by
  have h_step_41509 : 0 < G := by linarith
  have hK1 : (1 : ℝ) ≤ K + 1 := by have := Nat.cast_nonneg (α := ℝ) K; linarith
  have hK0 : (0 : ℝ) < K + 1 := by linarith
  have hP : (1 : ℝ) ≤ ((K : ℝ) + 1) ^ 8 := one_le_pow₀ hK1
  have h_step_54572 : 0 < G ^ 80 := pow_pos h_step_41509 80
  have h_step_26062 : 0 < h_step_52365 := by rw [hδ1]; positivity
  have h_step_19304 : h_step_52365 ≤ (G ^ 80)⁻¹ := by
    rw [hδ1]; exact inv_anti₀ h_step_54572 (le_mul_of_one_le_left h_step_54572.le hP)
  have h_step_18762 : G ≤ G ^ 80 := le_self_pow₀ (by linarith) (by norm_num)
  have h_step_22537 : h_step_52365 ≤ G⁻¹ := h_step_19304.trans (inv_anti₀ h_step_41509 h_step_18762)
  have h_step_50995 : h_step_52365 ≤ 1 := h_step_22537.trans (inv_le_one_of_one_le₀ (by linarith))
  have h_step_18868 : 0 ≤ κ := by rw [hκ]; exact mul_nonneg (mul_nonneg (by linarith) hδ) (by positivity)
  have h_step_9480 : κ ≤ 4 * G ^ 8 * h_step_52365 := by
    rw [hκ]
    calc A * δ * (4 * G ^ 7) ≤ G * h_step_52365 * (4 * G ^ 7) :=
          mul_le_mul_of_nonneg_right (mul_le_mul h_step_26352 h_step_9427 hδ h_step_41509.le) (by positivity)
      _ = 4 * G ^ 8 * h_step_52365 := by ring
  have h_step_21241 : G ^ 8 * (G ^ 8)⁻¹ = 1 := mul_inv_cancel₀ (by positivity)
  have h_step_33155 : 4 * G ^ 8 * (G ^ 80)⁻¹ = 4 * (G ^ 72)⁻¹ := by
    calc 4 * G ^ 8 * (G ^ 80)⁻¹ = 4 * (G ^ 8 * (G ^ 8)⁻¹) * (G ^ 72)⁻¹ := by
          rw [show G ^ 80 = G ^ 8 * G ^ 72 by ring, mul_inv]; ring
      _ = 4 * (G ^ 72)⁻¹ := by rw [h_step_21241]; ring
  have h_step_33873 : (4 : ℝ) ≤ G ^ 72 :=
    (by linarith : (4 : ℝ) ≤ G).trans (le_self_pow₀ (by linarith) (by norm_num))
  have h_step_1600 : 4 * (G ^ 72)⁻¹ ≤ 1 := by
    rw [← div_eq_mul_inv, div_le_one (by positivity)]; exact h_step_33873
  have h_step_48330 : κ ≤ (((K : ℝ) + 1) ^ 8)⁻¹ := by
    calc κ ≤ 4 * G ^ 8 * h_step_52365 := h_step_9480
      _ = (((K : ℝ) + 1) ^ 8)⁻¹ * (4 * G ^ 8 * (G ^ 80)⁻¹) := by rw [hδ1, mul_inv]; ring
      _ = (((K : ℝ) + 1) ^ 8)⁻¹ * (4 * (G ^ 72)⁻¹) := by rw [h_step_33155]
      _ ≤ (((K : ℝ) + 1) ^ 8)⁻¹ * 1 := mul_le_mul_of_nonneg_left h_step_1600 (by positivity)
      _ = _ := mul_one _
  have h_step_52158 : 2 * κ ≤ 8 * (G ^ 72)⁻¹ := by
    have h4 : 4 * G ^ 8 * h_step_52365 ≤ 4 * G ^ 8 * (G ^ 80)⁻¹ :=
      mul_le_mul_of_nonneg_left h_step_19304 (by positivity)
    rw [h_step_33155] at h4; linarith
  have ha : (10 ^ 6 * G ^ 13)⁻¹ ^ 4 = (10 ^ 24 * G ^ 52)⁻¹ := by rw [inv_pow]; congr 1; ring
  have hb : ((200 * G ^ 9)⁻¹) ^ 4 = (1600000000 : ℝ)⁻¹ * (G ^ 36)⁻¹ := by
    rw [inv_pow, ← mul_inv]; congr 1; ring
  have hu : (G ^ 72)⁻¹ ≤ ((7 : ℝ) ^ 36)⁻¹ * (G ^ 36)⁻¹ := by
    rw [show G ^ 72 = G ^ 36 * G ^ 36 by ring, mul_inv]
    exact mul_le_mul_of_nonneg_right (inv_anti₀ (by positivity) (pow_le_pow_left₀ (by norm_num) hG 36))
      (by positivity)
  have hA' : (10 ^ 24 * G ^ 52)⁻¹ ≤ (10 ^ 24 : ℝ)⁻¹ * (G ^ 36)⁻¹ := by
    rw [mul_inv]
    exact mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity)
      (pow_le_pow_right₀ (by linarith) (by norm_num))) (by positivity)
  have hu0 : 0 ≤ (G ^ 36)⁻¹ := by positivity
  have hnum : (10 ^ 24 : ℝ)⁻¹ + 8 * ((7 : ℝ) ^ 36)⁻¹ ≤ (1600000000 : ℝ)⁻¹ := by norm_num
  have aux_sym_8200 := mul_le_mul_of_nonneg_right hnum hu0
  refine ⟨h_step_18868, h_step_48330, ?_, h_step_22537, h_step_50995, h_step_26062⟩
  rw [ha, hb]
  nlinarith

theorem aux_sym_2272 {G : ℝ} (hG : 7 ≤ G) :
    (10 ^ 6 * G ^ 13)⁻¹ ^ 4 ≤ ((100 * G ^ 3)⁻¹ / (40 * (4 * G) * (2 * G ^ 2) * (4 * G ^ 7))) ^ 4 := by
  have h_step_41509 : 0 < G := by linarith
  have h : (10 ^ 6 * G ^ 13)⁻¹ ≤ (100 * G ^ 3)⁻¹ / (40 * (4 * G) * (2 * G ^ 2) * (4 * G ^ 7)) := by
    rw [div_eq_mul_inv, ← mul_inv,
      show 100 * G ^ 3 * (40 * (4 * G) * (2 * G ^ 2) * (4 * G ^ 7)) = 128000 * G ^ 13 by ring]
    exact inv_anti₀ (by positivity)
      (mul_le_mul_of_nonneg_right (by norm_num) (by positivity))
  exact pow_le_pow_left₀ (by positivity) h 4

theorem aux_le_lem_3663 {X κ : ℝ} {K : ℕ} (hX : 0 ≤ X) (hκ : 0 ≤ κ) (h_step_24181 : κ ≤ (((K : ℝ) + 1) ^ 8)⁻¹)
    (hK : 152 * X ^ (152 : ℝ) ≤ K) : 152 * X ^ (152 : ℝ) * (((K : ℝ) + 1) * κ ^ (1 / 4 : ℝ)) ≤ 1 := by
  have h_step_21385 : (0 : ℝ) ≤ K := Nat.cast_nonneg K
  have hK0 : (0 : ℝ) < K + 1 := by linarith
  have hk : κ ^ (1 / 4 : ℝ) ≤ (((K : ℝ) + 1) ^ 2)⁻¹ := by
    have he : (((K : ℝ) + 1) ^ 8)⁻¹ = ((((K : ℝ) + 1) ^ 2)⁻¹) ^ ((4 : ℕ) : ℝ) := by
      rw [Real.rpow_natCast, inv_pow, ← pow_mul]
    calc κ ^ (1 / 4 : ℝ) ≤ ((((K : ℝ) + 1) ^ 8)⁻¹) ^ (1 / 4 : ℝ) :=
          Real.rpow_le_rpow hκ h_step_24181 (by norm_num)
      _ = (((K : ℝ) + 1) ^ 2)⁻¹ := by
          rw [he, ← Real.rpow_mul (by positivity)]; norm_num
  have hY : 0 ≤ 152 * X ^ (152 : ℝ) := mul_nonneg (by norm_num) (Real.rpow_nonneg hX _)
  have hR : 0 ≤ ((K : ℝ) + 1) * κ ^ (1 / 4 : ℝ) := mul_nonneg hK0.le (Real.rpow_nonneg hκ _)
  calc 152 * X ^ (152 : ℝ) * (((K : ℝ) + 1) * κ ^ (1 / 4 : ℝ))
      ≤ (K : ℝ) * (((K : ℝ) + 1) * (((K : ℝ) + 1) ^ 2)⁻¹) :=
        mul_le_mul hK (mul_le_mul_of_nonneg_left hk hK0.le) hR h_step_21385
    _ = (K : ℝ) / ((K : ℝ) + 1) := by field_simp
    _ ≤ 1 := by rw [div_le_one hK0]; linarith

theorem aux_sym_4947 {G E aux_sym_2246 c c₀ L : ℝ} {K : ℕ} (hG : Real.exp E = G) (hE : 2 ≤ E) (aux_sym_2752 : 1 ≤ aux_sym_2246)
    (hc : 1 ≤ c) (hcc : c ≤ c₀) (hL : L ≤ 2 * K * (4 * G ^ 7))
    (hK : 10 ^ 30 * aux_sym_2246 * G ^ 69 * ((K : ℝ) + 1) ≤ Real.exp (E ^ c * c)) :
    L ≤ Real.exp (E ^ c₀ * c₀) := by
  have aux_sym_7004 : 7 ≤ G := hG ▸ exp_le_lem_171 hE
  have h_step_41509 : 0 < G := by linarith
  have h_step_21385 : (0 : ℝ) ≤ K := Nat.cast_nonneg K
  have h_step_3366 : G ^ 7 ≤ G ^ 69 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have h2 : (K : ℝ) * G ^ 7 ≤ ((K : ℝ) + 1) * G ^ 69 :=
    mul_le_mul (by linarith) h_step_3366 (by positivity) (by linarith)
  have h3 : 0 ≤ ((K : ℝ) + 1) * G ^ 69 := by positivity
  have h4 := mul_le_mul_of_nonneg_right (show (8 : ℝ) ≤ 10 ^ 30 * aux_sym_2246 by nlinarith) h3
  have h5 : 2 * (K : ℝ) * (4 * G ^ 7) ≤ 10 ^ 30 * aux_sym_2246 * G ^ 69 * ((K : ℝ) + 1) := by nlinarith
  have aux_sym_10106 : E ^ c * c ≤ E ^ c₀ * c₀ :=
    mul_le_mul (Real.rpow_le_rpow_of_exponent_le (by linarith) hcc) hcc (by linarith)
      (Real.rpow_nonneg (by linarith) _)
  exact hL.trans (h5.trans (hK.trans (Real.exp_le_exp.mpr aux_sym_10106)))

end aux_sym_10207.AuxNs1824.AuxNs5669
