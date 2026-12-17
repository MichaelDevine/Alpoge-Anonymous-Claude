module
public import Proofs.Measure.MeasureLogSqrt9

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_10207.AuxNs5455.AuxNs2853
open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs207 aux_sym_10207.aux_sym_5838 aux_sym_10207.AuxNs4777 aux_sym_10207.AuxNs5455


theorem log_sqrt_le_lem_47 (aux_sym_9065 : ℕ) (c c₁ Θ T h η M N len ϖ o k t : ℝ)
    (hc₁ : (4 * aux_sym_9065 + 20 : ℝ) ≤ c₁) (hc : (1000000 : ℝ) * aux_sym_9065 + 1000000 * c₁ + 1000000 ≤ c)
    (hΘ : 10 ^ 9 ≤ Θ) (hT : 10 ^ 5000 ≤ T) (h_step_41210 : Θ ^ c ≤ T) (aux_sym_7601 : Θ ≤ T) (h_step_6216 : T ≤ h)
    (h_step_54424 : T ^ 30 ≤ h) (h_step_25833 : 0 < η) (hη : η ≤ Θ ^ (-c)) (h_step_6475 : 0 ≤ o) (ho : o ≤ Θ ^ (-(c / 243)))
    (hM : 2 ≤ M) (aux_sym_6804 : 0 ≤ N) (hN : N ≤ 2 * Θ) (h_step_17229 : 0 ≤ len) (hl : len ≤ N)
    (aux_sym_6142 : 0 ≤ k) (hk : k ≤ 2 * ((Θ ^ 4) ^ aux_sym_9065 * Θ ^ 20)) (h_step_47700 : 0 ≤ ϖ) (hϖ : ϖ ≤ Θ ^ (-(c / 10)))
    (aux_sym_9449 : 0 ≤ t) (ht : t ≤ 2 * h / Θ ^ (4 * aux_sym_9065 + 10))
    (B : ℝ) (hB : B = 2 * h * Θ ^ 10 * (Θ ^ (-c₁) / 4 + Real.sqrt ϖ + η ^ (1 / 4 : ℝ) + Real.sqrt o) + t +
      Real.sqrt (k * (2 * h * Θ ^ 10) * h * ϖ) + (2 * h * Θ ^ 10 + h) * T ^ (-(1 / 300 : ℝ)))
    (X : ℝ) (h_step_37235 : X = (T ^ 2) ^ 6 * Real.log ((h * T) ^ 3)) :
    0 ≤ M * (Θ ^ 4) ^ aux_sym_9065 * B + 200 * (T ^ 2) ^ 6 * Real.log ((h * T) ^ 3) ∧
    N * (M * (Θ ^ 4) ^ aux_sym_9065 * B + 200 * (T ^ 2) ^ 6 * Real.log ((h * T) ^ 3)) + (len + 2) * X ≤
      h * M / (100 * Θ) ∧
    N * ((Θ ^ 4) ^ aux_sym_9065 * (Real.sqrt ϖ + η ^ (1 / 4 : ℝ) + Real.sqrt o) + 4 * o) + len * o ≤ Θ ^ (-c₁) / 100 ∧
    o ≤ Θ ^ (-c₁) / 100 := by
  have h_step_23845 : 0 < Θ := lt_of_lt_of_le (by norm_num) hΘ
  have h_step_29057 : Θ ≠ 0 := h_step_23845.ne'
  have h_step_36657 : (1 : ℝ) ≤ Θ := le_trans (by norm_num) hΘ
  have h_step_26633 : (10000 : ℝ) ≤ Θ := le_trans (by norm_num) hΘ
  have aux_sym_4786 : 0 < T := lt_of_lt_of_le (by positivity) hT
  have aux_sym_9572 : (1 : ℝ) ≤ T := le_trans (one_le_pow₀ (by norm_num)) hT
  have h_step_1360 : (360000 : ℝ) ≤ T :=
    le_trans (le_trans (by norm_num : (360000 : ℝ) ≤ 10 ^ 6) (pow_le_pow_right₀ (by norm_num) (by norm_num))) hT
  have aux_sym_8602 : 0 < h := lt_of_lt_of_le aux_sym_4786 h_step_6216
  have h_step_23650 : (1 : ℝ) ≤ h := le_trans aux_sym_9572 h_step_6216
  have aux_sym_10160 : (0 : ℝ) ≤ aux_sym_9065 := Nat.cast_nonneg _
  have aux_sym_7333 : 0 ≤ M := by linarith
  have h_step_46717 : ∀ n : ℕ, Θ ^ n = Θ ^ (n : ℝ) := fun n => (Real.rpow_natCast Θ n).symm
  have mono : ∀ a b : ℝ, a ≤ b → Θ ^ a ≤ Θ ^ b := fun a b hab => Real.rpow_le_rpow_of_exponent_le h_step_36657 hab
  have hA : (Θ ^ 4) ^ aux_sym_9065 = Θ ^ (4 * (aux_sym_9065 : ℝ)) := by
    rw [← pow_mul, h_step_46717, Nat.cast_mul, Nat.cast_ofNat]
  have h_step_37854 : 0 ≤ (Θ ^ 4) ^ aux_sym_9065 := by positivity
  have hP : (Θ ^ 4) ^ aux_sym_9065 * Θ ^ 10 = Θ ^ (4 * (aux_sym_9065 : ℝ) + 10) := by
    rw [hA, h_step_46717 10, ← Real.rpow_add h_step_23845]; norm_num
  have hu : Θ ^ (-10 : ℝ) = (Θ ^ 10)⁻¹ := by
    rw [Real.rpow_neg h_step_23845.le, h_step_46717 10]; norm_num
  have hu0 : 0 ≤ Θ ^ (-10 : ℝ) := Real.rpow_nonneg h_step_23845.le _
  have aux_sym_10882 : ∀ s y r : ℝ, 0 ≤ s → s ≤ Θ ^ y → 0 ≤ r → s ^ r ≤ Θ ^ (y * r) := by
    intro s y r hs hsy hr
    rw [Real.rpow_mul h_step_23845.le]
    exact Real.rpow_le_rpow hs hsy hr
  have h_step_3106 : ∀ s y : ℝ, 0 ≤ s → s ≤ Θ ^ y → Real.sqrt s ≤ Θ ^ (y * (1 / 2)) := by
    intro s y hs hsy
    rw [Real.sqrt_eq_rpow]
    exact aux_sym_10882 s y _ hs hsy (by norm_num)
  have small : ∀ s y : ℝ, 0 ≤ s → s ≤ Θ ^ y → y ≤ -(4 * aux_sym_9065 + 20) →
      Θ ^ (4 * (aux_sym_9065 : ℝ) + 10) * s ≤ Θ ^ (-10 : ℝ) := by
    intro s y hs hsy hy
    calc Θ ^ (4 * (aux_sym_9065 : ℝ) + 10) * s ≤ Θ ^ (4 * (aux_sym_9065 : ℝ) + 10) * Θ ^ y :=
          mul_le_mul_of_nonneg_left hsy (Real.rpow_nonneg h_step_23845.le _)
      _ = Θ ^ (4 * (aux_sym_9065 : ℝ) + 10 + y) := (Real.rpow_add h_step_23845 _ _).symm
      _ ≤ Θ ^ (-10 : ℝ) := mono _ _ (by linarith)
  have aux_sym_7395 : ∀ s y : ℝ, 0 ≤ s → s ≤ Θ ^ y → y ≤ -(4 * aux_sym_9065 + c₁ + 10) →
      (Θ ^ 4) ^ aux_sym_9065 * s ≤ Θ ^ (-c₁ - 10) := by
    intro s y hs hsy hy
    rw [hA]
    calc Θ ^ (4 * (aux_sym_9065 : ℝ)) * s ≤ Θ ^ (4 * (aux_sym_9065 : ℝ)) * Θ ^ y :=
          mul_le_mul_of_nonneg_left hsy (Real.rpow_nonneg h_step_23845.le _)
      _ = Θ ^ (4 * (aux_sym_9065 : ℝ) + y) := (Real.rpow_add h_step_23845 _ _).symm
      _ ≤ Θ ^ (-c₁ - 10) := mono _ _ (by linarith)
  have h_step_47877 := h_step_3106 ϖ _ h_step_47700 hϖ
  have h_step_24146 := aux_sym_10882 η (-c) (1 / 4) h_step_25833.le hη (by norm_num)
  have hso := h_step_3106 o _ h_step_6475 ho
  have hTs : T ^ (-(1 / 300 : ℝ)) ≤ Θ ^ (-(c / 300)) := by
    have h1 : Θ ^ (c / 300) ≤ T ^ (1 / 300 : ℝ) := by
      have := Real.rpow_le_rpow (Real.rpow_nonneg h_step_23845.le c) h_step_41210 (by norm_num : (0 : ℝ) ≤ 1 / 300)
      rwa [← Real.rpow_mul h_step_23845.le, mul_one_div] at this
    rw [Real.rpow_neg aux_sym_4786.le, Real.rpow_neg h_step_23845.le]
    exact inv_anti₀ (Real.rpow_pos_of_pos h_step_23845 _) h1
  have h_step_18571 : 0 ≤ T ^ (-(1 / 300 : ℝ)) := Real.rpow_nonneg aux_sym_4786.le _
  have aux_sym_8407 : (Θ ^ 4) ^ aux_sym_9065 * Θ ^ 10 * Θ ^ (-c₁) ≤ Θ ^ (-10 : ℝ) := by
    rw [hP]; exact small _ _ (Real.rpow_nonneg h_step_23845.le _) le_rfl (by linarith)
  have aux_sym_6691 : (Θ ^ 4) ^ aux_sym_9065 * Θ ^ 10 * Real.sqrt ϖ ≤ Θ ^ (-10 : ℝ) := by
    rw [hP]; exact small _ _ (Real.sqrt_nonneg _) h_step_47877 (by linarith only [hc, hc₁, aux_sym_10160])
  have aux_sym_5404 : (Θ ^ 4) ^ aux_sym_9065 * Θ ^ 10 * η ^ (1 / 4 : ℝ) ≤ Θ ^ (-10 : ℝ) := by
    rw [hP]; exact small _ _ (Real.rpow_nonneg h_step_25833.le _) h_step_24146 (by linarith only [hc, hc₁, aux_sym_10160])
  have aux_sym_9087 : (Θ ^ 4) ^ aux_sym_9065 * Θ ^ 10 * Real.sqrt o ≤ Θ ^ (-10 : ℝ) := by
    rw [hP]; exact small _ _ (Real.sqrt_nonneg _) hso (by linarith)
  have aux_sym_3940 : (Θ ^ 4) ^ aux_sym_9065 * Θ ^ 10 * T ^ (-(1 / 300 : ℝ)) ≤ Θ ^ (-10 : ℝ) := by
    rw [hP]; exact small _ _ h_step_18571 hTs (by linarith)
  have h_step_47108 : (Θ ^ 4) ^ aux_sym_9065 * T ^ (-(1 / 300 : ℝ)) ≤ Θ ^ (-10 : ℝ) := by
    refine le_trans (mul_le_mul_of_nonneg_right ?_ h_step_18571) aux_sym_3940
    exact le_mul_of_one_le_right h_step_37854 (one_le_pow₀ h_step_36657)
  have aux_sym_7089 : (Θ ^ 4) ^ aux_sym_9065 * t ≤ 2 * h * Θ ^ (-10 : ℝ) := by
    have e : Θ ^ (4 * aux_sym_9065 + 10) = (Θ ^ 4) ^ aux_sym_9065 * Θ ^ 10 := by ring
    have h_step_19507 : (Θ ^ 4) ^ aux_sym_9065 ≠ 0 := pow_ne_zero _ (pow_ne_zero _ h_step_29057)
    calc (Θ ^ 4) ^ aux_sym_9065 * t ≤ (Θ ^ 4) ^ aux_sym_9065 * (2 * h / Θ ^ (4 * aux_sym_9065 + 10)) :=
          mul_le_mul_of_nonneg_left ht h_step_37854
      _ = 2 * h * Θ ^ (-10 : ℝ) := by
          rw [e, hu]; field_simp
  have hQ : ((Θ ^ 4) ^ aux_sym_9065) ^ 3 * Θ ^ 30 = Θ ^ (12 * (aux_sym_9065 : ℝ) + 30) := by
    rw [show ((Θ ^ 4) ^ aux_sym_9065) ^ 3 * Θ ^ 30 = Θ ^ (12 * aux_sym_9065 + 30) by ring, h_step_46717]; norm_num
  have h_step_37183 : Θ ^ (12 * (aux_sym_9065 : ℝ) + 30) * ϖ ≤ Θ ^ (-10 : ℝ) * Θ ^ (-10 : ℝ) := by
    rw [← Real.rpow_add h_step_23845]
    calc Θ ^ (12 * (aux_sym_9065 : ℝ) + 30) * ϖ ≤ Θ ^ (12 * (aux_sym_9065 : ℝ) + 30) * Θ ^ (-(c / 10)) :=
          mul_le_mul_of_nonneg_left hϖ (Real.rpow_nonneg h_step_23845.le _)
      _ = Θ ^ (12 * (aux_sym_9065 : ℝ) + 30 + -(c / 10)) := (Real.rpow_add h_step_23845 _ _).symm
      _ ≤ Θ ^ (-10 + -10 : ℝ) := mono _ _ (by linarith)
  have aux_sym_4226 : (Θ ^ 4) ^ aux_sym_9065 * Real.sqrt (k * (2 * h * Θ ^ 10) * h * ϖ) ≤ 2 * h * Θ ^ (-10 : ℝ) := by
    have h2u : 0 ≤ 2 * h * Θ ^ (-10 : ℝ) := mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) aux_sym_8602.le) hu0
    have key : ((Θ ^ 4) ^ aux_sym_9065) ^ 2 * (k * (2 * h * Θ ^ 10) * h * ϖ) ≤ (2 * h * Θ ^ (-10 : ℝ)) ^ 2 := by
      have e1 : ((Θ ^ 4) ^ aux_sym_9065) ^ 2 * (k * (2 * h * Θ ^ 10) * h * ϖ) =
          2 * h ^ 2 * (((Θ ^ 4) ^ aux_sym_9065) ^ 2 * Θ ^ 10 * k) * ϖ := by ring
      have e2 : ((Θ ^ 4) ^ aux_sym_9065) ^ 2 * Θ ^ 10 * k ≤ 2 * Θ ^ (12 * (aux_sym_9065 : ℝ) + 30) := by
        rw [← hQ]
        calc ((Θ ^ 4) ^ aux_sym_9065) ^ 2 * Θ ^ 10 * k
            ≤ ((Θ ^ 4) ^ aux_sym_9065) ^ 2 * Θ ^ 10 * (2 * ((Θ ^ 4) ^ aux_sym_9065 * Θ ^ 20)) :=
              mul_le_mul_of_nonneg_left hk (by positivity)
          _ = 2 * (((Θ ^ 4) ^ aux_sym_9065) ^ 3 * Θ ^ 30) := by ring
      rw [e1]
      calc 2 * h ^ 2 * (((Θ ^ 4) ^ aux_sym_9065) ^ 2 * Θ ^ 10 * k) * ϖ
          ≤ 2 * h ^ 2 * (2 * Θ ^ (12 * (aux_sym_9065 : ℝ) + 30)) * ϖ :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left e2 (by positivity)) h_step_47700
        _ = 4 * h ^ 2 * (Θ ^ (12 * (aux_sym_9065 : ℝ) + 30) * ϖ) := by ring
        _ ≤ 4 * h ^ 2 * (Θ ^ (-10 : ℝ) * Θ ^ (-10 : ℝ)) := mul_le_mul_of_nonneg_left h_step_37183 (by positivity)
        _ = (2 * h * Θ ^ (-10 : ℝ)) ^ 2 := by ring
    calc (Θ ^ 4) ^ aux_sym_9065 * Real.sqrt (k * (2 * h * Θ ^ 10) * h * ϖ)
        = Real.sqrt (((Θ ^ 4) ^ aux_sym_9065) ^ 2 * (k * (2 * h * Θ ^ 10) * h * ϖ)) := by
          rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq h_step_37854]
      _ ≤ Real.sqrt ((2 * h * Θ ^ (-10 : ℝ)) ^ 2) := Real.sqrt_le_sqrt key
      _ = 2 * h * Θ ^ (-10 : ℝ) := Real.sqrt_sq h2u
  have hAB : (Θ ^ 4) ^ aux_sym_9065 * B ≤ 14 * (h * Θ ^ (-10 : ℝ)) := by
    have e : (Θ ^ 4) ^ aux_sym_9065 * B = h / 2 * ((Θ ^ 4) ^ aux_sym_9065 * Θ ^ 10 * Θ ^ (-c₁)) +
        2 * h * ((Θ ^ 4) ^ aux_sym_9065 * Θ ^ 10 * Real.sqrt ϖ) + 2 * h * ((Θ ^ 4) ^ aux_sym_9065 * Θ ^ 10 * η ^ (1 / 4 : ℝ)) +
        2 * h * ((Θ ^ 4) ^ aux_sym_9065 * Θ ^ 10 * Real.sqrt o) + (Θ ^ 4) ^ aux_sym_9065 * t +
        (Θ ^ 4) ^ aux_sym_9065 * Real.sqrt (k * (2 * h * Θ ^ 10) * h * ϖ) +
        2 * h * ((Θ ^ 4) ^ aux_sym_9065 * Θ ^ 10 * T ^ (-(1 / 300 : ℝ))) + h * ((Θ ^ 4) ^ aux_sym_9065 * T ^ (-(1 / 300 : ℝ))) := by
      rw [hB]; ring
    rw [e]
    have t1 := mul_le_mul_of_nonneg_left aux_sym_8407 aux_sym_8602.le
    have t2 := mul_le_mul_of_nonneg_left aux_sym_6691 aux_sym_8602.le
    have aux_sym_9222 := mul_le_mul_of_nonneg_left aux_sym_5404 aux_sym_8602.le
    have aux_sym_8421 := mul_le_mul_of_nonneg_left aux_sym_9087 aux_sym_8602.le
    have aux_sym_1493 := mul_le_mul_of_nonneg_left aux_sym_3940 aux_sym_8602.le
    have t8 := mul_le_mul_of_nonneg_left h_step_47108 aux_sym_8602.le
    have t9 : 0 ≤ h * Θ ^ (-10 : ℝ) := mul_nonneg aux_sym_8602.le hu0
    linear_combination (1 / 2 : ℝ) * t1 + 2 * t2 + 2 * aux_sym_9222 + 2 * aux_sym_8421 + aux_sym_7089 + aux_sym_4226 + 2 * aux_sym_1493 + t8 + (1 / 2 : ℝ) * t9
  have hsq : Real.sqrt h * Real.sqrt h = h := Real.mul_self_sqrt aux_sym_8602.le
  have h_step_31340 : 0 < Real.sqrt h := Real.sqrt_pos.mpr aux_sym_8602
  have h_step_32202 : Real.log h ≤ 2 * Real.sqrt h := by
    have e := Real.log_sqrt aux_sym_8602.le
    have := Real.log_le_sub_one_of_pos h_step_31340
    linarith
  have h_step_19400 : Real.log ((h * T) ^ 3) ≤ 12 * Real.sqrt h := by
    rw [Real.log_pow]
    have h1 : Real.log (h * T) ≤ Real.log (h * h) :=
      Real.log_le_log (mul_pos aux_sym_8602 aux_sym_4786) (mul_le_mul_of_nonneg_left h_step_6216 aux_sym_8602.le)
    rw [Real.log_mul aux_sym_8602.ne' aux_sym_8602.ne'] at h1
    push_cast
    linarith
  have h_step_46413 : 0 ≤ Real.log ((h * T) ^ 3) :=
    Real.log_nonneg (one_le_pow₀ (one_le_mul_of_one_le_of_one_le h_step_23650 aux_sym_9572))
  have h_step_17508 : T ^ 15 ≤ Real.sqrt h := by
    calc T ^ 15 = Real.sqrt ((T ^ 15) ^ 2) := (Real.sqrt_sq (pow_nonneg aux_sym_4786.le 15)).symm
      _ ≤ Real.sqrt h := Real.sqrt_le_sqrt (by
          have e : (T ^ 15) ^ 2 = T ^ 30 := by ring
          rw [e]; exact h_step_54424)
  have hX : X ≤ h / (10000 * Θ ^ 2) / 3 := by
    rw [h_step_37235, div_div, le_div_iff₀ (mul_pos (mul_pos (by norm_num) (pow_pos h_step_23845 2)) (by norm_num))]
    have h_step_8675 : Θ ^ 2 ≤ T ^ 2 := pow_le_pow_left₀ h_step_23845.le aux_sym_7601 2
    have h_step_12536 : 0 ≤ (T ^ 2) ^ 6 := by positivity
    calc (T ^ 2) ^ 6 * Real.log ((h * T) ^ 3) * (10000 * Θ ^ 2 * 3)
        ≤ (T ^ 2) ^ 6 * (12 * Real.sqrt h) * (10000 * T ^ 2 * 3) :=
          mul_le_mul (mul_le_mul_of_nonneg_left h_step_19400 h_step_12536) (by linarith only [h_step_8675]) (by positivity) (by positivity)
      _ = 360000 * T ^ 14 * Real.sqrt h := by ring
      _ ≤ T * T ^ 14 * Real.sqrt h :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h_step_1360 (pow_nonneg aux_sym_4786.le _)) h_step_31340.le
      _ = T ^ 15 * Real.sqrt h := by ring
      _ ≤ Real.sqrt h * Real.sqrt h := mul_le_mul_of_nonneg_right h_step_17508 h_step_31340.le
      _ = h := hsq
  have h_step_54353 : 0 ≤ X := by rw [h_step_37235]; exact mul_nonneg (by positivity) h_step_46413
  have aux_sym_6589 : Θ ^ (-10 : ℝ) ≤ 1 / (10000 * Θ ^ 2) := by
    rw [hu, one_div]
    apply inv_anti₀ (mul_pos (by norm_num) (pow_pos h_step_23845 2))
    have h_step_21241 : Θ ≤ Θ ^ 8 := le_self_pow₀ h_step_36657 (by norm_num)
    calc 10000 * Θ ^ 2 ≤ Θ ^ 8 * Θ ^ 2 := mul_le_mul_of_nonneg_right (by linarith only [h_step_26633, h_step_21241]) (by positivity)
      _ = Θ ^ 10 := by ring
  have h_step_30850 : 0 ≤ h / (10000 * Θ ^ 2) := by positivity
  have h_step_53603 : (Θ ^ 4) ^ aux_sym_9065 * B ≤ 14 * (h / (10000 * Θ ^ 2)) := by
    have := mul_le_mul_of_nonneg_left aux_sym_6589 aux_sym_8602.le
    rw [mul_one_div] at this
    linarith only [this, hAB]
  have hB0 : 0 ≤ B := by
    rw [hB]
    have h2 : 0 ≤ 2 * h * Θ ^ 10 := mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) aux_sym_8602.le) (by positivity)
    have s1 : 0 ≤ Θ ^ (-c₁) / 4 + Real.sqrt ϖ + η ^ (1 / 4 : ℝ) + Real.sqrt o :=
      add_nonneg (add_nonneg (add_nonneg (div_nonneg (Real.rpow_nonneg h_step_23845.le _) (by norm_num))
        (Real.sqrt_nonneg _)) (Real.rpow_nonneg h_step_25833.le _)) (Real.sqrt_nonneg _)
    have s2 := Real.sqrt_nonneg (k * (2 * h * Θ ^ 10) * h * ϖ)
    have h_step_23127 : 0 ≤ 2 * h * Θ ^ 10 + h := add_nonneg h2 aux_sym_8602.le
    have aux_sym_7098 : 0 ≤ (2 * h * Θ ^ 10 + h) * T ^ (-(1 / 300 : ℝ)) := mul_nonneg h_step_23127 h_step_18571
    exact add_nonneg (add_nonneg (add_nonneg (mul_nonneg h2 s1) aux_sym_9449) s2) aux_sym_7098
  have hD0 : 0 ≤ M * (Θ ^ 4) ^ aux_sym_9065 * B + 200 * (T ^ 2) ^ 6 * Real.log ((h * T) ^ 3) :=
    add_nonneg (mul_nonneg (mul_nonneg aux_sym_7333 h_step_37854) hB0) (mul_nonneg (by positivity) h_step_46413)
  have hw0 : 0 ≤ Θ ^ (-c₁ - 10) := Real.rpow_nonneg h_step_23845.le _
  have g1 := aux_sym_7395 _ _ (Real.sqrt_nonneg _) h_step_47877 (by linarith)
  have g2 := aux_sym_7395 _ _ (Real.rpow_nonneg h_step_25833.le _) h_step_24146 (by linarith)
  have aux_sym_8244 := aux_sym_7395 _ _ (Real.sqrt_nonneg _) hso (by linarith only [hc, hc₁, aux_sym_10160])
  have aux_sym_10718 : o ≤ Θ ^ (-c₁ - 10) := le_trans ho (mono _ _ (by linarith only [hc, hc₁, aux_sym_10160]))
  have h_step_25428 : Θ ^ (-c₁) = Θ ^ (-c₁ - 10) * Θ ^ 10 := by
    rw [h_step_46717 10, ← Real.rpow_add h_step_23845]; congr 1; push_cast; ring
  have h_step_17900 : 1600 * Θ ≤ Θ ^ 10 := by
    calc 1600 * Θ ≤ Θ ^ 9 * Θ :=
          mul_le_mul_of_nonneg_right (le_trans (by linarith only [h_step_26633]) (le_self_pow₀ h_step_36657 (by norm_num))) h_step_23845.le
      _ = Θ ^ 10 := by ring
  have h_step_37883 : 1600 * (Θ * Θ ^ (-c₁ - 10)) ≤ Θ ^ 10 * Θ ^ (-c₁ - 10) := by
    rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right h_step_17900 hw0
  have hw1 : Θ ^ (-c₁ - 10) ≤ Θ * Θ ^ (-c₁ - 10) := le_mul_of_one_le_left hw0 h_step_36657
  refine ⟨hD0, ?_, ?_, ?_⟩
  · have hR : h * M / (100 * Θ) = 100 * (Θ * M * (h / (10000 * Θ ^ 2))) := by
      field_simp <;> ring
    rw [hR]
    have t1 : N * (M * ((Θ ^ 4) ^ aux_sym_9065 * B)) ≤ 2 * Θ * (M * (14 * (h / (10000 * Θ ^ 2)))) :=
      mul_le_mul hN (mul_le_mul_of_nonneg_left h_step_53603 aux_sym_7333) (mul_nonneg aux_sym_7333 (mul_nonneg h_step_37854 hB0)) (mul_nonneg (by norm_num) h_step_23845.le)
    have t2 : (200 * N + len + 2) * X ≤ 403 * Θ * (h / (10000 * Θ ^ 2) / 3) :=
      mul_le_mul (by linarith only [hN, hl, h_step_26633]) hX h_step_54353 (mul_nonneg (by norm_num) h_step_23845.le)
    have aux_sym_9222 : 2 * (Θ * (h / (10000 * Θ ^ 2))) ≤ Θ * M * (h / (10000 * Θ ^ 2)) := by
      have := mul_le_mul_of_nonneg_right hM (mul_nonneg h_step_23845.le h_step_30850)
      linarith only [this]
    have e : N * (M * (Θ ^ 4) ^ aux_sym_9065 * B + 200 * (T ^ 2) ^ 6 * Real.log ((h * T) ^ 3)) + (len + 2) * X =
        N * (M * ((Θ ^ 4) ^ aux_sym_9065 * B)) + (200 * N + len + 2) * X := by
      rw [h_step_37235]; ring
    rw [e]
    have aux_sym_8421 := mul_nonneg h_step_23845.le h_step_30850
    linarith only [t1, t2, aux_sym_9222, aux_sym_8421]
  · rw [h_step_25428]
    have hI0 : 0 ≤ (Θ ^ 4) ^ aux_sym_9065 * (Real.sqrt ϖ + η ^ (1 / 4 : ℝ) + Real.sqrt o) + 4 * o :=
      add_nonneg (mul_nonneg h_step_37854 (by positivity)) (by linarith only [h_step_6475])
    have hI : (Θ ^ 4) ^ aux_sym_9065 * (Real.sqrt ϖ + η ^ (1 / 4 : ℝ) + Real.sqrt o) + 4 * o ≤ 7 * Θ ^ (-c₁ - 10) := by
      have e : (Θ ^ 4) ^ aux_sym_9065 * (Real.sqrt ϖ + η ^ (1 / 4 : ℝ) + Real.sqrt o) =
          (Θ ^ 4) ^ aux_sym_9065 * Real.sqrt ϖ + (Θ ^ 4) ^ aux_sym_9065 * η ^ (1 / 4 : ℝ) + (Θ ^ 4) ^ aux_sym_9065 * Real.sqrt o := by ring
      rw [e]; linarith only [g1, g2, aux_sym_8244, aux_sym_10718]
    have t1 := mul_le_mul hN hI hI0 (by linarith : (0 : ℝ) ≤ 2 * Θ)
    have t2 := mul_le_mul (le_trans hl hN) aux_sym_10718 h_step_6475 (by linarith : (0 : ℝ) ≤ 2 * Θ)
    linarith only [t1, t2, h_step_37883]
  · rw [h_step_25428]; linarith only [aux_sym_10718, hw1, h_step_37883, hw0]

theorem log_sqrt_le_of_list_lem_2 (aux_sym_9065 : ℕ) (c₁ : ℝ) (hc₁ : (4 * aux_sym_9065 + 20 : ℝ) ≤ c₁) (c : ℕ) (hc : 10 ^ 6 * (aux_sym_9065 + ⌈c₁⌉₊ + 1) ≤ c)
    {Θ : ℝ} {sc : AuxStruct286} {h η : ℝ} {m : ℕ} {Λ : Type} [Fintype Λ] {e e' : ℕ → ℕ} {G : ℕ} {L : List ℕ}
    (F : LogStruct4 aux_sym_9065 c Θ sc h η m (Fintype.card (Λ × Fin (m + 1)) : ℝ) e e' G L.sum L.length) :
    0 ≤ logSqrtNnrealDef_3 aux_sym_9065 sc h η (Fintype.card (Λ × Fin (m + 1))) (aux_sym_3824 aux_sym_9065 Θ) (Θ ^ 4) (auxDef_2730 h Θ) (Θ ^ (-c₁) / 4)
      (logSqrtDef_4 (aux_sym_5761 sc G (aux_sym_3824 aux_sym_9065 Θ))) (aux_decl_425 aux_sym_9065 h Θ) ((h * sc.T) ^ 3) (sc.T ^ 2) ∧
    (L.sum : ℝ) * logSqrtNnrealDef_3 aux_sym_9065 sc h η (Fintype.card (Λ × Fin (m + 1))) (aux_sym_3824 aux_sym_9065 Θ) (Θ ^ 4) (auxDef_2730 h Θ) (Θ ^ (-c₁) / 4)
      (logSqrtDef_4 (aux_sym_5761 sc G (aux_sym_3824 aux_sym_9065 Θ))) (aux_decl_425 aux_sym_9065 h Θ) ((h * sc.T) ^ 3) (sc.T ^ 2) +
      ((L.length : ℝ) + 2) * ((sc.T ^ 2) ^ 6 * Real.log ((h * sc.T) ^ 3)) ≤
      h * (Fintype.card (Λ × Fin (m + 1)) : ℝ) / (100 * Θ) ∧
    (L.sum : ℝ) * ((Θ ^ 4) ^ aux_sym_9065 * (Real.sqrt (logSqrtDef_4 (aux_sym_5761 sc G (aux_sym_3824 aux_sym_9065 Θ))) + η ^ (1 / 4 : ℝ) + Real.sqrt (o₁ sc)) +
      4 * o₁ sc) + L.length * o₁ sc ≤ Θ ^ (-c₁) / 100 ∧
    o₁ sc ≤ Θ ^ (-c₁) / 100 := by
  have hcR : (1000000 : ℝ) * aux_sym_9065 + 1000000 * c₁ + 1000000 ≤ c := by
    have h1 : ((10 ^ 6 * (aux_sym_9065 + ⌈c₁⌉₊ + 1) : ℕ) : ℝ) ≤ c := by exact_mod_cast hc
    push_cast at h1
    have h2 := Nat.le_ceil c₁
    norm_num at h1
    linarith
  have h_step_5857 : 30 ≤ c := by
    have h := hc
    norm_num at h
    omega
  have aux_sym_4786 : 0 ≤ sc.T := le_trans (by positivity) F.aux_sym_5686
  have h_step_6475 : 0 ≤ o₁ sc := by
    unfold o₁ aux_sym_7357.aux_decl_302
    exact Real.rpow_nonneg aux_sym_4786 _
  have h_step_41210 : Θ ^ (c : ℝ) ≤ sc.T := by
    rw [Real.rpow_natCast]; exact F.fld_748 c le_rfl
  have aux_sym_7601 : Θ ≤ sc.T := by simpa using F.fld_748 1 (by omega)
  have h_step_6216 : sc.T ≤ h := by simpa using F.T_pow 1 (by omega)
  unfold logSqrtNnrealDef_3 auxDef_2730
  exact log_sqrt_le_lem_47 aux_sym_9065 (c : ℝ) c₁ Θ sc.T h η (Fintype.card (Λ × Fin (m + 1)) : ℝ) (L.sum : ℝ)
    (L.length : ℝ) (logSqrtDef_4 (aux_sym_5761 sc G (aux_sym_3824 aux_sym_9065 Θ))) (o₁ sc) (aux_sym_3824 aux_sym_9065 Θ : ℝ) (aux_decl_425 aux_sym_9065 h Θ : ℝ) hc₁ hcR F.aux_sym_1209 F.aux_sym_5686
    h_step_41210 aux_sym_7601 h_step_6216 (F.T_pow 30 h_step_5857) F.fld_2681 F.fld_1681 h_step_6475 F.fld_2744 F.fld_987 (Nat.cast_nonneg _) F.aux_sym_9794
    (Nat.cast_nonneg _) F.aux_sym_4947 (Nat.cast_nonneg _) F.aux_sym_5500 F.fld_717 F.fld_902 (NNReal.coe_nonneg _)
    F.aux_sym_3801 _ rfl _ rfl

end aux_sym_10207.AuxNs5455.AuxNs2853
