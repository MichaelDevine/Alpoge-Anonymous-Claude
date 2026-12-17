module

public import Proofs.General.SqrtLe6

@[expose] public section

namespace aux_sym_10207.aux_sym_5838.AuxNs5434.AuxNs887

theorem log_sqrt_le_lem_3 {k : ℕ} (hk : 1 ≤ k) {c cN : ℕ} {t h η ϖ ε aux_sym_9003 Θ M m S S' η' aux_sym_10325 A h_step_4431 a : ℝ}
    (ht : 0 < t) (aux_sym_8602 : 0 ≤ h) (hhk : 16 * h ≤ k * t) (h_step_47700 : 0 ≤ ϖ) (h_step_44170 : ϖ ≤ 1) (hε0 : 0 ≤ ε)
    (aux_sym_3785 : ε ≤ 1) (h_step_3572 : 0 ≤ aux_sym_9003) (h_step_20455 : aux_sym_9003 ≤ 1) (h_step_6479 : 0 < η) (h_step_21851 : η ≤ 1) (h_step_36657 : 1 ≤ Θ)
    (h_step_34892 : 10 ^ 8 * Θ ^ (cN + 1) ≤ Θ ^ c) (hM1 : 1 ≤ M) (h_step_22233 : m ≤ Θ) (hA1 : 1 / 2 ≤ A) (h_step_12383 : 0 ≤ h_step_4431)
    (aux_sym_4153 : 1 ≤ a) (aux_sym_2090 : a ≤ 2) (aux_sym_600 : 0 ≤ η')
    (aux_sym_8976 : k * t * (Real.sqrt S' - (ε + Θ ^ cN * (Real.sqrt ϖ + η ^ (1 / 4 : ℝ) + Real.sqrt aux_sym_9003)) *
      Real.sqrt M) ≤ η')
    (h_step_46061 : aux_sym_10325 ≤ (k * (t * (Real.sqrt S + (ε + 2 * ϖ + aux_sym_9003) * Real.sqrt M)) - η') * η' +
      (k * (t * (Real.sqrt S + (ε + 2 * ϖ + aux_sym_9003) * Real.sqrt M)) - η') ^ 2 / (2 * k))
    (aux_sym_4030 : 3 / 4 * Real.sqrt S ≤ Real.sqrt S') (hle : Real.sqrt S' ≤ Real.sqrt S) (h_step_50624 : S ≤ m * M)
    (h_step_8739 : k * t * (S - S') / 2 ≤ A * h * h_step_4431 + 2 * h * η * M) :
    Real.log a * aux_sym_10325 ≤ k * t * (A * h * h_step_4431 * Real.log a) +
      k * t * (M * Θ ^ c * (k * t * (ε + Real.sqrt ϖ + η ^ (1 / 4 : ℝ) + Real.sqrt aux_sym_9003))) / 2 := by
  have aux_sym_6640 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have h_step_24571 : (0 : ℝ) < k * t := mul_pos (by linarith) ht
  have h_step_23845 : (0 : ℝ) < Θ := by linarith
  have h_step_26966 : ϖ ≤ Real.sqrt ϖ := sqrt_le_lem_14 h_step_47700 h_step_44170
  have aux_sym_10391 : aux_sym_9003 ≤ Real.sqrt aux_sym_9003 := sqrt_le_lem_14 h_step_3572 h_step_20455
  have h_step_1862 : η ≤ η ^ (1 / 4 : ℝ) := by
    have e := Real.rpow_le_rpow_of_exponent_ge h_step_6479 h_step_21851 (show (1 / 4 : ℝ) ≤ 1 by norm_num)
    rwa [Real.rpow_one] at e
  have h_step_52513 : 0 ≤ η ^ (1 / 4 : ℝ) := Real.rpow_nonneg h_step_6479.le _
  have h_step_47877 := Real.sqrt_nonneg ϖ
  have hso := Real.sqrt_nonneg aux_sym_9003
  set E := ε + Real.sqrt ϖ + η ^ (1 / 4 : ℝ) + Real.sqrt aux_sym_9003 with h_step_50942
  have h_step_4308 : 0 ≤ E := by rw [h_step_50942]; linarith
  have aux_sym_7333 : (0 : ℝ) ≤ M := by linarith
  have h_step_35554 := Real.sqrt_nonneg M
  have h_step_24407 : Real.sqrt M * Real.sqrt M = M := Real.mul_self_sqrt aux_sym_7333
  have h_step_20384 : 0 ≤ (ε + 2 * ϖ + aux_sym_9003) * Real.sqrt M := mul_nonneg (by linarith) h_step_35554
  have h_step_50260 : (1 : ℝ) ≤ Θ ^ cN := one_le_pow₀ h_step_36657
  have h_step_43304 : 0 ≤ (ε + Θ ^ cN * (Real.sqrt ϖ + η ^ (1 / 4 : ℝ) + Real.sqrt aux_sym_9003)) * Real.sqrt M := by
    apply mul_nonneg _ h_step_35554
    have := mul_nonneg (by linarith : (0 : ℝ) ≤ Θ ^ cN)
      (by linarith : 0 ≤ Real.sqrt ϖ + η ^ (1 / 4 : ℝ) + Real.sqrt aux_sym_9003)
    linarith
  have h_step_17208 : 0 ≤ A * h * h_step_4431 + 2 * h * η * M := by
    have := mul_nonneg (mul_nonneg (by linarith : (0 : ℝ) ≤ A) aux_sym_8602) h_step_12383
    have := mul_nonneg (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) aux_sym_8602) h_step_6479.le) aux_sym_7333
    linarith
  have h_step_4474 := aux_le_lem_3408 hk ht.le h_step_20384 h_step_43304 aux_sym_600 aux_sym_8976 h_step_46061 aux_sym_4030 hle h_step_8739 h_step_17208
  have h_step_49971 : Real.sqrt S ≤ Θ * Real.sqrt M := by
    have e1 : Real.sqrt S ≤ Real.sqrt (Θ * M) :=
      Real.sqrt_le_sqrt (le_trans h_step_50624 (mul_le_mul_of_nonneg_right h_step_22233 aux_sym_7333))
    rw [Real.sqrt_mul h_step_23845.le] at e1
    exact le_trans e1 (mul_le_mul_of_nonneg_right (sqrt_le_lem_75 h_step_36657) h_step_35554)
  have h_step_39701 : (ε + 2 * ϖ + aux_sym_9003) * Real.sqrt M +
      (ε + Θ ^ cN * (Real.sqrt ϖ + η ^ (1 / 4 : ℝ) + Real.sqrt aux_sym_9003)) * Real.sqrt M ≤
      3 * Θ ^ cN * Real.sqrt M * E := by
    have aux_sym_7635 : Θ ^ cN * (Real.sqrt ϖ + η ^ (1 / 4 : ℝ) + Real.sqrt aux_sym_9003) ≤ Θ ^ cN * E :=
      mul_le_mul_of_nonneg_left (by rw [h_step_50942]; linarith) (by linarith)
    have aux_sym_4725 := mul_le_mul_of_nonneg_right h_step_50260 h_step_4308
    have aux_sym_5959 : ε + 2 * ϖ + aux_sym_9003 + ε ≤ 2 * E := by rw [h_step_50942]; linarith
    have aux_sym_6145 : ε + 2 * ϖ + aux_sym_9003 + (ε + Θ ^ cN * (Real.sqrt ϖ + η ^ (1 / 4 : ℝ) + Real.sqrt aux_sym_9003)) ≤
        3 * Θ ^ cN * E := by linarith
    have aux_sym_8537 := mul_le_mul_of_nonneg_right aux_sym_6145 h_step_35554
    linarith
  have h_step_7672 : ((ε + 2 * ϖ + aux_sym_9003) * Real.sqrt M) ^ 2 ≤ 8 * (E * M) := by
    have e : ((ε + 2 * ϖ + aux_sym_9003) * Real.sqrt M) ^ 2 = (ε + 2 * ϖ + aux_sym_9003) ^ 2 * M := by
      rw [mul_pow, Real.sq_sqrt aux_sym_7333]
    rw [e]
    have i0 : 0 ≤ ε + 2 * ϖ + aux_sym_9003 := by linarith
    have aux_sym_7635 : ε + 2 * ϖ + aux_sym_9003 ≤ 4 := by linarith
    have aux_sym_4725 : ε + 2 * ϖ + aux_sym_9003 ≤ 2 * E := by rw [h_step_50942]; linarith
    have aux_sym_5959 := mul_le_mul_of_nonneg_left aux_sym_7635 i0
    have aux_sym_6145 : (ε + 2 * ϖ + aux_sym_9003) ^ 2 ≤ 8 * E := by linarith
    have aux_sym_8537 := mul_le_mul_of_nonneg_right aux_sym_6145 aux_sym_7333
    linarith
  have hG : Real.sqrt S * ((ε + 2 * ϖ + aux_sym_9003) * Real.sqrt M +
      (ε + Θ ^ cN * (Real.sqrt ϖ + η ^ (1 / 4 : ℝ) + Real.sqrt aux_sym_9003)) * Real.sqrt M) +
      ((ε + 2 * ϖ + aux_sym_9003) * Real.sqrt M) ^ 2 / 2 ≤ 7 * Θ ^ (cN + 1) * (M * E) := by
    have aux_sym_7635 := mul_le_mul h_step_49971 h_step_39701 (add_nonneg h_step_20384 h_step_43304) (mul_nonneg h_step_23845.le h_step_35554)
    have e1 : Θ * Real.sqrt M * (3 * Θ ^ cN * Real.sqrt M * E) = 3 * Θ ^ (cN + 1) * (M * E) := by
      calc _ = 3 * (Θ ^ cN * Θ) * (Real.sqrt M * Real.sqrt M) * E := by ring
        _ = _ := by rw [h_step_24407, ← pow_succ]; ring
    have aux_sym_4725 := mul_le_mul_of_nonneg_right (one_le_pow₀ h_step_36657 : (1 : ℝ) ≤ Θ ^ (cN + 1)) (mul_nonneg aux_sym_7333 h_step_4308)
    linarith
  have ha0 : (0 : ℝ) < a := by linarith
  have h_step_16797 : 0 ≤ Real.log a := Real.log_nonneg aux_sym_4153
  have h_step_27985 : Real.log a ≤ 1 := by
    have e1 := Real.log_le_sub_one_of_pos ha0
    linarith
  generalize h_step_43943 : Real.sqrt S * ((ε + 2 * ϖ + aux_sym_9003) * Real.sqrt M +
      (ε + Θ ^ cN * (Real.sqrt ϖ + η ^ (1 / 4 : ℝ) + Real.sqrt aux_sym_9003)) * Real.sqrt M) +
      ((ε + 2 * ϖ + aux_sym_9003) * Real.sqrt M) ^ 2 / 2 = G at h_step_4474 hG
  have h_step_41509 : 0 ≤ G := by
    rw [← h_step_43943]
    exact add_nonneg (mul_nonneg (Real.sqrt_nonneg S) (add_nonneg h_step_20384 h_step_43304)) (div_nonneg (sq_nonneg _) (by norm_num))
  have h_step_42787 : 0 ≤ ((k : ℝ) * t) ^ 2 := sq_nonneg _
  have s1 := mul_le_mul_of_nonneg_left h_step_4474 h_step_16797
  have h_step_48286 : 0 ≤ 2 * h * η * M := mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) aux_sym_8602) h_step_6479.le) aux_sym_7333
  have s2 : Real.log a * (k * t * (2 * h * η * M) + (k * t) ^ 2 * G) ≤
      k * t * (2 * h * η * M) + (k * t) ^ 2 * G :=
    mul_le_of_le_one_left (add_nonneg (mul_nonneg h_step_24571.le h_step_48286) (mul_nonneg h_step_42787 h_step_41509)) h_step_27985
  have e1 : Real.log a * (k * t * (A * h * h_step_4431 + 2 * h * η * M) + (k * t) ^ 2 * G) =
      k * t * (A * h * h_step_4431 * Real.log a) + Real.log a * (k * t * (2 * h * η * M) + (k * t) ^ 2 * G) := by
    ring
  have h_step_54289 : h * η ≤ h * E := mul_le_mul_of_nonneg_left (le_trans h_step_1862 (by rw [h_step_50942]; linarith)) aux_sym_8602
  have aux_sym_7098 : 16 * (2 * h * η * M) ≤ 2 * (k * t) * (E * M) := by
    have f1 := mul_le_mul_of_nonneg_right h_step_54289 aux_sym_7333
    have f2 := mul_le_mul_of_nonneg_right hhk (mul_nonneg h_step_4308 aux_sym_7333)
    linarith
  have aux_sym_9858 := mul_le_mul_of_nonneg_left hG h_step_42787
  have aux_sym_4813 : 7 * Θ ^ (cN + 1) + 1 / 8 ≤ Θ ^ c / 2 := by
    have aux_sym_7858 : (1 : ℝ) ≤ Θ ^ (cN + 1) := one_le_pow₀ h_step_36657
    linarith
  have aux_sym_2697 := mul_le_mul_of_nonneg_left aux_sym_4813 (mul_nonneg h_step_42787 (mul_nonneg aux_sym_7333 h_step_4308))
  have aux_sym_6329 := mul_le_mul_of_nonneg_left aux_sym_7098 h_step_24571.le
  linarith

theorem sqrt_le_lem_49 {k : ℕ} (hk : 1 ≤ k) {aux_sym_6769 : ℕ} {t h M Θ w o h_step_27043 ε ϖ T V E : ℝ} (ht : 0 < t)
    (aux_sym_8602 : 0 ≤ h) (hM1 : 1 ≤ M) (h_step_36657 : 1 ≤ Θ) (aux_sym_7550 : (k : ℝ) ≤ t) (hw0 : 0 ≤ w) (hV0 : 0 ≤ V) (h_step_6475 : 0 ≤ o) (aux_sym_6035 : 0 ≤ h_step_27043)
    (h_step_18509 : o + 3 * h_step_27043 ≤ 4 * V) (h_step_52567 : 20 / T ≤ 20 * V) (h_step_7187 : ε + 9 * ϖ ≤ 9 * E) (h_step_4308 : 0 ≤ E)
    (aux_sym_4620 : k * Real.sqrt M * w ≤
      Real.sqrt (Θ ^ aux_sym_6769) * M * (Real.sqrt (k * (k * t) * h * ϖ) + 2 * ((k * t + h) * V))) :
    k * Real.sqrt M * (t * (o + 3 * h_step_27043) + 4 + t * (ε + 9 * ϖ + 20 / T) * Real.sqrt M + w + 1) ≤
      Θ ^ aux_sym_6769 * (M * (9 * (k * t * E) + 5 * t + Real.sqrt (k * (k * t) * h * ϖ) + 26 * ((k * t + h) * V))) := by
  have aux_sym_6640 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have aux_sym_7333 : (0 : ℝ) ≤ M := by linarith
  have h_step_35554 := Real.sqrt_nonneg M
  have h_step_24407 : Real.sqrt M * Real.sqrt M = M := Real.mul_self_sqrt aux_sym_7333
  have h_step_7801 : Real.sqrt M ≤ M := sqrt_le_lem_75 hM1
  have aux_sym_1386 : (1 : ℝ) ≤ Θ ^ aux_sym_6769 := one_le_pow₀ h_step_36657
  have h_step_24571 : (0 : ℝ) ≤ k * t := by positivity
  have h_step_24195 : (k : ℝ) * t * V ≤ (k * t + h) * V := by
    have := mul_nonneg aux_sym_8602 hV0
    have e : ((k : ℝ) * t + h) * V = k * t * V + h * V := by ring
    linarith
  have h_step_10363 := mul_le_mul h_step_7801 h_step_18509 (by linarith) aux_sym_7333
  have aux_sym_7635 := mul_le_mul_of_nonneg_left h_step_10363 h_step_24571
  have aux_sym_4725 := mul_le_mul aux_sym_7550 h_step_7801 h_step_35554 ht.le
  have aux_sym_5959 : (k : ℝ) * Real.sqrt M * (t * (ε + 9 * ϖ + 20 / T) * Real.sqrt M) =
      k * t * M * (ε + 9 * ϖ + 20 / T) := by
    calc _ = k * t * (Real.sqrt M * Real.sqrt M) * (ε + 9 * ϖ + 20 / T) := by ring
      _ = _ := by rw [h_step_24407]
  have aux_sym_6145 : ε + 9 * ϖ + 20 / T ≤ 9 * E + 20 * V := by linarith
  have aux_sym_8537 := mul_le_mul_of_nonneg_left aux_sym_6145 (mul_nonneg h_step_24571 aux_sym_7333)
  have aux_sym_9517 := mul_le_mul_of_nonneg_left h_step_24195 aux_sym_7333
  have e : (k : ℝ) * Real.sqrt M * (t * (o + 3 * h_step_27043) + 4 + t * (ε + 9 * ϖ + 20 / T) * Real.sqrt M + w + 1) =
      k * t * (Real.sqrt M * (o + 3 * h_step_27043)) + 4 * (k * Real.sqrt M) +
        k * Real.sqrt M * (t * (ε + 9 * ϖ + 20 / T) * Real.sqrt M) + k * Real.sqrt M * w + k * Real.sqrt M := by
    ring
  have hsq : Real.sqrt (Θ ^ aux_sym_6769) ≤ Θ ^ aux_sym_6769 := sqrt_le_lem_75 aux_sym_1386
  have h_step_3016 := Real.sqrt_nonneg ((k : ℝ) * (k * t) * h * ϖ)
  have h_step_33836 : 0 ≤ ((k : ℝ) * t + h) * V := mul_nonneg (by positivity) hV0
  have hnn : 0 ≤ M * (Real.sqrt (k * (k * t) * h * ϖ) + 2 * ((k * t + h) * V)) :=
    mul_nonneg aux_sym_7333 (by linarith)
  have aux_sym_7167 := mul_le_mul_of_nonneg_right hsq hnn
  have h_step_18356 : 0 ≤ M * (9 * (k * t * E) + 5 * t + 24 * ((k * t + h) * V)) :=
    mul_nonneg aux_sym_7333 (by have := mul_nonneg h_step_24571 h_step_4308; linarith)
  have aux_sym_4350 := mul_le_mul_of_nonneg_right aux_sym_1386 h_step_18356
  linarith

theorem sqrt_le_lem_19 {k : ℕ} (hk : 1 ≤ k) {c aux_sym_6769 : ℕ} {t Θ M R₀ L Y err aux_sym_4428 b w E aux_sym_5185 aux_sym_9015 : ℝ} (ht : 0 < t)
    (h_step_23845 : 0 < Θ) (aux_sym_7333 : 0 ≤ M) (hR₀ : 0 ≤ R₀) (h_step_14704 : 0 ≤ L) (h_step_33655 : 0 ≤ Y) (hw0 : 0 ≤ w)
    (he₁ : Real.sqrt err / aux_sym_4428 ≤ w) (he₂ : err / (aux_sym_4428 * b) ≤ w) (h_step_25814 : b ≤ w + 1)
    (hτ : R₀ * k ^ 2 * L ≤ 414 * Θ ^ 3 * Real.sqrt M * k ^ 2 * t)
    (h_step_8187 : k * Real.sqrt M * (Y + w + 1) ≤ Θ ^ aux_sym_6769 * (M * (9 * (k * t * E) + 5 * t + aux_sym_5185 + 26 * aux_sym_9015)))
    (h_step_4308 : 0 ≤ E) (h_step_3016 : 0 ≤ aux_sym_5185) (h_step_33836 : 0 ≤ aux_sym_9015) (h_step_34892 : 10 ^ 8 * Θ ^ (aux_sym_6769 + 3) ≤ Θ ^ c) :
    12 * R₀ * k ^ 2 * L * (2 * (Y + Real.sqrt err / aux_sym_4428) + b) + 4 * R₀ * k ^ 2 * L * err / (aux_sym_4428 * b) ≤
      k * t * (Θ ^ c * (M * (k * t * E / 2 + t / 2 + aux_sym_5185 + aux_sym_9015))) := by
  have aux_sym_6640 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have h_step_24571 : (0 : ℝ) < k * t := mul_pos (by linarith) ht
  have aux_sym_9280 := aux_lem_28969 hR₀ h_step_14704 h_step_33655 hw0 he₁ he₂ h_step_25814 hτ
  have h_step_2253 : 4 * R₀ * k ^ 2 * L * err / (aux_sym_4428 * b) = 4 * R₀ * k ^ 2 * L * (err / (aux_sym_4428 * b)) := by ring
  have h_step_30388 : 0 ≤ (k : ℝ) * t * E := mul_nonneg h_step_24571.le h_step_4308
  have h_step_30850 : 0 ≤ M * (k * t * E / 2 + t / 2 + aux_sym_5185 + aux_sym_9015) := mul_nonneg aux_sym_7333 (by linarith)
  have aux_sym_1266 : 16560 * (M * (9 * (k * t * E) + 5 * t + aux_sym_5185 + 26 * aux_sym_9015)) ≤
      10 ^ 8 * (M * (k * t * E / 2 + t / 2 + aux_sym_5185 + aux_sym_9015)) := by
    have := mul_nonneg aux_sym_7333 h_step_30388
    have := mul_nonneg aux_sym_7333 ht.le
    have := mul_nonneg aux_sym_7333 h_step_3016
    have := mul_nonneg aux_sym_7333 h_step_33836
    linarith
  have h_step_21208 := mul_le_mul_of_nonneg_left aux_sym_1266 (pow_nonneg h_step_23845.le (aux_sym_6769 + 3))
  have h_step_48140 := mul_le_mul_of_nonneg_right h_step_34892 h_step_30850
  have h_step_53135 := mul_le_mul_of_nonneg_left h_step_8187
    (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 16560) h_step_24571.le) (pow_nonneg h_step_23845.le 3))
  have eA : 40 * (414 * Θ ^ 3 * Real.sqrt M * k ^ 2 * t) * (Y + w + 1) =
      16560 * (k * t) * Θ ^ 3 * (k * Real.sqrt M * (Y + w + 1)) := by ring
  have eB : 16560 * ((k : ℝ) * t) * Θ ^ 3 * (Θ ^ aux_sym_6769 * (M * (9 * (k * t * E) + 5 * t + aux_sym_5185 + 26 * aux_sym_9015))) =
      k * t * (Θ ^ (aux_sym_6769 + 3) * (16560 * (M * (9 * (k * t * E) + 5 * t + aux_sym_5185 + 26 * aux_sym_9015)))) := by ring
  have h_step_55171 := mul_le_mul_of_nonneg_left h_step_21208 h_step_24571.le
  have h_step_2391 := mul_le_mul_of_nonneg_left h_step_48140 h_step_24571.le
  have aux_sym_2158 : (k : ℝ) * t * (Θ ^ (aux_sym_6769 + 3) * (10 ^ 8 * (M * (k * t * E / 2 + t / 2 + aux_sym_5185 + aux_sym_9015)))) =
      k * t * (10 ^ 8 * Θ ^ (aux_sym_6769 + 3) * (M * (k * t * E / 2 + t / 2 + aux_sym_5185 + aux_sym_9015))) := by ring
  rw [h_step_2253]
  linarith only [aux_sym_9280, eA, h_step_53135, eB, h_step_55171, aux_sym_2158, h_step_2391]

end aux_sym_10207.aux_sym_5838.AuxNs5434.AuxNs887
