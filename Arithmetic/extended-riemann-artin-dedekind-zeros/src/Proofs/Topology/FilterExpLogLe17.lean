module
public import Proofs.Topology.ZmodFilterLog6
public import Proofs.Measure.MeasureLogNnrealLe9
public import Proofs.Measure.MeasureZmodDistLe
public import Proofs.Measure.MeasureZmodDistDefs
public import Proofs.Topology.FilterLogNnrealLe7

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.Base.AuxNs2239

open aux_sym_10207.Base aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs207 aux_sym_10207.Filter aux_sym_10207.AuxNs77

namespace FilterExpNs4

theorem log_le_lem_590 {Θ κ m aux_sym_9989 aux_sym_8737 : ℝ} (hΘ : 100 ≤ Θ) (h_step_9480 : 1 ≤ κ) (h_step_14765 : κ ≤ Θ) (hm1 : 1 ≤ m)
    (h_step_22233 : m ≤ Θ) (h_step_2706 : 0 ≤ aux_sym_9989) (h_step_8977 : aux_sym_9989 ≤ Θ) (h_step_37019 : 0 ≤ aux_sym_8737) (h_step_2948 : aux_sym_8737 + 2 ≤ Θ) :
    ∃ σ : ℝ, 1 ≤ σ ∧ σ ≤ Θ ^ 3 ∧
      κ * (m + 1) * (aux_sym_9989 + (aux_sym_8737 + 2) * m + (aux_sym_8737 + 2) * Real.log (κ * m)) ≤ σ ^ 2 := by
  have h_step_36657 : (1 : ℝ) ≤ Θ := by linarith
  have h_step_32325 : (1 : ℝ) ≤ κ * m := one_le_mul_of_one_le_of_one_le h_step_9480 hm1
  have h_step_33683 : 0 ≤ Real.log (κ * m) := Real.log_nonneg h_step_32325
  have h_step_13031 : Real.log (κ * m) ≤ Θ ^ 2 := by
    have h1 := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < κ * m)
    have h2 : κ * m ≤ Θ * Θ := mul_le_mul h_step_14765 h_step_22233 (by linarith) (by linarith)
    nlinarith
  have h_step_5343 : 0 ≤ aux_sym_9989 + (aux_sym_8737 + 2) * m + (aux_sym_8737 + 2) * Real.log (κ * m) := by positivity
  have aux_sym_7472 : aux_sym_9989 + (aux_sym_8737 + 2) * m + (aux_sym_8737 + 2) * Real.log (κ * m) ≤ 3 * Θ ^ 3 := by
    have h1 : (aux_sym_8737 + 2) * m ≤ Θ * Θ := mul_le_mul h_step_2948 h_step_22233 (by linarith) (by linarith)
    have h2 : (aux_sym_8737 + 2) * Real.log (κ * m) ≤ Θ * Θ ^ 2 := mul_le_mul h_step_2948 h_step_13031 h_step_33683 (by linarith)
    have h3 : Θ ≤ Θ ^ 3 := le_self_pow₀ h_step_36657 (by norm_num)
    have h4 : Θ ^ 2 ≤ Θ ^ 3 := pow_le_pow_right₀ h_step_36657 (by norm_num)
    have e1 : Θ * Θ = Θ ^ 2 := by ring
    have e2 : Θ * Θ ^ 2 = Θ ^ 3 := by ring
    linarith
  have hQ : κ * (m + 1) * (aux_sym_9989 + (aux_sym_8737 + 2) * m + (aux_sym_8737 + 2) * Real.log (κ * m)) + 1 ≤ (Θ ^ 3) ^ 2 := by
    have h1 : κ * (m + 1) ≤ Θ * (2 * Θ) := mul_le_mul h_step_14765 (by linarith) (by linarith) (by linarith)
    have h2 : κ * (m + 1) * (aux_sym_9989 + (aux_sym_8737 + 2) * m + (aux_sym_8737 + 2) * Real.log (κ * m)) ≤
        Θ * (2 * Θ) * (3 * Θ ^ 3) := mul_le_mul h1 aux_sym_7472 h_step_5343 (by positivity)
    have h5 : (1 : ℝ) ≤ Θ ^ 5 := one_le_pow₀ h_step_36657
    have aux_sym_10106 := mul_le_mul_of_nonneg_right hΘ (by positivity : (0 : ℝ) ≤ Θ ^ 5)
    have e1 : Θ * (2 * Θ) * (3 * Θ ^ 3) = 6 * Θ ^ 5 := by ring
    have e2 : Θ * Θ ^ 5 = (Θ ^ 3) ^ 2 := by ring
    linarith
  have h_step_17208 : 0 ≤ κ * (m + 1) * (aux_sym_9989 + (aux_sym_8737 + 2) * m + (aux_sym_8737 + 2) * Real.log (κ * m)) := by positivity
  refine ⟨Real.sqrt (κ * (m + 1) * (aux_sym_9989 + (aux_sym_8737 + 2) * m + (aux_sym_8737 + 2) * Real.log (κ * m)) + 1), ?_, ?_, ?_⟩
  · simpa using Real.sqrt_le_sqrt (by linarith : (1 : ℝ) ≤
      κ * (m + 1) * (aux_sym_9989 + (aux_sym_8737 + 2) * m + (aux_sym_8737 + 2) * Real.log (κ * m)) + 1)
  · calc _ ≤ Real.sqrt ((Θ ^ 3) ^ 2) := Real.sqrt_le_sqrt hQ
      _ = Θ ^ 3 := Real.sqrt_sq (by positivity)
  · rw [Real.sq_sqrt (by linarith)]; linarith

theorem aux_le_lem_812 {m Λ e E : ℝ} (hm1 : 1 ≤ m) (h_step_24673 : 0 ≤ Λ) (he : 0 ≤ e) (hE : 0 ≤ E) :
    (5 * m)⁻¹ * (Λ + 2 * (5 * m)) ≤ Λ + 2 ∧ (5 * m)⁻¹ * e ≤ e + E := by
  have hc1 : (5 * m)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  have aux_sym_7610 : (5 * m)⁻¹ * (5 * m) = 1 := inv_mul_cancel₀ (by positivity)
  have h1 := mul_le_mul_of_nonneg_right hc1 h_step_24673
  have h2 := mul_le_mul_of_nonneg_right hc1 he
  have e1 : (5 * m)⁻¹ * (Λ + 2 * (5 * m)) = (5 * m)⁻¹ * Λ + 2 * ((5 * m)⁻¹ * (5 * m)) := by ring
  refine ⟨?_, ?_⟩
  · rw [e1, aux_sym_7610]; linarith
  · linarith

set_option maxHeartbeats 800000 in
theorem log_le_lem_596 {T h Θ m σ R' D o : ℝ} (ω : AuxNs26) (hT : 100 ≤ T) (hΘ : 100 ≤ Θ)
    (h_step_41210 : Θ ^ 1300 ≤ T) (h_step_45664 : T ^ 1300 ≤ h) (h_step_17450 : Real.log (h * T) ≤ Θ)
    (hw : (h * T) ^ 1300 ≤ ω.Λ) (hm1 : 1 ≤ m) (h_step_22233 : m ≤ Θ) (hσ1 : 1 ≤ σ) (h_step_40464 : σ ≤ Θ ^ 3)
    (hR1 : 1 ≤ R') (hRT : R' ≤ T ^ (1 / 2 : ℝ)) (hD0 : 0 ≤ D) (h_step_39816 : D ≤ h * T) (ho : 0 ≤ o) :
    AuxStruct74 ((h * T) ^ 9) (T ^ 2) T⁻¹ ∧ (5 * m)⁻¹ ≤ T ^ 2 ∧ 5 * m ≤ T ^ 2 ∧ R' ≤ T ^ 2 ∧ σ ≤ T ^ 2 ∧
    D ≤ (h * T) ^ 9 / 10 ^ 9 ∧
    R' + 20 * (5 * m) * σ * (1 + Real.log (σ / T⁻¹)) + 1 ≤ T ^ 2 ∧
    D + (T ^ 2) ^ 6 * Real.log ((h * T) ^ 9) ≤ (h * T) ^ 9 / 10 ^ 9 ∧
    R' + 20 * (5 * m) * σ * (1 + Real.log (σ / T⁻¹)) + 1 + T⁻¹ ≤ T ^ 2 ∧
    D + (T ^ 2) ^ 6 * Real.log ((h * T) ^ 9) + (T ^ 2) ^ 6 * Real.log ((h * T) ^ 9) ≤
      (h * T) ^ 9 / 10 ^ 9 ∧
    (5 * m)⁻¹ * (R' + 20 * (5 * m) * σ * (1 + Real.log (σ / T⁻¹)) + 1 + T⁻¹) + T⁻¹ ≤ R' + Θ ^ 5 ∧
    (5 * m)⁻¹ * (D + (T ^ 2) ^ 6 * Real.log ((h * T) ^ 9) + (T ^ 2) ^ 6 * Real.log ((h * T) ^ 9)) +
      (T ^ 2) ^ 6 * Real.log ((h * T) ^ 9) ≤ (5 * m)⁻¹ * D + T ^ 1300 ∧
    (5 * m)⁻¹ * (o + (2 * (5 * m) + 1) * T⁻¹ + 2 * T⁻¹) + T⁻¹ ≤ o + T ^ (-(49 / 50 : ℝ)) := by
  have aux_sym_9572 : (1 : ℝ) ≤ T := by linarith
  have aux_sym_4786 : (0 : ℝ) < T := by linarith
  have h_step_36657 : (1 : ℝ) ≤ Θ := by linarith
  have h_step_6458 : ∀ k : ℕ, k ≤ 1300 → Θ ^ k ≤ T := fun k hk => (pow_le_pow_right₀ h_step_36657 hk).trans h_step_41210
  have h_step_10836 : T ≤ T ^ 1300 := le_self_pow₀ aux_sym_9572 (by norm_num)
  have h_step_6216 : T ≤ h := h_step_10836.trans h_step_45664
  have h_step_23650 : (1 : ℝ) ≤ h := by linarith
  have aux_sym_8602 : (0 : ℝ) < h := by linarith
  have h_step_17128 : (1 : ℝ) ≤ h * T := one_le_mul_of_one_le_of_one_le h_step_23650 aux_sym_9572
  have h_step_19523 : T ≤ h * T := le_mul_of_one_le_left aux_sym_4786.le h_step_23650
  have h_step_10141 : Real.log T ≤ Θ := (Real.log_le_log aux_sym_4786 h_step_19523).trans h_step_17450
  have aux_sym_7601 : Θ ≤ T := by simpa using h_step_6458 1 (by norm_num)
  have h_step_7507 : Θ ^ 3 ≤ T := h_step_6458 3 (by norm_num)
  have h_step_49754 : Θ ^ 6 ≤ T := h_step_6458 6 (by norm_num)
  have h_step_53901 : (10 : ℝ) ^ 10 ≤ T := by
    have : (100 : ℝ) ^ 5 ≤ Θ ^ 5 := pow_le_pow_left₀ (by norm_num) hΘ 5
    have h5 : Θ ^ 5 ≤ T := h_step_6458 5 (by norm_num)
    norm_num at this ⊢; linarith
  have h_step_23329 : 100 * T ≤ T ^ 2 := by
    calc 100 * T ≤ T * T := mul_le_mul_of_nonneg_right hT aux_sym_4786.le
      _ = T ^ 2 := by ring
  have h_step_10087 : 0 < T⁻¹ := inv_pos.mpr aux_sym_4786
  have h_step_46969 : T⁻¹ ≤ 1 := inv_le_one_of_one_le₀ aux_sym_9572
  have h_step_52940 : σ ≤ T := h_step_40464.trans h_step_7507
  have h_step_8994 : R' ≤ T := by
    have := Real.rpow_le_rpow_of_exponent_le aux_sym_9572 (show (1 / 2 : ℝ) ≤ 1 by norm_num)
    rw [Real.rpow_one] at this; linarith
  have h_step_4520 : AuxStruct74 ((h * T) ^ 9) (T ^ 2) T⁻¹ := by
    have h_step_256 : h * T ≤ (h * T) ^ 9 := le_self_pow₀ h_step_17128 (by norm_num)
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · linarith
    · have := pow_le_pow_left₀ (by norm_num) h_step_53901 2
      norm_num at this ⊢; linarith
    · have h1 : T ^ 2 ≤ (h * T) ^ 2 := pow_le_pow_left₀ aux_sym_4786.le h_step_19523 2
      have h2 : (h * T) ^ 2 ≤ (h * T) ^ 9 := pow_le_pow_right₀ h_step_17128 (by norm_num)
      linarith
    · have h1 : (T ^ 2) ^ 8 ≤ (T * T) ^ 9 := by
        have e1 : (T ^ 2) ^ 8 = T ^ 16 := by ring
        have e2 : (T * T) ^ 9 = T ^ 18 := by ring
        rw [e1, e2]; exact pow_le_pow_right₀ aux_sym_9572 (by norm_num)
      have h2 : (T * T) ^ 9 ≤ (h * T) ^ 9 :=
        pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right h_step_6216 aux_sym_4786.le) 9
      linarith
    · rw [one_div]; exact inv_anti₀ aux_sym_4786 (by linarith only [h_step_23329, hT])
    · exact h_step_46969
    · refine ⟨ω, ?_⟩
      rw [← pow_mul]
      exact (pow_le_pow_right₀ h_step_17128 (by norm_num)).trans hw
  have h_step_23814 : 0 ≤ Real.log (σ / T⁻¹) := by
    rw [div_inv_eq_mul]; exact Real.log_nonneg (one_le_mul_of_one_le_of_one_le hσ1 aux_sym_9572)
  have h_step_36866 : Real.log (σ / T⁻¹) ≤ 2 * Θ := by
    rw [div_inv_eq_mul]
    have h1 : Real.log (σ * T) ≤ Real.log (T * T) :=
      Real.log_le_log (by positivity) (mul_le_mul_of_nonneg_right h_step_52940 aux_sym_4786.le)
    have h2 : Real.log (T * T) = 2 * Real.log T := by
      rw [Real.log_mul (by positivity) (by positivity)]; ring
    linarith only [h1, h2, h_step_10141]
  have hP0 : 0 ≤ σ * (1 + Real.log (σ / T⁻¹)) := by positivity
  have hP : σ * (1 + Real.log (σ / T⁻¹)) ≤ Θ ^ 3 * (3 * Θ) :=
    mul_le_mul h_step_40464 (by linarith) (by linarith) (by positivity)
  have h_step_44034 : 5 * m * (σ * (1 + Real.log (σ / T⁻¹))) ≤ 5 * Θ * (Θ ^ 3 * (3 * Θ)) :=
    mul_le_mul (by linarith) hP hP0 (by positivity)
  have h_step_55618 : 100 * Θ ^ 5 ≤ Θ ^ 6 := by
    have := mul_le_mul_of_nonneg_right hΘ (by positivity : (0 : ℝ) ≤ Θ ^ 5)
    have e : Θ * Θ ^ 5 = Θ ^ 6 := by ring
    linarith
  have h_step_40758 : 100 * Θ ^ 4 ≤ Θ ^ 5 := by
    have := mul_le_mul_of_nonneg_right hΘ (by positivity : (0 : ℝ) ≤ Θ ^ 4)
    have e : Θ * Θ ^ 4 = Θ ^ 5 := by ring
    linarith
  have aux_sym_2418 : 5 * Θ * (Θ ^ 3 * (3 * Θ)) = 15 * Θ ^ 5 := by ring
  have h_step_27128 : Θ ^ 3 * (3 * Θ) = 3 * Θ ^ 4 := by ring
  have aux_sym_3783 : R' + 20 * (5 * m) * σ * (1 + Real.log (σ / T⁻¹)) + 1 =
      R' + 20 * (5 * m * (σ * (1 + Real.log (σ / T⁻¹)))) + 1 := by ring
  have aux_sym_4352 : R' + 20 * (5 * m) * σ * (1 + Real.log (σ / T⁻¹)) + 1 ≤ 5 * T := by
    rw [aux_sym_3783]; linarith only [h_step_8994, h_step_44034, aux_sym_2418, h_step_55618, h_step_49754, aux_sym_9572]
  have h_step_34078 : Real.log ((h * T) ^ 9) = 9 * Real.log (h * T) := by
    rw [Real.log_pow]; push_cast; ring
  have h_step_26006 : 0 ≤ Real.log (h * T) := Real.log_nonneg h_step_17128
  have h_step_18322 : 0 ≤ (T ^ 2) ^ 6 * Real.log ((h * T) ^ 9) := by rw [h_step_34078]; positivity
  have h_step_12023 : (T ^ 2) ^ 6 * Real.log ((h * T) ^ 9) ≤ T ^ 13 := by
    rw [h_step_34078]
    have e : (T ^ 2) ^ 6 = T ^ 12 := by ring
    rw [e]
    have h_step_23776 : 9 * Θ ≤ Θ * Θ := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    have h_step_8675 : Θ ^ 2 ≤ T := h_step_6458 2 (by norm_num)
    have aux_sym_1340 : Θ * Θ = Θ ^ 2 := by ring
    have h_step_256 : 9 * Real.log (h * T) ≤ T := by linarith only [h_step_23776, h_step_8675, aux_sym_1340, h_step_17450]
    calc T ^ 12 * (9 * Real.log (h * T)) ≤ T ^ 12 * T := mul_le_mul_of_nonneg_left h_step_256 (by positivity)
      _ = T ^ 13 := by ring
  have h_step_51472 : h * T ^ 17 ≤ (h * T) ^ 9 := by
    have h_step_21241 : T ^ 8 ≤ h ^ 8 := pow_le_pow_left₀ aux_sym_4786.le h_step_6216 8
    have e1 : (h * T) ^ 9 = h * h ^ 8 * T ^ 9 := by ring
    have e2 : h * T ^ 17 = h * T ^ 8 * T ^ 9 := by ring
    rw [e1, e2]; gcongr
  have h_step_24151 : 10 * (h * T ^ 16) ≤ (h * T) ^ 9 / 10 ^ 9 := by
    rw [le_div_iff₀ (by norm_num)]
    have e : h * T ^ 17 = (h * T ^ 16) * T := by ring
    have h0 : 0 ≤ h * T ^ 16 := by positivity
    nlinarith only [mul_le_mul_of_nonneg_left h_step_53901 h0, h_step_51472, e]
  have h_step_18917 : ∀ k : ℕ, k ≤ 16 → T ^ k ≤ h * T ^ 16 := fun k hk =>
    (pow_le_pow_right₀ aux_sym_9572 hk).trans (le_mul_of_one_le_left (by positivity) h_step_23650)
  have h_step_23120 : h * T ≤ h * T ^ 16 := by
    have h2 : T ≤ T ^ 16 := le_self_pow₀ aux_sym_9572 (by norm_num)
    exact mul_le_mul_of_nonneg_left h2 aux_sym_8602.le
  have h_step_36347 : T ^ 13 ≤ h * T ^ 16 := h_step_18917 13 (by norm_num)
  have h_step_33129 : 3 * T ^ 13 ≤ T ^ 1300 := by
    have h1 : 3 * T ^ 13 ≤ T ^ 14 := by
      have h3 := mul_le_mul_of_nonneg_left (by linarith : (3 : ℝ) ≤ T) (pow_pos aux_sym_4786 13).le
      have e : T ^ 14 = T ^ 13 * T := by ring
      linarith only [h3, e]
    exact h1.trans (pow_le_pow_right₀ aux_sym_9572 (by norm_num))
  have h_step_1435 : (6 : ℝ) ^ 50 ≤ T :=
    (pow_le_pow_left₀ (by norm_num) (by linarith : (6 : ℝ) ≤ Θ) 50).trans (h_step_6458 50 (by norm_num))
  have aux_sym_10106 : (6 : ℝ) ≤ T ^ (1 / 50 : ℝ) := by
    have aux_sym_8197 : ((6 : ℝ) ^ 50) ^ (1 / 50 : ℝ) = 6 := by
      rw [show (1 / 50 : ℝ) = ((50 : ℕ) : ℝ)⁻¹ by norm_num]
      exact Real.pow_rpow_inv_natCast (by norm_num) (by norm_num)
    rw [← aux_sym_8197]
    exact Real.rpow_le_rpow (by positivity) h_step_1435 (by norm_num)
  have h_step_39840 : T ^ (-(49 / 50 : ℝ)) = T ^ (1 / 50 : ℝ) * T⁻¹ := by
    rw [← Real.rpow_neg_one, ← Real.rpow_add aux_sym_4786]; norm_num
  have h_step_26242 : 6 * T⁻¹ ≤ T ^ (-(49 / 50 : ℝ)) := by
    rw [h_step_39840]; exact mul_le_mul_of_nonneg_right aux_sym_10106 h_step_10087.le
  have hc0 : (0 : ℝ) ≤ (5 * m)⁻¹ := by positivity
  have hc1 : (5 * m)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  have aux_sym_7610 : (5 * m)⁻¹ * (5 * m) = 1 := inv_mul_cancel₀ (by positivity)
  have h_step_37337 : 0 ≤ h * T ^ 16 := by positivity
  have h_step_26633 : (1 : ℝ) ≤ Θ ^ 4 := one_le_pow₀ h_step_36657
  refine ⟨h_step_4520, hc1.trans (one_le_pow₀ aux_sym_9572), by linarith only [h_step_22233, aux_sym_7601, h_step_23329, hT],
    by linarith only [h_step_8994, h_step_23329, hT], by linarith only [h_step_52940, h_step_23329, hT],
    by linarith only [h_step_39816, h_step_23120, h_step_24151, h_step_37337], by linarith only [aux_sym_4352, h_step_23329, hT],
    by linarith only [h_step_39816, h_step_23120, h_step_12023, h_step_36347, h_step_24151, h_step_37337], by linarith only [aux_sym_4352, h_step_46969, h_step_23329, hT],
    by linarith only [h_step_39816, h_step_23120, h_step_12023, h_step_36347, h_step_24151, h_step_37337], ?_, ?_, ?_⟩
  · have h1 := mul_le_mul_of_nonneg_right hc1 (by linarith : (0 : ℝ) ≤ R')
    have h2 := mul_le_mul_of_nonneg_right hc1 (by positivity : (0 : ℝ) ≤ 1 + T⁻¹)
    have h4 : (5 * m)⁻¹ * (R' + 20 * (5 * m) * σ * (1 + Real.log (σ / T⁻¹)) + 1 + T⁻¹) =
        (5 * m)⁻¹ * R' + 20 * ((5 * m)⁻¹ * (5 * m) * (σ * (1 + Real.log (σ / T⁻¹)))) +
          (5 * m)⁻¹ * (1 + T⁻¹) := by ring
    rw [h4, aux_sym_7610, one_mul]
    linarith only [h1, h2, hP, h_step_27128, h_step_46969, h_step_40758, h_step_26633]
  · have h1 := mul_le_mul_of_nonneg_right hc1 (add_nonneg h_step_18322 h_step_18322)
    have h4 : (5 * m)⁻¹ * (D + (T ^ 2) ^ 6 * Real.log ((h * T) ^ 9) + (T ^ 2) ^ 6 * Real.log ((h * T) ^ 9)) =
        (5 * m)⁻¹ * D + (5 * m)⁻¹ * ((T ^ 2) ^ 6 * Real.log ((h * T) ^ 9) +
          (T ^ 2) ^ 6 * Real.log ((h * T) ^ 9)) := by ring
    rw [h4]
    linarith only [h1, h_step_12023, h_step_33129]
  · have h1 := mul_le_mul_of_nonneg_right hc1 ho
    have h2 := mul_le_mul_of_nonneg_right hc1 h_step_10087.le
    have h4 : (5 * m)⁻¹ * (o + (2 * (5 * m) + 1) * T⁻¹ + 2 * T⁻¹) =
        (5 * m)⁻¹ * o + 2 * ((5 * m)⁻¹ * (5 * m)) * T⁻¹ + 3 * ((5 * m)⁻¹ * T⁻¹) := by ring
    rw [h4, aux_sym_7610]
    linarith only [h1, h2, h_step_26242]

end FilterExpNs4

theorem exp_log_le_lem_21 (hH : aux_sym_9833.expNnrealDef_4) : ∃ h_step_15061 : ℕ, ∀ ce : ℕ, h_step_15061 ≤ ce → ∀ aux_sym_8737 cs : ℕ, ∃ C c : ℕ, ∀ (B x : ℝ) (w : aux_sym_9833.AuxNs1686) (sc : AuxStruct286)
    (h η ε Θ : ℝ) (m κ kl aux_sym_2565 N R : ℕ) [NeZero N], ∀ hS : AuxNs3334 ce C c B x sc h η ε Θ m κ kl aux_sym_2565 N R,
    ∀ 𝓔 : Finset (AuxStruct196 κ m → ℤ), finsetDef_284 aux_sym_8737 𝓔 N →
    ∀ (U δ e₁ S Λ e R' D o : ℝ),
      (N : ℝ) * (aux_sym_8737 : ℝ) ^ m * ((κ : ℝ) * m) ^ aux_sym_8737 * (h * sc.T) ^ c ≤ Real.exp (3 * sc.n * Real.log sc.Y) → sc.T ^ (1 / 1000 : ℝ) / 10 ≤ U → U ≤ 9 / 20 * sc.T ^ (1 / 1000 : ℝ) →
      S ≤ sc.T ^ (1 / 1000 : ℝ) → Real.log 𝓔.card + Fintype.card (AuxStruct196 κ m) * Real.log N ≤ S →
      0 ≤ Λ → Λ ≤ sc.T ^ (1 / 100 : ℝ) → 0 ≤ D → D ≤ h * sc.T → 1 ≤ R' → R' ≤ sc.T ^ (1 / 2 : ℝ) →
      0 ≤ δ → 0 ≤ e₁ → 0 ≤ e → 0 ≤ o →
      (∀ (Q : ℕ) [NeZero Q], (∃ k : ℕ, Q = 2 ^ k) → (N : ℝ) * (aux_sym_8737 : ℝ) ^ m * ((κ : ℝ) * m) ^ aux_sym_8737 * (h * sc.T) ^ c ≤ Q → (3 * sc.n * Real.log sc.Y) ≤ Real.log Q → Real.log Q ≤ U →
        ∀ J : ∀ α : AuxStruct196 κ m, w.AuxNs3805 sc Q ((auxDef_12788 η m α.2).aux_sym_3831 h η),
          Le (zmodFinsetDef_27 𝓔 N Q) (AuxStruct302.smul (m : ℝ≥0) (AuxStruct302.aux_decl_151 fun α => (J α).toAuxStruct96.toAuxStruct302)) (aux_sym_2578 (w := w) 𝓔 N (nnrealDef_219 h) R)
            (δ * Real.sqrt (Fintype.card (AuxStruct196 κ m)))) →
      (∀ (N₁ : ℕ) [NeZero N₁], (N₁ : ℝ) * (aux_sym_8737 : ℝ) ^ m * ((κ : ℝ) * m) ^ aux_sym_8737 * sc.T ^ cs ≤ N →
          ((aux_sym_8737 : ℝ) / ε) ^ m * sc.T ^ cs ≤ N₁ →
          ∀ ζ : ∀ α : AuxStruct196 κ m, ZmodDistLogStruct2 w sc N₁ (nnrealFinsetIndicatorDef_8 hS.aux_sym_7090 kl kl aux_sym_2565 α), (∀ α, aux_sym_7357.ZmodNnrealStruct (ζ α)) →
          Le (zmodFinsetDef_5 (𝓔 := 𝓔) (N₁ := N₁)) (aux_sym_2578 (w := w) 𝓔 N (nnrealDef_219 h) R) (AuxStruct302.smul (5 * m : ℝ≥0) (AuxStruct302.aux_decl_151 fun α => (ζ α).toAuxStruct302)) e₁) →
      AuxNs462 (aux_sym_2578 (w := w) 𝓔 N (nnrealDef_219 h) R) S Λ e → AuxNs243 (aux_sym_2578 (w := w) 𝓔 N (nnrealDef_219 h) R) R' D o →
      AuxNs462 (zmodNnrealFinsetDef_7 (w := w) 𝓔 N (nnrealDef_219 h) R) S (Λ + 2) (e + aux_sym_7357.aux_decl_302 sc 9) ∧
        AuxNs243 (zmodNnrealFinsetDef_7 (w := w) 𝓔 N (nnrealDef_219 h) R) (R' + Θ ^ C) ((5 * m : ℝ)⁻¹ * D + sc.T ^ c) (o + sc.T ^ (-(49 / 50 : ℝ))) := by
  refine ⟨0, fun ce _ aux_sym_8737 cs => ⟨aux_sym_8737 + 20, 1300, ?_⟩⟩
  intro B x w sc h η ε Θ m κ kl aux_sym_2565 N R _ hS 𝓔 h_step_34279 U δ e₁ S Λ e R' D o _ _ _ _ hSc h_step_24673 _ hD0 h_step_39816 hR1 hRT _ _ he ho _ _
    hMod h_step_50180
  have hC : ((aux_sym_8737 + 20 : ℕ) : ℝ) = (aux_sym_8737 : ℝ) + 20 := by push_cast; ring
  have h_step_36125 := hS.fld_1783
  rw [hC] at h_step_36125
  have h_step_36657 : (1 : ℝ) ≤ Θ := by linarith [hS.aux_sym_1209]
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hS.m_pos
  have h_step_41783 : 1 ≤ κ := by
    have hε := hS.ε_pos
    have h_step_28972 : 1 ≤ ε⁻¹ := by rw [← one_div, le_div_iff₀ hε]; linarith [hS.aux_sym_4997]
    have h1 : (1 : ℝ) ≤ ε⁻¹ ^ 2 := one_le_pow₀ h_step_28972
    have h2 : (1 : ℝ) ≤ κ := by rw [hS.fld_690]; exact h1.trans (Nat.le_ceil _)
    exact_mod_cast h2
  have h_step_9480 : (1 : ℝ) ≤ κ := by exact_mod_cast h_step_41783
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne N)
  have h_step_2706 : 0 ≤ Real.log N := Real.log_nonneg hN1
  obtain ⟨σ, hσ1, h_step_40464, h_step_50796⟩ := FilterExpNs4.log_le_lem_590 hS.aux_sym_1209 h_step_9480 hS.fld_1792 hm1 hS.fld_2815 h_step_2706 hS.aux_sym_9794
    (Nat.cast_nonneg aux_sym_8737) (by linarith)
  have hcard : Real.log (Fintype.card (aux_sym_8954 𝓔 N)) ≤ σ ^ 2 :=
    (FilterLogNs4.log_le_lem_513 aux_sym_8737 𝓔 N hS.m_pos h_step_41783 h_step_34279).trans h_step_50796
  obtain ⟨h_step_4520, hc1, h_step_36804, h_step_2433, h_step_7117, aux_sym_1538, aux_sym_4352, aux_sym_5488, h_step_19514, h_step_56180, h_step_10213, h_step_3639, h_step_4683⟩ :=
    FilterExpNs4.log_le_lem_596 sc.ω sc.aux_sym_5686 hS.aux_sym_1209 hS.fld_2450 hS.aux_sym_4392.fld_2143 hS.log_fld_11 hS.aux_sym_4392.fld_1990 hm1 hS.fld_2815 hσ1 h_step_40464
      hR1 hRT hD0 h_step_39816 ho
  have h_step_17369 : Θ ^ 5 ≤ Θ ^ (aux_sym_8737 + 20) := pow_le_pow_right₀ h_step_36657 (by omega)
  have h_step_50144 : Real.log (Fintype.card ↥𝓔) ≤ S := by
    rw [Fintype.card_coe]
    have : 0 ≤ (Fintype.card (AuxStruct196 κ m) : ℝ) * Real.log N := mul_nonneg (Nat.cast_nonneg _) h_step_2706
    linarith
  haveI : Nonempty ↥𝓔 := h_step_34279.1.to_subtype
  have h_step_1806 : 0 ≤ aux_sym_7357.aux_decl_302 sc 9 := by unfold aux_sym_7357.aux_decl_302; exact Real.rpow_nonneg (by linarith [sc.aux_sym_5686]) _
  have aux_sym_3024 := FilterExpNs4.aux_le_lem_812 hm1 h_step_24673 he h_step_1806
  refine ⟨?_, ?_⟩
  ·
    unfold zmodNnrealFinsetDef_7
    refine aux_lem_4921 (of_nnreal_lem_76 ((5 * m : ℝ≥0)⁻¹) (aux_lem_30519 (aux_lem_29905 (AuxNs207.aux_lem_18682 _)
      (of_log_nnreal_lem_14 (5 * m : ℝ≥0) Prod.fst h_step_50144 hMod)))) ?_ ?_
    · simpa only [NNReal.coe_inv, NNReal.coe_mul, NNReal.coe_natCast, NNReal.coe_ofNat] using aux_sym_3024.1
    · simpa only [NNReal.coe_inv, NNReal.coe_mul, NNReal.coe_natCast, NNReal.coe_ofNat] using aux_sym_3024.2
  ·
    unfold zmodNnrealFinsetDef_7
    refine aux_lem_32701 (aux_lem_31831 h_step_4520 ((5 * m : ℝ≥0)⁻¹) ?c1 ?aux_sym_1252 h_step_56180
      (log_lem_6 h_step_4520 ?r2 aux_sym_5488 (aux_lem_9576 (AuxNs207.aux_lem_18682 _)
        (log_of_nnreal_lem_4 h_step_4520 (5 * m : ℝ≥0) ?h_step_16186 Prod.fst hσ1 h_step_7117 ?hH h_step_2433 aux_sym_1538 h_step_50180)))) ?R ?D ?O
    case hH =>
      intro X hX
      open aux_sym_4249.aux_sym_1256.aux_sym_1069 in
      exact (aux_le_lem_9674 hX.1 fun ω ω' h => by simp only [h]).trans ((AuxNs2909.H hX).le.trans hcard)
    case c1 => simpa only [NNReal.coe_inv, NNReal.coe_mul, NNReal.coe_natCast, NNReal.coe_ofNat] using hc1
    case h_step_16186 => simpa only [NNReal.coe_mul, NNReal.coe_natCast, NNReal.coe_ofNat] using h_step_36804
    case r2 => simpa only [NNReal.coe_mul, NNReal.coe_natCast, NNReal.coe_ofNat] using aux_sym_4352
    case aux_sym_1252 => simpa only [NNReal.coe_mul, NNReal.coe_natCast, NNReal.coe_ofNat] using h_step_19514
    case R =>
      simp only [NNReal.coe_inv, NNReal.coe_mul, NNReal.coe_natCast, NNReal.coe_ofNat]
      exact h_step_10213.trans (add_le_add (le_refl R') h_step_17369)
    case D => simpa only [NNReal.coe_inv, NNReal.coe_mul, NNReal.coe_natCast, NNReal.coe_ofNat] using h_step_3639
    case O => simpa only [NNReal.coe_inv, NNReal.coe_mul, NNReal.coe_natCast, NNReal.coe_ofNat] using h_step_4683

end aux_sym_10207.Base.AuxNs2239
