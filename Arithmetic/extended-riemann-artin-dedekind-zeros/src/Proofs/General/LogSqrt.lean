module

public import Proofs.Measure.MeasureMatrixDet16
public import Proofs.General.LogSqrtLe15

@[expose] public section

noncomputable section

namespace aux_sym_10207.AuxNs259.AuxNs5643

set_option maxHeartbeats 800000 in
theorem aux_sym_5639 (C₀ T h Θ Λ r M L R D o aux_sym_491 h_step_20693 ch : ℝ) (hC₀ : 1 ≤ C₀) (hT : 100 ≤ T) (hΘ : 100 ≤ Θ)
    (aux_sym_7601 : Θ ^ (10000 * (⌈1000 * C₀⌉₊ + 1)) ≤ T) (h_step_6216 : T ^ (10000 * (⌈1000 * C₀⌉₊ + 1)) ≤ h)
    (hΛ : (h * T) ^ (10000 * (⌈1000 * C₀⌉₊ + 1)) ≤ Λ) (h_step_36435 : Real.log (h * T) ≤ Θ) (hr : 1 ≤ r)
    (hrM : r + 1 ≤ M) (h_step_45788 : M ≤ Θ) (aux_sym_9303 : 1 ≤ L) (h_step_35979 : L ≤ Θ)
    (h_step_32113 : 1000 * C₀ * r ^ 2 * (R + Real.sqrt (M * L) * Real.log T) * (2 / 5 * h) ≤ aux_sym_491)
    (h_step_23884 : aux_sym_491 ≤ 2 / 5 * h * Θ ^ (1000 * C₀)) (hD0 : 0 ≤ D) (hD1 : D ≤ h * T) (hR : 1 ≤ R) (h_step_6475 : 0 ≤ o)
    (h_step_6791 : o ≤ T ^ (-(6 / 10 : ℝ))) (h_step_12390 : 0 ≤ h_step_20693) (h_step_31800 : h_step_20693 ≤ R + o) (h_step_55311 : 0 ≤ ch) (h_step_11202 : ch ≤ (r + 1) ^ 2) :
    let S := (h * T) ^ 3
    let σ := Real.sqrt (M * L) + 1
    let aux_sym_6930 := (r + 1) ^ 2 * (R + T⁻¹)
    let aux_sym_10287 := ch * D + (r + 1) ^ 2 * T ^ 6 * Real.log S
    let aux_sym_3410 := aux_sym_6930 + 20 * (r + 1) * σ * (1 + Real.log (σ / T⁻¹)) + r + 2
    let aux_sym_1348 := aux_sym_10287 + (r + 2) * T ^ 6 * Real.log S
    let aux_sym_8995 := (r + 1) ^ 2 * (o + T⁻¹) + (2 * r + r + 3) * T⁻¹
    let ν := Real.sqrt (r ^ 3) * h_step_20693
    let ϖ := 2 / 5 * h
    let h_step_30028 := 3 * (aux_sym_491 / ϖ) + C₀ * (aux_sym_8995 + T⁻¹ + 1 / ϖ)
    let h_step_43748 := 10 * aux_sym_1348 + C₀ * (ϖ * (ν + aux_sym_8995 + 1) ^ 2 + aux_sym_491 * Real.log (6 * aux_sym_491) / ϖ + T ^ 6 * Real.log S)
    (0 < h ∧ 100 ≤ S ∧ 10 ^ 9 ≤ T ∧ T ≤ S ∧ T ^ 8 ≤ S ∧ 1 / T ≤ T⁻¹ ∧ T⁻¹ ≤ 1 ∧ S ^ 140 ≤ Λ) ∧
    ((r + 1) ^ 2 * (R + 1) ≤ T ∧ (r + 1) ^ 2 * (D + T ^ 6 * Real.log S) ≤ S / 10 ^ 9) ∧
    (r ≤ T ∧ 1 ≤ σ ∧ σ ≤ T ∧ M * L ≤ σ ^ 2 ∧ aux_sym_3410 ≤ T ∧ aux_sym_1348 ≤ S / 10 ^ 9) ∧
    (1 ≤ ϖ ∧ 0 ≤ aux_sym_3410 ∧ 0 ≤ aux_sym_8995 ∧ 0 ≤ aux_sym_1348 ∧ ϖ * (4 * aux_sym_3410 + 4 * aux_sym_8995 + 2) + 4 ≤ aux_sym_491 ∧
      aux_sym_491 / ϖ + 4 * aux_sym_3410 + 4 * aux_sym_8995 + 10 ≤ T ∧
      C₀ * (10 * aux_sym_1348 + ϖ * (ν + aux_sym_8995 + 1) ^ 2 + aux_sym_491 * Real.log (6 * aux_sym_491) / ϖ + T ^ 6 * Real.log S) ≤ S / 10 ^ 9) ∧
    ((10 * r)⁻¹ ≤ T ∧ h_step_30028 ≤ T ∧ h_step_43748 ≤ S / 10 ^ 9) ∧
    ((10 * r)⁻¹ * h_step_30028 + T⁻¹ ≤ aux_sym_491 / ϖ + 2 ∧
      (10 * r)⁻¹ * h_step_43748 + T ^ 6 * Real.log S ≤
        (10 * r)⁻¹ * (10 * ch * D + 1000 * C₀ * ϖ * r ^ 3 * (h_step_20693 + 1) ^ 2) + T ^ (10000 * (⌈1000 * C₀⌉₊ + 1)) ∧
      (10 * r)⁻¹ * (C₀ * (aux_sym_8995 + T⁻¹ + 1 / ϖ)) + T⁻¹ ≤ 1000 * C₀ * r ^ 2 * o + T ^ (-(9 / 10 : ℝ))) ∧
    ((10 * r)⁻¹ * (C₀ * (ν + aux_sym_8995 + 1)) ≤ 1000 * C₀ * Real.sqrt r * (h_step_20693 + 1) ∧
      M * L ≤ T ^ (1 / 1000 : ℝ) ∧ (10 * r)⁻¹ * (3 * (8 * r)) ≤ 100 ∧
      (10 * r)⁻¹ * (3 * (0 + 2 / ϖ)) ≤ 1000 * C₀ / T) := by
  obtain ⟨K, h_step_13652⟩ : ∃ K : ℕ, K = ⌈1000 * C₀⌉₊ + 1 := ⟨_, rfl⟩
  rw [← h_step_13652] at aux_sym_7601 h_step_6216 hΛ ⊢
  intro S σ aux_sym_6930 aux_sym_10287 aux_sym_3410 aux_sym_1348 aux_sym_8995 ν ϖ h_step_30028 h_step_43748
  have hSd : S = (h * T) ^ 3 := rfl
  have h_step_15412 : σ = Real.sqrt (M * L) + 1 := rfl
  have h_step_31607 : aux_sym_6930 = (r + 1) ^ 2 * (R + T⁻¹) := rfl
  have h_step_6770 : aux_sym_10287 = ch * D + (r + 1) ^ 2 * T ^ 6 * Real.log S := rfl
  have h_step_21885 : aux_sym_3410 = aux_sym_6930 + 20 * (r + 1) * σ * (1 + Real.log (σ / T⁻¹)) + r + 2 := rfl
  have h_step_21187 : aux_sym_1348 = aux_sym_10287 + (r + 2) * T ^ 6 * Real.log S := rfl
  have h_step_551 : aux_sym_8995 = (r + 1) ^ 2 * (o + T⁻¹) + (2 * r + r + 3) * T⁻¹ := rfl
  have h_step_40247 : ν = Real.sqrt (r ^ 3) * h_step_20693 := rfl
  have h_step_42201 : ϖ = 2 / 5 * h := rfl
  have h_step_2783 : h_step_30028 = 3 * (aux_sym_491 / ϖ) + C₀ * (aux_sym_8995 + T⁻¹ + 1 / ϖ) := rfl
  have h_step_20548 : h_step_43748 = 10 * aux_sym_1348 + C₀ * (ϖ * (ν + aux_sym_8995 + 1) ^ 2 + aux_sym_491 * Real.log (6 * aux_sym_491) / ϖ +
      T ^ 6 * Real.log S) := rfl
  clear_value S σ aux_sym_6930 aux_sym_10287 aux_sym_3410 aux_sym_1348 aux_sym_8995 ν ϖ h_step_30028 h_step_43748
  obtain ⟨Q, u, X, Y, hA, h_step_17061, h_step_44492, h_step_18386, h_step_22811, h_step_21928, aux_sym_3960, h_step_43072, h_step_21030, h_step_44591, h_step_35917, h_step_29072, h_step_14626, h_step_44188,
      h_step_18596, h_step_7341, h_step_38045, h_step_37858, h_step_15328, h_step_21473, h_step_23213, h_step_53951, h_step_32888, h_step_36216, h_step_41985, h_step_9175, h_step_53406, aux_sym_6200, hW,
      h_step_30850, h_step_28333⟩ :=
    aux_sym_7899.aux_lem_53 C₀ T h Θ Λ r M L R aux_sym_491 o S σ ϖ K D ch h_step_20693 aux_sym_6930 aux_sym_10287 aux_sym_3410 aux_sym_1348 aux_sym_8995 ν h_step_13652 hC₀ hT hΘ aux_sym_7601 h_step_6216 hΛ h_step_36435 hr hrM h_step_45788 aux_sym_9303 h_step_35979 h_step_32113 h_step_23884 hR h_step_6791 hSd h_step_15412 h_step_42201 hD0 hD1 h_step_55311 h_step_11202 h_step_6475 h_step_12390 h_step_31800 h_step_31607 h_step_6770
      h_step_21885 h_step_21187 h_step_551 h_step_40247
  unfold AuxNs2.logSqrtDef_8 at hA
  obtain ⟨h_step_17269, hud, h_step_37235, h_step_53363, hK, h_step_36657, aux_sym_4786, aux_sym_9572, hr0, aux_sym_9176, h_step_8675, h_step_33621, h_step_17208, h_step_8187, h_step_41863, hQp,
      h_step_12739, hQs, h_step_18932, h_step_30416, aux_sym_8602, h_step_23650, aux_sym_9449, aux_sym_799, h_step_47700, h_step_34786, h_step_24165, h_step_44170, h_step_10530, h_step_38512, h_step_29440,
      hu0, h_step_37183, hu1, h_step_3958, h_step_29543, h_step_22072, h_step_55912, htu, aux_sym_1189, h_step_23451, h_step_13519, h_step_42826, h_step_17128, h_step_10141, h_step_34078,
      h_step_40973, h_step_4669, h_step_24629, h_step_23100, hs0, aux_sym_4074, hs1, h_step_56017, hσ1, h_step_50796, h_step_52940, aux_sym_6910, h_step_8590, h_step_36901, h_step_41741,
      h_step_53166, aux_sym_4352, h_step_27169, h_step_26918, h_step_31162, aux_sym_6679, h_step_36940, h_step_36071, h_step_5091, h_step_19509, h_step_8895, h_step_51715, h_step_27150, h_step_21073,
      h_step_10458, h_step_55350, h_step_40929, h_step_25418, h_step_19514, h_step_30077, h_step_12424, h_step_31449, aux_sym_2979, h_step_5093, h_step_33655, h_step_47424, h_step_52560, h_step_37103,
      h_step_40752, hS, aux_sym_9862, hTS, h_step_18991, h_step_5649, h_step_18481⟩ := hA
  have h_step_49950 : 0 < (10 * r)⁻¹ := inv_pos.2 (by linarith)
  have h_step_25125 : (10 * r)⁻¹ * r = 1 / 10 := by rw [mul_inv, inv_mul_cancel_right₀ hr0.ne']; norm_num
  have h_step_35943 : (10 * r)⁻¹ ≤ 1 / 10 := by
    linarith [mul_le_mul_of_nonneg_left hr h_step_49950.le]
  have h_step_5998 : h_step_30028 ≤ T := by
    rw [h_step_2783]
    have a1 : C₀ * (aux_sym_8995 + T⁻¹ + 1 / ϖ) ≤ Q * 3 := mul_le_mul h_step_36940 (by linarith) (by linarith) h_step_17208.le
    have a2 : 6 * Q ≤ Q ^ 2 := by rw [sq]; exact mul_le_mul_of_nonneg_right (by linarith) h_step_17208.le
    have a3 := hQp 2 (by norm_num)
    linarith
  have h_step_9209 : h_step_43748 ≤ S / 10 ^ 9 := by
    rw [h_step_20548]
    have a1 : 10 * aux_sym_1348 ≤ C₀ * (10 * aux_sym_1348) := le_mul_of_one_le_left (by linarith) hC₀
    linarith
  have h_step_37473 : C₀ * (aux_sym_8995 + T⁻¹ + 1 / ϖ) ≤ 1 := by
    have a1 : aux_sym_8995 + T⁻¹ + 1 / ϖ ≤ 7 * Q ^ 2 * u⁻¹ := by
      have := mul_le_mul_of_nonneg_right (one_le_pow₀ (n := 2) h_step_8187) h_step_29543.le
      linarith
    have a2 : C₀ * (aux_sym_8995 + T⁻¹ + 1 / ϖ) ≤ Q * (7 * Q ^ 2 * u⁻¹) :=
      mul_le_mul h_step_36940 a1 (by linarith) h_step_17208.le
    have a3 : 7 * Q ^ 3 * u⁻¹ ≤ Q ^ 4 * u⁻¹ :=
      mul_le_mul_of_nonneg_right (hQs 3 7 (by norm_num)) h_step_29543.le
    have aux_sym_6438 := h_step_13519 4 (by norm_num)
    linarith
  have h_step_21334 : (10 * r)⁻¹ * h_step_30028 + T⁻¹ ≤ aux_sym_491 / ϖ + 2 := by
    rw [h_step_2783]
    have a1 : (10 * r)⁻¹ * (3 * (aux_sym_491 / ϖ)) ≤ 1 * (aux_sym_491 / ϖ) := by
      rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (by linarith) h_step_8895
    have a2 : (10 * r)⁻¹ * (C₀ * (aux_sym_8995 + T⁻¹ + 1 / ϖ)) ≤ (10 * r)⁻¹ * 1 :=
      mul_le_mul_of_nonneg_left h_step_37473 h_step_49950.le
    linarith
  have h_step_37889 : (10 * r)⁻¹ * h_step_43748 + T ^ 6 * Real.log S ≤
      (10 * r)⁻¹ * (10 * ch * D + 1000 * C₀ * ϖ * r ^ 3 * (h_step_20693 + 1) ^ 2) + T ^ (10000 * K) := by
    have aux_sym_5336 : (ν + aux_sym_8995 + 1) ^ 2 ≤ 1000 * r ^ 3 * (h_step_20693 + 1) ^ 2 := by
      have a1 : ν + aux_sym_8995 + 1 ≤ 2 * (r * Real.sqrt r) * (h_step_20693 + 1) := by
        rw [h_step_40247, h_step_19514]
        linarith [mul_le_mul_of_nonneg_right h_step_30077 (by linarith : (0 : ℝ) ≤ h_step_20693 + 1)]
      have a2 : (ν + aux_sym_8995 + 1) ^ 2 ≤ (2 * (r * Real.sqrt r) * (h_step_20693 + 1)) ^ 2 :=
        pow_le_pow_left₀ h_step_53406 a1 2
      have a3 : (2 * (r * Real.sqrt r) * (h_step_20693 + 1)) ^ 2 = 4 * r ^ 3 * (h_step_20693 + 1) ^ 2 := by
        rw [show (2 * (r * Real.sqrt r) * (h_step_20693 + 1)) ^ 2 = 4 * (r * Real.sqrt r) ^ 2 * (h_step_20693 + 1) ^ 2 by ring,
          h_step_31449]
      have aux_sym_6438 : 0 ≤ r ^ 3 * (h_step_20693 + 1) ^ 2 := mul_nonneg (pow_pos hr0 3).le (sq_nonneg _)
      linarith
    have k1' : C₀ * (ϖ * (ν + aux_sym_8995 + 1) ^ 2) ≤ 1000 * C₀ * ϖ * r ^ 3 * (h_step_20693 + 1) ^ 2 := by
      have := mul_le_mul_of_nonneg_left aux_sym_5336 (mul_nonneg aux_sym_9176 h_step_47700.le)
      linarith
    obtain ⟨V, h_step_9243⟩ : ∃ V : ℝ, V = 10 * (((r + 1) ^ 2 + (r + 2)) * (T ^ 6 * Real.log S)) +
        C₀ * (aux_sym_491 * Real.log (6 * aux_sym_491) / ϖ + T ^ 6 * Real.log S) := ⟨_, rfl⟩
    have aux_sym_5555 : 0 ≤ V := by
      rw [h_step_9243]
      have := mul_nonneg (add_nonneg (sq_nonneg (r + 1)) (by linarith : (0 : ℝ) ≤ r + 2)) h_step_21928
      have := mul_nonneg aux_sym_9176 (add_nonneg h_step_10458 h_step_21928)
      linarith
    have aux_sym_3657 : V + T ^ 6 * Real.log S ≤ T ^ (10000 * K) := by
      rw [h_step_9243]
      have aux_sym_8407 : T ^ 6 * Real.log S ≤ 3 * Q * T ^ 6 := by
        linarith [mul_le_mul_of_nonneg_left h_step_4669 aux_sym_2979.le]
      have aux_sym_3389 : (r + 1) ^ 2 + (r + 2) ≤ 2 * Q ^ 2 := by
        linarith [le_self_pow₀ h_step_8187 (by norm_num : 2 ≠ 0)]
      have aux_sym_6691 : ((r + 1) ^ 2 + (r + 2)) * (T ^ 6 * Real.log S) ≤ (2 * Q ^ 2) * (3 * Q * T ^ 6) :=
        mul_le_mul aux_sym_3389 aux_sym_8407 h_step_21928 (by positivity)
      have aux_sym_9087 : C₀ * (aux_sym_491 * Real.log (6 * aux_sym_491) / ϖ + T ^ 6 * Real.log S) ≤
          Q * (3 * Q ^ 2 + 3 * Q * T ^ 6) :=
        mul_le_mul h_step_36940 (by linarith) (add_nonneg h_step_10458 h_step_21928) h_step_17208.le
      have aux_sym_7089 : Q ^ 3 ≤ Q ^ 3 * T ^ 6 := le_mul_of_one_le_right (pow_pos h_step_17208 3).le h_step_5093
      have aux_sym_4226 : Q * T ^ 6 ≤ Q ^ 3 * T ^ 6 :=
        mul_le_mul_of_nonneg_right (le_self_pow₀ h_step_8187 (by norm_num)) aux_sym_2979.le
      have aux_sym_3940 : Q ^ 2 * T ^ 6 ≤ Q ^ 3 * T ^ 6 :=
        mul_le_mul_of_nonneg_right (h_step_12739 2 3 (by norm_num)) aux_sym_2979.le
      have h_step_40029 : 70 * Q ^ 3 * T ^ 6 ≤ Q ^ 4 * T ^ 6 :=
        mul_le_mul_of_nonneg_right (hQs 3 70 (by norm_num)) aux_sym_2979.le
      have aux_sym_1136 : Q ^ 4 * T ^ 6 ≤ T * T ^ 6 := mul_le_mul_of_nonneg_right (hQp 4 (by norm_num)) aux_sym_2979.le
      have aux_sym_3650 : 0 ≤ Q ^ 3 * T ^ 6 := (mul_pos (pow_pos h_step_17208 3) aux_sym_2979).le
      have h_step_54903 : T * T ^ 6 ≤ T ^ (10000 * K) := by
        rw [← pow_succ']; exact pow_le_pow_right₀ aux_sym_9572 (by omega)
      linarith
    have split : h_step_43748 = 10 * (ch * D) + V + C₀ * (ϖ * (ν + aux_sym_8995 + 1) ^ 2) := by
      rw [h_step_20548, h_step_21187, h_step_6770, h_step_9243]; ring
    rw [split]
    have m1 := mul_le_mul_of_nonneg_left k1' h_step_49950.le
    have aux_sym_1112 : (10 * r)⁻¹ * V ≤ V := mul_le_of_le_one_left aux_sym_5555 (by linarith)
    linarith
  have h_step_12200 : (10 * r)⁻¹ * (C₀ * (aux_sym_8995 + T⁻¹ + 1 / ϖ)) + T⁻¹ ≤
      1000 * C₀ * r ^ 2 * o + T ^ (-(9 / 10 : ℝ)) := by
    rw [h_step_23451, h_step_551]
    have p1 : (r + 1) ^ 2 ≤ 4 * r ^ 2 := by
      linarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 3 * r + 1) (by linarith : (0 : ℝ) ≤ r - 1)]
    have h_step_16558 : (10 * r)⁻¹ * r ^ 2 = r / 10 := by rw [sq, ← mul_assoc, h_step_25125]; ring
    have c1 : (10 * r)⁻¹ * (r + 1) ^ 2 ≤ 1000 * r ^ 2 := by
      have := mul_le_mul_of_nonneg_left p1 h_step_49950.le
      linarith
    have c2 := mul_le_mul_of_nonneg_right c1 (mul_nonneg aux_sym_9176 h_step_6475)
    obtain ⟨G, h_step_43943⟩ : ∃ G : ℝ, G = (r + 1) ^ 2 * T⁻¹ + (2 * r + r + 3) * T⁻¹ + T⁻¹ + 1 / ϖ :=
      ⟨_, rfl⟩
    have h_step_44627 : 0 ≤ G := by
      rw [h_step_43943]
      have := mul_nonneg (sq_nonneg (r + 1)) aux_sym_9449.le
      have := mul_nonneg (by linarith : (0 : ℝ) ≤ 2 * r + r + 3) aux_sym_9449.le
      linarith
    have aux_sym_10146 : C₀ * G ≤ Q * (2 * Q ^ 2 * T⁻¹) := by
      refine mul_le_mul h_step_36940 ?_ h_step_44627 h_step_17208.le
      rw [h_step_43943]
      have d1 := mul_le_mul_of_nonneg_right h_step_18386 aux_sym_9449.le
      have d2 := mul_le_mul_of_nonneg_right (by linarith : 2 * r + r + 3 ≤ 3 * Q) aux_sym_9449.le
      have d3 : 3 * Q + 2 ≤ Q ^ 2 := by
        rw [sq]; linarith [mul_le_mul_of_nonneg_right (by linarith : (5 : ℝ) ≤ Q) h_step_17208.le]
      have aux_sym_5663 := mul_le_mul_of_nonneg_right d3 aux_sym_9449.le
      linarith
    have aux_sym_10046 : (10 * r)⁻¹ * (C₀ * G) ≤ C₀ * G :=
      mul_le_of_le_one_left (mul_nonneg aux_sym_9176 h_step_44627) (by linarith)
    have aux_sym_4544 : (2 * Q ^ 3 + 1) * T⁻¹ ≤ u * T⁻¹ := by
      refine mul_le_mul_of_nonneg_right ?_ aux_sym_9449.le
      have e1 : 3 * Q ^ 3 ≤ Q ^ 4 := hQs 3 3 (by norm_num)
      have e2 : Q ^ 4 ≤ Q ^ 1000 := h_step_12739 4 1000 (by norm_num)
      have aux_sym_7858 : 1 ≤ Q ^ 3 := one_le_pow₀ h_step_8187
      linarith
    have split : C₀ * ((r + 1) ^ 2 * (o + T⁻¹) + (2 * r + r + 3) * T⁻¹ + T⁻¹ + 1 / ϖ) =
        C₀ * (r + 1) ^ 2 * o + C₀ * G := by
      rw [h_step_43943]; ring
    rw [split]
    linarith
  have h_step_45101 : (10 * r)⁻¹ * (C₀ * (ν + aux_sym_8995 + 1)) ≤ 1000 * C₀ * Real.sqrt r * (h_step_20693 + 1) := by
    have h_step_10933 : (10 * r)⁻¹ * ν = Real.sqrt r * h_step_20693 / 10 := by
      rw [h_step_40247, h_step_19514]
      calc (10 * r)⁻¹ * (r * Real.sqrt r * h_step_20693) = ((10 * r)⁻¹ * r) * Real.sqrt r * h_step_20693 := by ring
        _ = Real.sqrt r * h_step_20693 / 10 := by rw [h_step_25125]; ring
    have a1 : (10 * r)⁻¹ * (aux_sym_8995 + 1) ≤ (10 * r)⁻¹ * 2 := mul_le_mul_of_nonneg_left (by linarith) h_step_49950.le
    have a2 : 0 ≤ Real.sqrt r * h_step_20693 := mul_nonneg h_step_55350 h_step_12390
    have a3 : (10 * r)⁻¹ * (ν + aux_sym_8995 + 1) ≤ 1000 * Real.sqrt r * (h_step_20693 + 1) := by linarith
    have := mul_le_mul_of_nonneg_left a3 aux_sym_9176
    linarith
  have h_step_8836 : M * L ≤ T ^ (1 / 1000 : ℝ) := by
    have hw0 : 0 < T ^ (1 / 1000 : ℝ) := Real.rpow_pos_of_pos aux_sym_4786 _
    have hw : (T ^ (1 / 1000 : ℝ)) ^ 1000 = T := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul aux_sym_4786.le]; norm_num
    have h_step_37359 : Q ^ 10 ≤ T ^ (1 / 1000 : ℝ) := by
      refine le_of_pow_le_pow_left₀ (n := 1000) (by norm_num) hw0.le ?_
      rw [hw, ← pow_mul]; exact hQp _ (by norm_num)
    have := le_self_pow₀ h_step_8187 (by norm_num : 10 ≠ 0)
    linarith
  have h_step_38873 : (10 * r)⁻¹ * (3 * (8 * r)) ≤ 100 := by linarith
  have h_step_10159 : (10 * r)⁻¹ * (3 * (0 + 2 / ϖ)) ≤ 1000 * C₀ / T := by
    have a1 : 1000 * C₀ / T = 1000 * C₀ * T⁻¹ := div_eq_mul_inv _ _
    have a2 : (2 : ℝ) / ϖ = 2 * (1 / ϖ) := by ring
    have a3 : (10 * r)⁻¹ * (1 / ϖ) ≤ 1 / 10 * T⁻¹ := mul_le_mul h_step_35943 h_step_38512 h_step_10530.le (by norm_num)
    have aux_sym_6438 : T⁻¹ ≤ C₀ * T⁻¹ := le_mul_of_one_le_left aux_sym_9449.le hC₀
    rw [a1, a2]
    linarith
  refine ⟨⟨aux_sym_8602, by linarith, h_step_5649, hTS, h_step_18991, (one_div T).le, aux_sym_799, h_step_18481⟩, ⟨aux_sym_3960, h_step_43072⟩,
    ⟨by linarith, hσ1, h_step_52940, by rw [h_step_15412]; linarith [aux_sym_4074, hs0], h_step_44188.trans (hQp 4 (by norm_num)), h_step_38045⟩,
    ⟨h_step_44170, h_step_14626, h_step_37858, h_step_18596, h_step_23213, h_step_53951, h_step_28333⟩, ⟨by linarith, h_step_5998, h_step_9209⟩, ⟨h_step_21334, h_step_37889, h_step_12200⟩,
    ⟨h_step_45101, h_step_8836, h_step_38873, h_step_10159⟩⟩

end aux_sym_10207.AuxNs259.AuxNs5643
