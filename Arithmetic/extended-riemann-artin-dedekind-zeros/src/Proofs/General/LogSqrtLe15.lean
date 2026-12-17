module

public import Proofs.General.ExpLogSqrt7

@[expose] public section

noncomputable section

namespace aux_sym_10207.AuxNs259.AuxNs5643.aux_sym_7899

set_option maxHeartbeats 800000 in
theorem aux_lem_53 (C₀ T h Θ Λ r M L R aux_sym_491 o S σ ϖ : ℝ) (K : ℕ) (D ch h_step_20693 aux_sym_6930 aux_sym_10287 aux_sym_3410 aux_sym_1348 aux_sym_8995 ν : ℝ) (h_step_13652 : K = ⌈1000 * C₀⌉₊ + 1) (hC₀ : 1 ≤ C₀) (hT : 100 ≤ T) (hΘ : 100 ≤ Θ)
    (aux_sym_7601 : Θ ^ (10000 * K) ≤ T) (h_step_6216 : T ^ (10000 * K) ≤ h) (hΛ : (h * T) ^ (10000 * K) ≤ Λ)
    (h_step_36435 : Real.log (h * T) ≤ Θ) (hr : 1 ≤ r) (hrM : r + 1 ≤ M) (h_step_45788 : M ≤ Θ) (aux_sym_9303 : 1 ≤ L) (h_step_35979 : L ≤ Θ)
    (h_step_32113 : 1000 * C₀ * r ^ 2 * (R + Real.sqrt (M * L) * Real.log T) * (2 / 5 * h) ≤ aux_sym_491)
    (h_step_23884 : aux_sym_491 ≤ 2 / 5 * h * Θ ^ (1000 * C₀)) (hR : 1 ≤ R) (h_step_6791 : o ≤ T ^ (-(6 / 10 : ℝ)))
    (hSd : S = (h * T) ^ 3) (h_step_15412 : σ = Real.sqrt (M * L) + 1) (h_step_42201 : ϖ = 2 / 5 * h)
    (hD0 : 0 ≤ D) (hD1 : D ≤ h * T) (h_step_55311 : 0 ≤ ch) (h_step_11202 : ch ≤ (r + 1) ^ 2) (h_step_6475 : 0 ≤ o) (h_step_12390 : 0 ≤ h_step_20693)
    (h_step_31800 : h_step_20693 ≤ R + o) (h_step_31607 : aux_sym_6930 = (r + 1) ^ 2 * (R + T⁻¹))
    (h_step_6770 : aux_sym_10287 = ch * D + (r + 1) ^ 2 * T ^ 6 * Real.log S)
    (h_step_21885 : aux_sym_3410 = aux_sym_6930 + 20 * (r + 1) * σ * (1 + Real.log (σ / T⁻¹)) + r + 2)
    (h_step_21187 : aux_sym_1348 = aux_sym_10287 + (r + 2) * T ^ 6 * Real.log S)
    (h_step_551 : aux_sym_8995 = (r + 1) ^ 2 * (o + T⁻¹) + (2 * r + r + 3) * T⁻¹) (h_step_40247 : ν = Real.sqrt (r ^ 3) * h_step_20693) :
    ∃ Q u X Y : ℝ, AuxNs2.logSqrtDef_8 C₀ T h Θ Λ r M L R aux_sym_491 o S σ ϖ K Q u X Y ∧
      (r + 1 ≤ Q) ∧ (r + 2 ≤ Q) ∧ ((r + 1) ^ 2 ≤ Q ^ 2) ∧ (T ^ 6 * Real.log S ≤ 3 * Q * Y) ∧
      (0 ≤ T ^ 6 * Real.log S) ∧ ((r + 1) ^ 2 * (R + 1) ≤ T) ∧
      ((r + 1) ^ 2 * (D + T ^ 6 * Real.log S) ≤ S / 10 ^ 9) ∧ (0 ≤ aux_sym_6930) ∧
      (0 ≤ 20 * (r + 1) * σ * (1 + Real.log (σ / T⁻¹))) ∧
      (20 * (r + 1) * σ * (1 + Real.log (σ / T⁻¹)) ≤ 20 * Q ^ 3) ∧ (aux_sym_6930 ≤ 2 * Q ^ 3) ∧ (0 ≤ aux_sym_3410) ∧
      (aux_sym_3410 ≤ Q ^ 4) ∧ (0 ≤ aux_sym_1348) ∧ (aux_sym_1348 ≤ Q ^ 4 * Y) ∧ (aux_sym_1348 ≤ S / 10 ^ 9) ∧ (0 ≤ aux_sym_8995) ∧
      (aux_sym_8995 ≤ 5 * Q ^ 2 * u⁻¹) ∧ (aux_sym_8995 ≤ 1) ∧ (ϖ * (4 * aux_sym_3410 + 4 * aux_sym_8995 + 2) + 4 ≤ aux_sym_491) ∧
      (aux_sym_491 / ϖ + 4 * aux_sym_3410 + 4 * aux_sym_8995 + 10 ≤ T) ∧ (0 ≤ ν) ∧ (h_step_20693 ≤ 2 * Q) ∧ (ν ≤ 2 * Q ^ 3) ∧
      (ν + aux_sym_8995 + 1 ≤ 3 * Q ^ 3) ∧ (0 ≤ ν + aux_sym_8995 + 1) ∧ (ϖ * (ν + aux_sym_8995 + 1) ^ 2 ≤ 9 * Q ^ 6 * Y) ∧
      (10 * aux_sym_1348 + ϖ * (ν + aux_sym_8995 + 1) ^ 2 + aux_sym_491 * Real.log (6 * aux_sym_491) / ϖ + T ^ 6 * Real.log S ≤ Q ^ 7 * Y) ∧
      (0 ≤ 10 * aux_sym_1348 + ϖ * (ν + aux_sym_8995 + 1) ^ 2 + aux_sym_491 * Real.log (6 * aux_sym_491) / ϖ + T ^ 6 * Real.log S) ∧
      (C₀ * (10 * aux_sym_1348 + ϖ * (ν + aux_sym_8995 + 1) ^ 2 + aux_sym_491 * Real.log (6 * aux_sym_491) / ϖ + T ^ 6 * Real.log S) ≤ S / 10 ^ 9) := by
  obtain ⟨Q, u, X, Y, hA⟩ := AuxNs2.aux_lem_53 C₀ T h Θ Λ r M L R aux_sym_491 o S σ ϖ K h_step_13652 hC₀ hT hΘ aux_sym_7601 h_step_6216 hΛ h_step_36435 hr hrM h_step_45788 aux_sym_9303 h_step_35979 h_step_32113 h_step_23884 hR h_step_6791 hSd h_step_15412 h_step_42201
  refine ⟨Q, u, X, Y, hA, ?_⟩
  unfold AuxNs2.logSqrtDef_8 at hA
  obtain ⟨h_step_17269, hud, h_step_37235, h_step_53363, hK, h_step_36657, aux_sym_4786, aux_sym_9572, hr0, aux_sym_9176, h_step_8675, h_step_33621, h_step_17208, h_step_8187, h_step_41863, hQp,
      h_step_12739, hQs, h_step_18932, h_step_30416, aux_sym_8602, h_step_23650, aux_sym_9449, aux_sym_799, h_step_47700, h_step_34786, h_step_24165, h_step_44170, h_step_10530, h_step_38512, h_step_29440,
      hu0, h_step_37183, hu1, h_step_3958, h_step_29543, h_step_22072, h_step_55912, htu, aux_sym_1189, h_step_23451, h_step_13519, h_step_42826, h_step_17128, h_step_10141, h_step_34078,
      h_step_40973, h_step_4669, h_step_24629, h_step_23100, hs0, aux_sym_4074, hs1, h_step_56017, hσ1, h_step_50796, h_step_52940, aux_sym_6910, h_step_8590, h_step_36901, h_step_41741,
      h_step_53166, aux_sym_4352, h_step_27169, h_step_26918, h_step_31162, aux_sym_6679, h_step_36940, h_step_36071, h_step_5091, h_step_19509, h_step_8895, h_step_51715, h_step_27150, h_step_21073,
      h_step_10458, h_step_55350, h_step_40929, h_step_25418, h_step_19514, h_step_30077, h_step_12424, h_step_31449, aux_sym_2979, h_step_5093, h_step_33655, h_step_47424, h_step_52560, h_step_37103,
      h_step_40752, hS, aux_sym_9862, hTS, h_step_18991, h_step_5649, h_step_18481⟩ := hA
  have h_step_17061 : r + 1 ≤ Q := by linarith
  have h_step_44492 : r + 2 ≤ Q := by linarith
  have h_step_18386 : (r + 1) ^ 2 ≤ Q ^ 2 := pow_le_pow_left₀ (by linarith) h_step_17061 2
  have h_step_22811 : T ^ 6 * Real.log S ≤ 3 * Q * Y := by
    linarith [mul_le_mul_of_nonneg_left h_step_4669 aux_sym_2979.le,
      mul_le_mul_of_nonneg_left h_step_52560 (by linarith : (0 : ℝ) ≤ 3 * Q)]
  have h_step_21928 : 0 ≤ T ^ 6 * Real.log S := mul_nonneg aux_sym_2979.le h_step_40973
  have aux_sym_3960 : (r + 1) ^ 2 * (R + 1) ≤ T := by
    calc (r + 1) ^ 2 * (R + 1) ≤ Q ^ 2 * (2 * Q) :=
          mul_le_mul h_step_18386 (by linarith) (by linarith) (sq_nonneg Q)
      _ = 2 * Q ^ 3 := by ring
      _ ≤ Q ^ 4 := hQs 3 2 (by norm_num)
      _ ≤ T := hQp 4 (by norm_num)
  have h_step_43072 : (r + 1) ^ 2 * (D + T ^ 6 * Real.log S) ≤ S / 10 ^ 9 := by
    have e1 : D + T ^ 6 * Real.log S ≤ 4 * Q * Y := by
      linarith [mul_le_mul_of_nonneg_right h_step_8187 h_step_33655]
    calc (r + 1) ^ 2 * (D + T ^ 6 * Real.log S) ≤ Q ^ 2 * (4 * Q * Y) :=
          mul_le_mul h_step_18386 e1 (add_nonneg hD0 h_step_21928) (sq_nonneg Q)
      _ = 4 * Q ^ 3 * Y := by ring
      _ ≤ Q ^ 11 * Y :=
          mul_le_mul_of_nonneg_right ((hQs 3 4 (by norm_num)).trans (h_step_12739 4 11 (by norm_num))) h_step_33655
      _ ≤ S / 10 ^ 9 := aux_sym_9862
  have h_step_21030 : 0 ≤ aux_sym_6930 := by rw [h_step_31607]; exact mul_nonneg (sq_nonneg _) (by linarith)
  have h_step_44591 : 0 ≤ 20 * (r + 1) * σ * (1 + Real.log (σ / T⁻¹)) :=
    mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
  have h_step_35917 : 20 * (r + 1) * σ * (1 + Real.log (σ / T⁻¹)) ≤ 20 * Q ^ 3 := by
    have a1 : (r + 1) * σ ≤ Q * Q := mul_le_mul h_step_17061 h_step_50796 (by linarith) h_step_17208.le
    have a2 : (r + 1) * σ * (1 + Real.log (σ / T⁻¹)) ≤ Q * Q * Q :=
      mul_le_mul a1 h_step_53166 (by linarith) (mul_pos h_step_17208 h_step_17208).le
    linarith
  have h_step_29072 : aux_sym_6930 ≤ 2 * Q ^ 3 := by
    rw [h_step_31607]
    calc (r + 1) ^ 2 * (R + T⁻¹) ≤ Q ^ 2 * (2 * Q) :=
          mul_le_mul h_step_18386 (by linarith) (by linarith) (sq_nonneg Q)
      _ = 2 * Q ^ 3 := by ring
  have h_step_14626 : 0 ≤ aux_sym_3410 := by rw [h_step_21885]; linarith
  have h_step_44188 : aux_sym_3410 ≤ Q ^ 4 := by
    rw [h_step_21885]
    have aux_sym_8407 : 23 * Q ^ 3 ≤ Q ^ 4 := hQs 3 23 (by norm_num)
    have aux_sym_6691 : Q ≤ Q ^ 3 := le_self_pow₀ h_step_8187 (by norm_num)
    linarith
  have h_step_18596 : 0 ≤ aux_sym_1348 := by
    rw [h_step_21187, h_step_6770]
    have := mul_nonneg h_step_55311 hD0
    have := mul_nonneg (sq_nonneg (r + 1)) h_step_21928
    have := mul_nonneg (by linarith : (0 : ℝ) ≤ r + 2) h_step_21928
    linarith
  have h_step_7341 : aux_sym_1348 ≤ Q ^ 4 * Y := by
    rw [h_step_21187, h_step_6770]
    have d1 : ch * D ≤ Q ^ 2 * Y := mul_le_mul (h_step_11202.trans h_step_18386) (hD1.trans h_step_47424) hD0 (sq_nonneg Q)
    have d2 : (r + 1) ^ 2 * (T ^ 6 * Real.log S) ≤ Q ^ 2 * (3 * Q * Y) :=
      mul_le_mul h_step_18386 h_step_22811 h_step_21928 (sq_nonneg Q)
    have d3 : (r + 2) * (T ^ 6 * Real.log S) ≤ Q * (3 * Q * Y) := mul_le_mul h_step_44492 h_step_22811 h_step_21928 h_step_17208.le
    have aux_sym_5663 : Q ^ 2 * Y ≤ Q ^ 3 * Y := mul_le_mul_of_nonneg_right (h_step_12739 2 3 (by norm_num)) h_step_33655
    have aux_sym_6133 : 7 * Q ^ 3 * Y ≤ Q ^ 4 * Y := mul_le_mul_of_nonneg_right (hQs 3 7 (by norm_num)) h_step_33655
    linarith
  have h_step_38045 : aux_sym_1348 ≤ S / 10 ^ 9 :=
    calc aux_sym_1348 ≤ Q ^ 4 * Y := h_step_7341
      _ ≤ Q ^ 11 * Y := mul_le_mul_of_nonneg_right (h_step_12739 4 11 (by norm_num)) h_step_33655
      _ ≤ S / 10 ^ 9 := aux_sym_9862
  have h_step_37858 : 0 ≤ aux_sym_8995 := by
    rw [h_step_551]
    exact add_nonneg (mul_nonneg (sq_nonneg _) (by linarith)) (mul_nonneg (by linarith) aux_sym_9449.le)
  have h_step_15328 : aux_sym_8995 ≤ 5 * Q ^ 2 * u⁻¹ := by
    rw [h_step_551]
    have aux_sym_9003 : (r + 1) ^ 2 * (o + T⁻¹) ≤ Q ^ 2 * (2 * u⁻¹) :=
      mul_le_mul h_step_18386 (by linarith) (by linarith) (sq_nonneg Q)
    have aux_sym_6212 : (2 * r + r + 3) * T⁻¹ ≤ (3 * Q) * u⁻¹ := mul_le_mul (by linarith) htu aux_sym_9449.le (by linarith)
    have aux_sym_2337 : Q * u⁻¹ ≤ Q ^ 2 * u⁻¹ := mul_le_mul_of_nonneg_right (le_self_pow₀ h_step_8187 (by norm_num)) h_step_29543.le
    linarith
  have h_step_21473 : aux_sym_8995 ≤ 1 := by
    have := h_step_13519 3 (by norm_num)
    have h5 : 5 * Q ^ 2 * u⁻¹ ≤ Q ^ 3 * u⁻¹ := mul_le_mul_of_nonneg_right (hQs 2 5 (by norm_num)) h_step_29543.le
    linarith
  have h_step_23213 : ϖ * (4 * aux_sym_3410 + 4 * aux_sym_8995 + 2) + 4 ≤ aux_sym_491 := by
    have p1 : (r + 1) ^ 2 ≤ 4 * r ^ 2 := by
      linarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 3 * r + 1) (by linarith : (0 : ℝ) ≤ r - 1)]
    have p2 : aux_sym_6930 ≤ 4 * r ^ 2 * (R + 1) := by
      rw [h_step_31607]; exact mul_le_mul p1 (by linarith) (by linarith) (by positivity)
    have aux_sym_838 : (r + 1) * σ ≤ (2 * r) * (2 * Real.sqrt (M * L)) :=
      mul_le_mul (by linarith) (by rw [h_step_15412]; linarith) (by linarith) (by linarith)
    have aux_sym_2364 : (r + 1) * σ * (1 + Real.log (σ / T⁻¹)) ≤
        (2 * r) * (2 * Real.sqrt (M * L)) * (3 * Real.log T) :=
      mul_le_mul aux_sym_838 (by rw [aux_sym_6910]; linarith) (by linarith) (mul_nonneg (by linarith) (by linarith))
    have aux_sym_7726 : r * (Real.sqrt (M * L) * Real.log T) ≤ r ^ 2 * (Real.sqrt (M * L) * Real.log T) :=
      mul_le_mul_of_nonneg_right h_step_27169 h_step_26918
    have aux_sym_8279 : r ^ 2 ≤ r ^ 2 * R := le_mul_of_one_le_right (by positivity) hR
    have aux_sym_9678 : 1000 * (r ^ 2 * (R + Real.sqrt (M * L) * Real.log T)) ≤ X := by
      rw [h_step_37235]
      linarith [mul_le_mul_of_nonneg_right hC₀ (mul_nonneg (by positivity : (0 : ℝ) ≤ r ^ 2)
        (by linarith : (0 : ℝ) ≤ R + Real.sqrt (M * L) * Real.log T))]
    have h_step_15049 : 0 ≤ r ^ 2 * (Real.sqrt (M * L) * Real.log T) := mul_nonneg (sq_nonneg r) h_step_26918
    have q : 4 * aux_sym_3410 + 4 * aux_sym_8995 + 2 + 4 * (1 / ϖ) ≤ X := by
      rw [h_step_21885]; linarith
    have := mul_le_mul_of_nonneg_left q h_step_47700.le
    linarith
  have h_step_53951 : aux_sym_491 / ϖ + 4 * aux_sym_3410 + 4 * aux_sym_8995 + 10 ≤ T := by
    have a1 : Q ≤ Q ^ 4 := le_self_pow₀ h_step_8187 (by norm_num)
    have a2 : 6 * Q ^ 4 ≤ Q ^ 5 := hQs 4 6 (by norm_num)
    have a3 := hQp 5 (by norm_num)
    linarith
  have h_step_32888 : 0 ≤ ν := by rw [h_step_40247]; exact mul_nonneg (Real.sqrt_nonneg _) h_step_12390
  have h_step_36216 : h_step_20693 ≤ 2 * Q := by linarith
  have h_step_41985 : ν ≤ 2 * Q ^ 3 := by
    rw [h_step_40247, h_step_19514]
    calc r * Real.sqrt r * h_step_20693 ≤ Q ^ 2 * (2 * Q) := mul_le_mul h_step_12424 h_step_36216 h_step_12390 (sq_nonneg Q)
      _ = 2 * Q ^ 3 := by ring
  have h_step_9175 : ν + aux_sym_8995 + 1 ≤ 3 * Q ^ 3 := by
    have := le_self_pow₀ h_step_8187 (by norm_num : 3 ≠ 0); linarith
  have h_step_53406 : 0 ≤ ν + aux_sym_8995 + 1 := by linarith
  have aux_sym_6200 : ϖ * (ν + aux_sym_8995 + 1) ^ 2 ≤ 9 * Q ^ 6 * Y := by
    have a1 : (ν + aux_sym_8995 + 1) ^ 2 ≤ (3 * Q ^ 3) ^ 2 := pow_le_pow_left₀ h_step_53406 h_step_9175 2
    have a2 : ϖ * (ν + aux_sym_8995 + 1) ^ 2 ≤ Y * (3 * Q ^ 3) ^ 2 :=
      mul_le_mul (h_step_34786.trans h_step_37103) a1 (sq_nonneg _) h_step_33655
    linarith
  have hW : 10 * aux_sym_1348 + ϖ * (ν + aux_sym_8995 + 1) ^ 2 + aux_sym_491 * Real.log (6 * aux_sym_491) / ϖ + T ^ 6 * Real.log S ≤
      Q ^ 7 * Y := by
    have a1 : Q ^ 4 * Y ≤ Q ^ 6 * Y := mul_le_mul_of_nonneg_right (h_step_12739 4 6 (by norm_num)) h_step_33655
    have a2 : Q ^ 2 * Y ≤ Q ^ 6 * Y := mul_le_mul_of_nonneg_right (h_step_12739 2 6 (by norm_num)) h_step_33655
    have a3 : Q * Y ≤ Q ^ 6 * Y := mul_le_mul_of_nonneg_right (le_self_pow₀ h_step_8187 (by norm_num)) h_step_33655
    have aux_sym_6438 : 25 * Q ^ 6 * Y ≤ Q ^ 7 * Y := mul_le_mul_of_nonneg_right (hQs 6 25 (by norm_num)) h_step_33655
    have aux_sym_6135 : Q ^ 2 ≤ Q ^ 2 * Y := le_mul_of_one_le_right (sq_nonneg Q) h_step_40752
    linarith
  have h_step_30850 : 0 ≤ 10 * aux_sym_1348 + ϖ * (ν + aux_sym_8995 + 1) ^ 2 + aux_sym_491 * Real.log (6 * aux_sym_491) / ϖ + T ^ 6 * Real.log S := by
    have := mul_nonneg h_step_47700.le (sq_nonneg (ν + aux_sym_8995 + 1)); linarith
  have h_step_28333 : C₀ * (10 * aux_sym_1348 + ϖ * (ν + aux_sym_8995 + 1) ^ 2 + aux_sym_491 * Real.log (6 * aux_sym_491) / ϖ +
      T ^ 6 * Real.log S) ≤ S / 10 ^ 9 := by
    calc _ ≤ Q * (Q ^ 7 * Y) := mul_le_mul h_step_36940 hW h_step_30850 h_step_17208.le
      _ = Q ^ 8 * Y := by ring
      _ ≤ Q ^ 11 * Y := mul_le_mul_of_nonneg_right (h_step_12739 8 11 (by norm_num)) h_step_33655
      _ ≤ S / 10 ^ 9 := aux_sym_9862
  exact ⟨h_step_17061, h_step_44492, h_step_18386, h_step_22811, h_step_21928, aux_sym_3960, h_step_43072, h_step_21030, h_step_44591, h_step_35917, h_step_29072, h_step_14626, h_step_44188,
    h_step_18596, h_step_7341, h_step_38045, h_step_37858, h_step_15328, h_step_21473, h_step_23213, h_step_53951, h_step_32888, h_step_36216, h_step_41985, h_step_9175, h_step_53406, aux_sym_6200, hW,
    h_step_30850, h_step_28333⟩

end aux_sym_10207.AuxNs259.AuxNs5643.aux_sym_7899
