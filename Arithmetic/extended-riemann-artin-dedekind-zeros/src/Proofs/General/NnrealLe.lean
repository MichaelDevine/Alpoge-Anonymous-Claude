module

public import Proofs.Measure.MeasureZmodDistDefs

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.Base.NnrealNs3

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs207

theorem aux_le_lem_5946 {Θ aux_sym_8737 m κ aux_sym_9989 h_step_41145 : ℝ} (hΘ : 100 ≤ Θ) (hCs : 0 ≤ aux_sym_8737) (h_step_2948 : aux_sym_8737 + 2 ≤ Θ) (hm1 : 1 ≤ m)
    (h_step_22233 : m ≤ Θ) (h_step_9480 : 1 ≤ κ) (h_step_14765 : κ ≤ Θ) (h_step_2706 : 0 ≤ aux_sym_9989) (h_step_8977 : aux_sym_9989 ≤ Θ) (h_step_17229 : 0 ≤ h_step_41145)
    (hl : h_step_41145 ≤ Θ ^ 2) : κ * (m + 1) * (aux_sym_9989 + (aux_sym_8737 + 2) * m + (aux_sym_8737 + 2) * h_step_41145) + 1 ≤ (Θ ^ 3) ^ 2 := by
  have h_step_36657 : (1 : ℝ) ≤ Θ := by linarith
  have h_step_5343 : 0 ≤ aux_sym_9989 + (aux_sym_8737 + 2) * m + (aux_sym_8737 + 2) * h_step_41145 := by positivity
  have h1 : (aux_sym_8737 + 2) * m ≤ Θ * Θ := mul_le_mul h_step_2948 h_step_22233 (by linarith) (by linarith)
  have h2 : (aux_sym_8737 + 2) * h_step_41145 ≤ Θ * Θ ^ 2 := mul_le_mul h_step_2948 hl h_step_17229 (by linarith)
  have h3 : Θ ≤ Θ ^ 3 := le_self_pow₀ h_step_36657 (by norm_num)
  have e1 : Θ * Θ ^ 2 = Θ ^ 3 := by ring
  have h4 : Θ * Θ ≤ Θ ^ 3 := by nlinarith
  have aux_sym_7472 : aux_sym_9989 + (aux_sym_8737 + 2) * m + (aux_sym_8737 + 2) * h_step_41145 ≤ 3 * Θ ^ 3 := by linarith
  have h5 : κ * (m + 1) ≤ Θ * (2 * Θ) := mul_le_mul h_step_14765 (by linarith) (by linarith) (by linarith)
  have aux_sym_10106 : κ * (m + 1) * (aux_sym_9989 + (aux_sym_8737 + 2) * m + (aux_sym_8737 + 2) * h_step_41145) ≤ Θ * (2 * Θ) * (3 * Θ ^ 3) :=
    mul_le_mul h5 aux_sym_7472 h_step_5343 (by positivity)
  have h7 : (1 : ℝ) ≤ Θ ^ 5 := one_le_pow₀ h_step_36657
  have h_step_21241 : 100 * Θ ^ 5 ≤ Θ * Θ ^ 5 := mul_le_mul_of_nonneg_right hΘ (by positivity)
  have e2 : Θ * (2 * Θ) * (3 * Θ ^ 3) = 6 * Θ ^ 5 := by ring
  have aux_sym_7858 : (Θ ^ 3) ^ 2 = Θ * Θ ^ 5 := by ring
  linarith

theorem aux_sym_7415 {T h : ℝ} (hT : 10 ^ 10 ≤ T) (h_step_6216 : T ≤ h) (hw : ∃ ω : AuxNs26, (h * T) ^ 1260 ≤ ω.Λ) :
    AuxStruct74 ((h * T) ^ 9) (T ^ 2) T⁻¹ := by
  have aux_sym_9572 : (1 : ℝ) ≤ T := le_trans (by norm_num) hT
  have aux_sym_4786 : (0 : ℝ) < T := by linarith
  have h_step_23650 : (1 : ℝ) ≤ h := by linarith
  have h_step_36435 : T * T ≤ h * T := mul_le_mul_of_nonneg_right h_step_6216 aux_sym_4786.le
  have h_step_23329 : T ≤ T * T := le_mul_of_one_le_left aux_sym_4786.le aux_sym_9572
  have h_step_17128 : (1 : ℝ) ≤ h * T := by linarith
  have aux_sym_10464 : (10 : ℝ) ^ 10 ≤ T ^ 2 := by rw [sq]; linarith
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have : h * T ≤ (h * T) ^ 9 := le_self_pow₀ h_step_17128 (by norm_num)
    linarith
  · linarith
  · have h1 : T ^ 2 ≤ (h * T) ^ 2 := pow_le_pow_left₀ (by positivity) (le_trans h_step_23329 h_step_36435) 2
    have h2 : (h * T) ^ 2 ≤ (h * T) ^ 9 := pow_le_pow_right₀ h_step_17128 (by norm_num)
    linarith
  · have h1 : (T ^ 2) ^ 8 ≤ (T * T) ^ 9 := by
      have e1 : (T ^ 2) ^ 8 = T ^ 16 := by ring
      have e2 : (T * T) ^ 9 = T ^ 18 := by ring
      rw [e1, e2]; exact pow_le_pow_right₀ aux_sym_9572 (by norm_num)
    have h2 : (T * T) ^ 9 ≤ (h * T) ^ 9 := pow_le_pow_left₀ (by positivity) h_step_36435 9
    linarith
  · rw [one_div]; exact inv_anti₀ aux_sym_4786 (by rw [sq]; exact h_step_23329)
  · exact inv_le_one_of_one_le₀ aux_sym_9572
  · obtain ⟨ω, hω⟩ := hw
    exact ⟨ω, by rw [← pow_mul]; exact hω⟩

theorem aux_le_lem_3936 {T h : ℝ} (hT : 10 ^ 10 ≤ T) (h_step_6216 : T ≤ h) : 10 * (h * T ^ 16) ≤ (h * T) ^ 9 / 10 ^ 9 := by
  have aux_sym_9572 : (1 : ℝ) ≤ T := le_trans (by norm_num) hT
  have h_step_21241 : T ^ 8 ≤ h ^ 8 := pow_le_pow_left₀ (by linarith) h_step_6216 8
  have h0 : 0 ≤ h * T ^ 16 := mul_nonneg (by linarith) (by positivity)
  have hA : h * T ^ 17 ≤ (h * T) ^ 9 := by
    have e1 : (h * T) ^ 9 = h * h ^ 8 * T ^ 9 := by ring
    have e2 : h * T ^ 17 = h * T ^ 8 * T ^ 9 := by ring
    rw [e1, e2]
    have aux_sym_8602 : 0 ≤ h := by linarith
    have := mul_le_mul_of_nonneg_left h_step_21241 aux_sym_8602
    exact mul_le_mul_of_nonneg_right this (by positivity)
  have e : h * T ^ 17 = (h * T ^ 16) * T := by ring
  have hB : (h * T ^ 16) * 10 ^ 10 ≤ (h * T ^ 16) * T := mul_le_mul_of_nonneg_left hT h0
  rw [le_div_iff₀ (by norm_num)]
  nlinarith

theorem aux_le_lem_3952 {a σ L Θ : ℝ} (hΘ : 100 ≤ Θ) (ha0 : 0 ≤ a) (ha : a ≤ 2 * Θ ^ 2) (h_step_41279 : 0 ≤ σ)
    (hσ : σ ≤ Θ ^ 3) (h_step_14704 : 0 ≤ L) (hL : L ≤ 2 * Θ) : a * σ * (1 + L) ≤ Θ ^ 7 := by
  have h_step_23845 : (0 : ℝ) ≤ Θ := by linarith
  have h1 : a * σ ≤ 2 * Θ ^ 2 * Θ ^ 3 := mul_le_mul ha hσ h_step_41279 (by positivity)
  have h2 : a * σ * (1 + L) ≤ 2 * Θ ^ 2 * Θ ^ 3 * (3 * Θ) := mul_le_mul h1 (by linarith) (by linarith) (by positivity)
  have h3 : 100 * Θ ^ 6 ≤ Θ * Θ ^ 6 := mul_le_mul_of_nonneg_right hΘ (by positivity)
  have e1 : 2 * Θ ^ 2 * Θ ^ 3 * (3 * Θ) = 6 * Θ ^ 6 := by ring
  have e2 : Θ ^ 7 = Θ * Θ ^ 6 := by ring
  have h4 : (0 : ℝ) ≤ Θ ^ 6 := by positivity
  linarith

theorem aux_le_lem_7501 {a o : ℝ} (ha : 1 ≤ a) (h0 : 0 ≤ o) (h1 : o ≤ 1) : (a + o + 1) ^ 2 ≤ 9 * a ^ 2 := by
  have : a + o + 1 ≤ 3 * a := by linarith
  have h2 : (a + o + 1) ^ 2 ≤ (3 * a) ^ 2 := pow_le_pow_left₀ (by linarith) this 2
  linarith [show (3 * a) ^ 2 = 9 * a ^ 2 by ring]

theorem aux_le_lem_10536 {ϖ aux_sym_3135 aux_sym_5163 Θ X R : ℝ} (hϖ : 1 ≤ ϖ) (h_step_21611 : 0 ≤ aux_sym_3135) (h_step_10338 : aux_sym_3135 ≤ Θ ^ 7) (h_step_8000 : 0 ≤ aux_sym_5163)
    (h_step_43680 : aux_sym_5163 ≤ 1) (hΘ : 100 ≤ Θ) (hX : Θ ^ 8 ≤ X) (hR : ϖ * X ≤ R) : ϖ * (4 * aux_sym_3135 + 4 * aux_sym_5163 + 2) + 4 ≤ R := by
  have h7 : 100 * Θ ^ 7 ≤ Θ * Θ ^ 7 := mul_le_mul_of_nonneg_right hΘ (by positivity)
  have h_step_30050 : (1 : ℝ) ≤ Θ ^ 7 := one_le_pow₀ (by linarith)
  have e : Θ ^ 8 = Θ * Θ ^ 7 := by ring
  have h1 : 4 * aux_sym_3135 + 4 * aux_sym_5163 + 6 ≤ X := by linarith
  have h2 : ϖ * (4 * aux_sym_3135 + 4 * aux_sym_5163 + 6) ≤ ϖ * X := mul_le_mul_of_nonneg_left h1 (by linarith)
  have h3 : ϖ * (4 * aux_sym_3135 + 4 * aux_sym_5163 + 6) = ϖ * (4 * aux_sym_3135 + 4 * aux_sym_5163 + 2) + 4 * ϖ := by ring
  linarith

theorem aux_le_lem_6076 {T h_step_16420 aux_sym_3135 aux_sym_5163 Θ : ℝ} (hT : 100 ≤ T) (h_step_5519 : h_step_16420 ≤ T) (h_step_10338 : aux_sym_3135 ≤ Θ ^ 7) (h_step_43680 : aux_sym_5163 ≤ 1)
    (h_step_24167 : Θ ^ 8 ≤ T) (hΘ : 100 ≤ Θ) : h_step_16420 + 4 * aux_sym_3135 + 4 * aux_sym_5163 + 10 ≤ T ^ 2 := by
  have h7 : 100 * Θ ^ 7 ≤ Θ * Θ ^ 7 := mul_le_mul_of_nonneg_right hΘ (by positivity)
  have e : Θ ^ 8 = Θ * Θ ^ 7 := by ring
  have h2 : 100 * T ≤ T * T := mul_le_mul_of_nonneg_right hT (by linarith)
  rw [sq]; linarith

theorem aux_le_lem_9741 {aux_sym_9538 aux_sym_1382 V aux_sym_3505 aux_sym_8303 T h S : ℝ} (h_step_18233 : 0 ≤ aux_sym_9538) (h_step_44351 : aux_sym_9538 ≤ T) (hDz : aux_sym_1382 ≤ T ^ 14)
    (hV : V ≤ 9 * (h * T ^ 14)) (h_step_24145 : aux_sym_3505 ≤ T ^ 2) (h_step_12023 : aux_sym_8303 ≤ T ^ 13) (hT : 100 ≤ T) (hh : 1 ≤ h)
    (h0 : 0 ≤ 10 * aux_sym_1382 + V + aux_sym_3505 + aux_sym_8303) (hS : 10 * (h * T ^ 16) ≤ S) : aux_sym_9538 * (10 * aux_sym_1382 + V + aux_sym_3505 + aux_sym_8303) ≤ S := by
  have aux_sym_9572 : (1 : ℝ) ≤ T := by linarith
  have a1 : T ^ 14 ≤ h * T ^ 14 := le_mul_of_one_le_left (by positivity) hh
  have a2 : T ^ 2 ≤ T ^ 14 := pow_le_pow_right₀ aux_sym_9572 (by norm_num)
  have a3 : T ^ 13 ≤ T ^ 14 := pow_le_pow_right₀ aux_sym_9572 (by norm_num)
  have aux_sym_7472 : 10 * aux_sym_1382 + V + aux_sym_3505 + aux_sym_8303 ≤ 21 * (h * T ^ 14) := by linarith
  have h1 : aux_sym_9538 * (10 * aux_sym_1382 + V + aux_sym_3505 + aux_sym_8303) ≤ T * (21 * (h * T ^ 14)) := mul_le_mul h_step_44351 aux_sym_7472 h0 (by linarith)
  have h2 : 0 ≤ h * T ^ 15 := by positivity
  have h3 : 100 * (h * T ^ 15) ≤ T * (h * T ^ 15) := mul_le_mul_of_nonneg_right hT h2
  have e1 : T * (21 * (h * T ^ 14)) = 21 * (h * T ^ 15) := by ring
  have e2 : T * (h * T ^ 15) = h * T ^ 16 := by ring
  linarith

theorem aux_le_lem_8691 {Θ X Y Z R' : ℝ} (hΘ : 100 ≤ Θ) (hX1 : 1 ≤ X) (hR : R' ≤ X) (hY : Y ≤ 3 * Θ)
    (aux_sym_5944 : Z ≤ Θ ^ 7) : 3 * R' + Y + Z + 1 ≤ X * Θ ^ 8 := by
  have h7 : 100 * Θ ^ 7 ≤ Θ * Θ ^ 7 := mul_le_mul_of_nonneg_right hΘ (by positivity)
  have h_step_30050 : Θ ≤ Θ ^ 7 := le_self_pow₀ (by linarith) (by norm_num)
  have e : Θ ^ 8 = Θ * Θ ^ 7 := by ring
  have h_step_21241 : 4 + 3 * Θ + Θ ^ 7 ≤ Θ ^ 8 := by linarith
  have h_step_256 : X * (4 + 3 * Θ + Θ ^ 7) ≤ X * Θ ^ 8 := mul_le_mul_of_nonneg_left h_step_21241 (by linarith)
  have h_step_42554 : 1 * (1 + 3 * Θ + Θ ^ 7) ≤ X * (1 + 3 * Θ + Θ ^ 7) :=
    mul_le_mul_of_nonneg_right hX1 (by positivity)
  nlinarith

theorem aux_sym_3638 {aux_sym_1382 aux_sym_9538 A B aux_sym_3505 aux_sym_8303 T aux_sym_3296 Θ : ℝ} (hDz : aux_sym_1382 ≤ T ^ 14) (hP : aux_sym_9538 * A ≤ B)
    (hX1 : aux_sym_9538 * aux_sym_3505 ≤ Θ * T ^ 2) (hX2 : aux_sym_9538 * aux_sym_8303 ≤ Θ * T ^ 13) (h_step_12023 : aux_sym_8303 ≤ T ^ 13) (aux_sym_7601 : Θ ≤ T)
    (hT : 100 ≤ T) (h_step_13241 : T ^ 15 ≤ aux_sym_3296) : 10 * aux_sym_1382 + aux_sym_9538 * (A + aux_sym_3505 + aux_sym_8303) + aux_sym_8303 ≤ B + aux_sym_3296 := by
  have aux_sym_9572 : (1 : ℝ) ≤ T := by linarith
  have a1 : Θ * T ^ 2 ≤ T * T ^ 2 := mul_le_mul_of_nonneg_right aux_sym_7601 (by positivity)
  have a2 : Θ * T ^ 13 ≤ T * T ^ 13 := mul_le_mul_of_nonneg_right aux_sym_7601 (by positivity)
  have e1 : T * T ^ 2 = T ^ 3 := by ring
  have e2 : T * T ^ 13 = T ^ 14 := by ring
  have a3 : T ^ 3 ≤ T ^ 14 := pow_le_pow_right₀ aux_sym_9572 (by norm_num)
  have aux_sym_6438 : T ^ 13 ≤ T ^ 14 := pow_le_pow_right₀ aux_sym_9572 (by norm_num)
  have aux_sym_6135 : 100 * T ^ 14 ≤ T * T ^ 14 := mul_le_mul_of_nonneg_right hT (by positivity)
  have aux_sym_7858 : T * T ^ 14 = T ^ 15 := by ring
  have aux_sym_755 : aux_sym_9538 * (A + aux_sym_3505 + aux_sym_8303) = aux_sym_9538 * A + aux_sym_9538 * aux_sym_3505 + aux_sym_9538 * aux_sym_8303 := by ring
  have aux_sym_1912 : (0 : ℝ) ≤ T ^ 14 := by positivity
  linarith

theorem aux_le_lem_4353 {Θ T aux_sym_9538 aux_sym_2554 m ϖ : ℝ} (hΘ : 100 ≤ Θ) (aux_sym_4786 : 0 < T) (aux_sym_7601 : (Θ ^ 4) ^ 50 ≤ T) (h_step_18233 : 0 ≤ aux_sym_9538)
    (h_step_44638 : aux_sym_9538 ≤ Θ) (h_step_22233 : m ≤ Θ) (h_step_31440 : 0 ≤ aux_sym_2554 * (m + 1)) (aux_sym_10051 : aux_sym_2554 * (m + 1) ≤ Θ * (2 * Θ))
    (h_step_47700 : 0 < ϖ) (hϖ : T ≤ 3 * ϖ) :
    aux_sym_9538 * (aux_sym_2554 * (m + 1) * T⁻¹ + T⁻¹ + 1 / ϖ) + (2 * (5 * m) + 3) * T⁻¹ ≤ T ^ (-(49 / 50 : ℝ)) := by
  have h_step_10087 : 0 < T⁻¹ := inv_pos.mpr aux_sym_4786
  have h_step_7314 : 1 / ϖ ≤ 3 * T⁻¹ := by
    rw [← div_eq_mul_inv, div_le_div_iff₀ h_step_47700 aux_sym_4786]; linarith
  have h_step_37854 : 0 ≤ aux_sym_2554 * (m + 1) * T⁻¹ + T⁻¹ + 1 / ϖ := by
    have : 0 ≤ 1 / ϖ := by positivity
    have : 0 ≤ aux_sym_2554 * (m + 1) * T⁻¹ := mul_nonneg h_step_31440 h_step_10087.le
    linarith
  have h_step_43680 : aux_sym_2554 * (m + 1) * T⁻¹ ≤ Θ * (2 * Θ) * T⁻¹ := mul_le_mul_of_nonneg_right aux_sym_10051 h_step_10087.le
  have hA : aux_sym_2554 * (m + 1) * T⁻¹ + T⁻¹ + 1 / ϖ ≤ (Θ * (2 * Θ) + 4) * T⁻¹ := by
    have e : (Θ * (2 * Θ) + 4) * T⁻¹ = Θ * (2 * Θ) * T⁻¹ + 4 * T⁻¹ := by ring
    linarith
  have h1 : aux_sym_9538 * (aux_sym_2554 * (m + 1) * T⁻¹ + T⁻¹ + 1 / ϖ) ≤ Θ * ((Θ * (2 * Θ) + 4) * T⁻¹) :=
    mul_le_mul h_step_44638 hA h_step_37854 (by linarith)
  have h2 : (2 * (5 * m) + 3) * T⁻¹ ≤ (10 * Θ + 3) * T⁻¹ := mul_le_mul_of_nonneg_right (by linarith) h_step_10087.le
  have h3 : Θ * (Θ * (2 * Θ) + 4) + (10 * Θ + 3) ≤ Θ ^ 4 := by
    have aux_sym_8407 : 100 * Θ ^ 3 ≤ Θ * Θ ^ 3 := mul_le_mul_of_nonneg_right hΘ (by positivity)
    have aux_sym_6691 : Θ ≤ Θ ^ 3 := le_self_pow₀ (by linarith) (by norm_num)
    have e1 : Θ * (Θ * (2 * Θ) + 4) = 2 * Θ ^ 3 + 4 * Θ := by ring
    have e2 : Θ * Θ ^ 3 = Θ ^ 4 := by ring
    linarith
  have h4 : (Θ * (Θ * (2 * Θ) + 4) + (10 * Θ + 3)) * T⁻¹ ≤ Θ ^ 4 * T⁻¹ :=
    mul_le_mul_of_nonneg_right h3 h_step_10087.le
  have hrp : Θ ^ 4 * T⁻¹ ≤ T ^ (-(49 / 50 : ℝ)) := by
    have aux_sym_9572 : Θ ^ 4 ≤ T ^ (((50 : ℕ) : ℝ)⁻¹) :=
      calc Θ ^ 4 = ((Θ ^ 4) ^ 50) ^ (((50 : ℕ) : ℝ)⁻¹) :=
            (Real.pow_rpow_inv_natCast (by positivity) (by norm_num)).symm
        _ ≤ T ^ (((50 : ℕ) : ℝ)⁻¹) := Real.rpow_le_rpow (by positivity) aux_sym_7601 (by positivity)
    have h2' : T ^ (((50 : ℕ) : ℝ)⁻¹) * T⁻¹ = T ^ (-(49 / 50 : ℝ)) := by
      rw [← Real.rpow_neg_one T, ← Real.rpow_add aux_sym_4786]; norm_num
    rw [← h2']; exact mul_le_mul_of_nonneg_right aux_sym_9572 h_step_10087.le
  have e : Θ * ((Θ * (2 * Θ) + 4) * T⁻¹) + (10 * Θ + 3) * T⁻¹ =
      (Θ * (Θ * (2 * Θ) + 4) + (10 * Θ + 3)) * T⁻¹ := by ring
  linarith

end aux_sym_10207.Base.NnrealNs3
