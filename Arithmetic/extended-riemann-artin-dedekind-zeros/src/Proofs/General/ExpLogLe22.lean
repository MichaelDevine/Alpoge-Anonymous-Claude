module
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp

@[expose] public section

noncomputable section
namespace aux_sym_9833.Field.AuxNs305.AuxNs6649

namespace AuxNs4519

theorem log_le_of_exp_lem_26 {N T G' e' c x : ℝ} (hN : 1 ≤ N) (hT : 100 ≤ T) (h_step_41258 : 1 ≤ G') (he'0 : 0 < e')
    (h_step_23409 : Real.log (G' / e') ≤ T) (h_step_38920 : N ≤ Real.exp T) (hc0 : 0 ≤ c) (hc : c ≤ 16) (hx1 : 1 ≤ x)
    (hx : x ≤ c * N ^ 2 * (G' / e')) : 0 ≤ Real.log x ∧ Real.log x ≤ 4 * T := by
  refine ⟨Real.log_nonneg hx1, ?_⟩
  rw [Real.log_le_iff_le_exp (by linarith)]
  have hE : T + 1 ≤ Real.exp T := Real.add_one_le_exp T
  have aux_sym_2439 : 0 ≤ G' / e' := div_nonneg (by linarith) he'0.le
  have hq : G' / e' ≤ Real.exp T := (Real.log_le_iff_le_exp (div_pos (by linarith) he'0)).1 h_step_23409
  have hN2 : N ^ 2 ≤ Real.exp T ^ 2 := pow_le_pow_left₀ (by linarith) h_step_38920 2
  have h4 : Real.exp (4 * T) = Real.exp T * Real.exp T ^ 2 * Real.exp T := by
    rw [show 4 * T = T + T + T + T by ring, Real.exp_add, Real.exp_add, Real.exp_add]; ring
  rw [h4]
  calc x ≤ c * N ^ 2 * (G' / e') := hx
    _ ≤ Real.exp T * Real.exp T ^ 2 * Real.exp T :=
      mul_le_mul (mul_le_mul (by linarith) hN2 (by positivity) (by positivity)) hq aux_sym_2439 (by positivity)

theorem aux_sym_226 {aux_sym_9065 N T G G' : ℝ} (aux_sym_10160 : 1 ≤ aux_sym_9065) (hN : 1 ≤ N) (aux_sym_9572 : 1 ≤ T) (h_step_41258 : 1 ≤ G')
    (hG : (50 * aux_sym_9065 * N ^ 2 * T) ^ 2 * G' ≤ G) :
    2500 * (N * (aux_sym_9065 * N ^ 2 * T * G')) ≤ G ∧ 2500 * (aux_sym_9065 * N ^ 2 * T * G') ≤ G ∧ N ≤ G ∧
      200000 * (aux_sym_9065 * N ^ 7 * G' * (aux_sym_9065 * N ^ 2 * T * G')) ≤ G ^ 3 := by
  have aux_sym_6804 : 0 ≤ N := by linarith
  have h_step_20820 : 0 ≤ G' := by linarith
  have h_step_14040 : 1 ≤ aux_sym_9065 * T := one_le_mul_of_one_le_of_one_le aux_sym_10160 aux_sym_9572
  have hNN : N ≤ N ^ 2 := by nlinarith
  have h_step_35241 : (1 : ℝ) ≤ N ^ 2 := one_le_pow₀ hN
  have hP1 : 1 ≤ aux_sym_9065 * N ^ 2 * T := by
    linarith [mul_nonneg (sub_nonneg.2 h_step_14040) (sub_nonneg.2 h_step_35241)]
  have hPN : N ≤ aux_sym_9065 * N ^ 2 * T := by linarith [mul_nonneg (sq_nonneg N) (sub_nonneg.2 h_step_14040)]
  have hK1 : 1 ≤ aux_sym_9065 * N ^ 2 * T * G' := by
    linarith [mul_nonneg (sub_nonneg.2 hP1) (sub_nonneg.2 h_step_41258)]
  have hK0 : 0 ≤ aux_sym_9065 * N ^ 2 * T * G' := by linarith
  have hGK : 2500 * (aux_sym_9065 * N ^ 2 * T) * (aux_sym_9065 * N ^ 2 * T * G') ≤ G := by linarith
  have h_step_52587 : 2500 * (N * (aux_sym_9065 * N ^ 2 * T * G')) ≤ G := by
    linarith [mul_le_mul_of_nonneg_right hPN hK0]
  have h_step_27925 : N ≤ G := by linarith [mul_le_mul_of_nonneg_left hK1 aux_sym_6804, mul_nonneg aux_sym_6804 hK0]
  have h_step_41509 : 0 ≤ G := by linarith
  have h_step_19647 : 0 ≤ 2500 * (aux_sym_9065 * N ^ 2 * T) * (aux_sym_9065 * N ^ 2 * T * G') := by
    linarith [mul_nonneg (by linarith : (0 : ℝ) ≤ aux_sym_9065 * N ^ 2 * T) hK0]
  have h_step_54353 : 0 ≤ N ^ 7 * G' * (aux_sym_9065 * N ^ 2 * T * G') := mul_nonneg (mul_nonneg (pow_nonneg aux_sym_6804 7) h_step_20820) hK0
  have h1 := mul_le_mul (mul_le_mul hGK hGK h_step_19647 h_step_41509) h_step_27925 aux_sym_6804 (mul_nonneg h_step_41509 h_step_41509)
  have h2 : aux_sym_9065 ≤ aux_sym_9065 ^ 3 * T ^ 3 := by
    have : 1 ≤ aux_sym_9065 ^ 2 * T ^ 3 := one_le_mul_of_one_le_of_one_le (one_le_pow₀ aux_sym_10160) (one_le_pow₀ aux_sym_9572)
    linarith [mul_le_mul_of_nonneg_left this (by linarith : (0 : ℝ) ≤ aux_sym_9065)]
  have h3 := mul_le_mul_of_nonneg_right h2 h_step_54353
  have h4 : 0 ≤ aux_sym_9065 ^ 3 * T ^ 3 * (N ^ 7 * G' * (aux_sym_9065 * N ^ 2 * T * G')) := mul_nonneg (by positivity) h_step_54353
  refine ⟨h_step_52587, by linarith [mul_le_mul_of_nonneg_right hP1 hK0], h_step_27925, ?_⟩
  linarith [h1, h3, h4]

theorem aux_lem_7957 {d aux_sym_9065 N T G e Λ G' A H₁ M₂ H₂ : ℝ} (aux_sym_1538 : 1 ≤ d) (hdc : d ≤ aux_sym_9065) (hN : 1 ≤ N)
    (hT : 100 ≤ T) (h_step_41943 : T ≤ G) (he : 0 < e) (he1 : e ≤ 1 / T) (hΛ : (G / e) ^ 20 ≤ Λ) (h_step_41258 : 1 ≤ G')
    (hG : (50 * aux_sym_9065 * N ^ 2 * T) ^ 2 * G' ≤ G) (h_step_37854 : 0 ≤ A) (hA : A ≤ 3 * N * G') (h_step_24774 : 0 ≤ H₁)
    (hH₁ : H₁ ≤ 13 * (aux_sym_9065 * N ^ 2 * T * G')) (h_step_50544 : 0 ≤ M₂) (hM₂ : M₂ ≤ 8 * N ^ 2 * G') (h_step_32741 : 0 ≤ H₂)
    (hH₂ : H₂ ≤ 45 * N * (aux_sym_9065 * N ^ 2 * T * G')) :
    d * (8 * A * N ^ 3 * H₁) / (e / (4 * N)) ^ 3 ≤ Λ ∧ d * (8 * M₂ * N ^ 3 * H₂) / (e / 4) ^ 3 ≤ Λ ∧
      2 * M₂ ≤ G ∧ H₂ ≤ G := by
  have aux_sym_10160 : 1 ≤ aux_sym_9065 := aux_sym_1538.trans hdc
  have aux_sym_9572 : 1 ≤ T := by linarith
  have aux_sym_6804 : 0 ≤ N := by linarith
  have h_step_20820 : 0 ≤ G' := by linarith
  obtain ⟨h_step_52587, hGK, h_step_27925, h_step_32201⟩ := aux_sym_226 aux_sym_10160 hN aux_sym_9572 h_step_41258 hG
  have h_step_14040 : 1 ≤ aux_sym_9065 * T := one_le_mul_of_one_le_of_one_le aux_sym_10160 aux_sym_9572
  have hK0 : 0 ≤ aux_sym_9065 * N ^ 2 * T * G' := by
    linarith [mul_le_mul_of_nonneg_left h_step_14040 (mul_nonneg (sq_nonneg N) h_step_20820), mul_nonneg (sq_nonneg N) h_step_20820]
  have h_step_41509 : 0 ≤ G := by linarith
  have h_step_33655 : 0 ≤ aux_sym_9065 * N ^ 7 * G' * (aux_sym_9065 * N ^ 2 * T * G') :=
    mul_nonneg (mul_nonneg (mul_nonneg (by linarith) (pow_nonneg aux_sym_6804 7)) h_step_20820) hK0
  have hT' : 1 / T ≤ 1 := by rw [div_le_one (by linarith)]; linarith
  have h_step_50286 : 1 ≤ G / e := by rw [le_div_iff₀ he]; linarith
  have hfin : ∀ X : ℝ, X ≤ G ^ 3 → X / e ^ 3 ≤ Λ := fun X hX =>
    calc X / e ^ 3 ≤ G ^ 3 / e ^ 3 := div_le_div_of_nonneg_right hX (pow_pos he 3).le
      _ = (G / e) ^ 3 := (div_pow G e 3).symm
      _ ≤ (G / e) ^ 20 := pow_le_pow_right₀ h_step_50286 (by norm_num)
      _ ≤ Λ := hΛ
  have h_step_45726 : 0 ≤ 3 * N * G' := by have := mul_nonneg aux_sym_6804 h_step_20820; linarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [div_pow, div_div_eq_mul_div]
    apply hfin
    have s1 := mul_le_mul hA hH₁ h_step_24774 h_step_45726
    have s2 : 8 * A * N ^ 3 * H₁ ≤ 8 * (3 * N * G') * N ^ 3 * (13 * (aux_sym_9065 * N ^ 2 * T * G')) := by
      linarith [mul_le_mul_of_nonneg_left s1 (pow_nonneg aux_sym_6804 3)]
    have s0 : 0 ≤ 8 * A * N ^ 3 * H₁ :=
      mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) h_step_37854) (pow_nonneg aux_sym_6804 3)) h_step_24774
    have aux_sym_7098 := mul_le_mul hdc s2 s0 (by linarith)
    have aux_sym_9858 := mul_le_mul_of_nonneg_right aux_sym_7098 (pow_nonneg (by linarith : (0 : ℝ) ≤ 4 * N) 3)
    linarith [aux_sym_9858, h_step_32201, h_step_33655]
  · rw [div_pow, div_div_eq_mul_div]
    apply hfin
    have aux_sym_7333 : 0 ≤ 8 * N ^ 2 * G' := by have := mul_nonneg (sq_nonneg N) h_step_20820; linarith
    have s1 := mul_le_mul hM₂ hH₂ h_step_32741 aux_sym_7333
    have s2 : 8 * M₂ * N ^ 3 * H₂ ≤
        8 * (8 * N ^ 2 * G') * N ^ 3 * (45 * N * (aux_sym_9065 * N ^ 2 * T * G')) := by
      linarith [mul_le_mul_of_nonneg_left s1 (pow_nonneg aux_sym_6804 3)]
    have s0 : 0 ≤ 8 * M₂ * N ^ 3 * H₂ :=
      mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) h_step_50544) (pow_nonneg aux_sym_6804 3)) h_step_32741
    have aux_sym_7098 := mul_le_mul hdc s2 s0 (by linarith)
    have aux_sym_9858 := mul_le_mul_of_nonneg_right aux_sym_7098 (by norm_num : (0 : ℝ) ≤ 4 ^ 3)
    have h_step_40069 : 0 ≤ aux_sym_9065 * N ^ 6 * G' * (aux_sym_9065 * N ^ 2 * T * G') := by
      have := mul_nonneg (mul_nonneg (mul_nonneg (by linarith : (0 : ℝ) ≤ aux_sym_9065) (pow_nonneg aux_sym_6804 6)) h_step_20820) hK0
      linarith
    have aux_sym_10106 := mul_le_mul_of_nonneg_left hN h_step_40069
    linarith [aux_sym_9858, h_step_32201, h_step_33655, aux_sym_10106]
  · linarith [mul_le_mul_of_nonneg_left h_step_14040 (mul_nonneg (sq_nonneg N) h_step_20820)]
  · linarith [mul_nonneg aux_sym_6804 hK0]

theorem aux_sym_6661 {d aux_sym_9065 N T G' L₁ L₂ : ℝ} (aux_sym_1538 : 1 ≤ d) (hdc : d ≤ aux_sym_9065) (hN : 1 ≤ N) (hT : 100 ≤ T)
    (h_step_41258 : 1 ≤ G') (h_step_55372 : 0 ≤ L₁) (h1b : L₁ ≤ 4 * T) (h_step_30231 : 0 ≤ L₂) (h2b : L₂ ≤ 4 * T) :
    0 ≤ N * (G' + 2) ∧ N * (G' + 2) ≤ 3 * N * G' ∧
    0 ≤ N * G' + aux_sym_9065 * N * (N * (G' + 2)) * L₁ ∧
    N * G' + aux_sym_9065 * N * (N * (G' + 2)) * L₁ ≤ 13 * (aux_sym_9065 * N ^ 2 * T * G') ∧
    0 ≤ N * (2 * (N * (G' + 2)) + 2) ∧ N * (2 * (N * (G' + 2)) + 2) ≤ 8 * N ^ 2 * G' ∧
    0 ≤ N * (N * G' + aux_sym_9065 * N * (N * (G' + 2)) * L₁) + aux_sym_9065 * N * (N * (2 * (N * (G' + 2)) + 2)) * L₂ ∧
    N * (N * G' + aux_sym_9065 * N * (N * (G' + 2)) * L₁) + aux_sym_9065 * N * (N * (2 * (N * (G' + 2)) + 2)) * L₂ ≤
      45 * N * (aux_sym_9065 * N ^ 2 * T * G') := by
  have aux_sym_6804 : 0 ≤ N := by linarith
  have h_step_20820 : 0 ≤ G' := by linarith
  have aux_sym_10160 : 0 ≤ aux_sym_9065 := by linarith
  have h_step_7475 : 0 ≤ aux_sym_9065 * N := mul_nonneg aux_sym_10160 aux_sym_6804
  have h_step_45726 : 0 ≤ N * G' := mul_nonneg aux_sym_6804 h_step_20820
  have hNN : N ≤ N ^ 2 := by linarith [mul_le_mul_of_nonneg_left hN aux_sym_6804]
  have h_step_6887 : N ^ 2 ≤ N ^ 2 * G' := by linarith [mul_le_mul_of_nonneg_left h_step_41258 (sq_nonneg N)]
  have h_step_45462 : 0 ≤ N ^ 2 * G' := mul_nonneg (sq_nonneg N) h_step_20820
  have h_step_14040 : 1 ≤ aux_sym_9065 * T := one_le_mul_of_one_le_of_one_le (aux_sym_1538.trans hdc) (by linarith)
  have hK : N ^ 2 * G' ≤ aux_sym_9065 * N ^ 2 * T * G' := by
    linarith [mul_le_mul_of_nonneg_left h_step_14040 h_step_45462]
  have h_step_37854 : 0 ≤ N * (G' + 2) := by linarith
  have hA : N * (G' + 2) ≤ 3 * N * G' := by linarith [mul_le_mul_of_nonneg_left h_step_41258 aux_sym_6804]
  have hI0 : 0 ≤ aux_sym_9065 * N * (N * (G' + 2)) * L₁ := mul_nonneg (mul_nonneg h_step_7475 h_step_37854) h_step_55372
  have h_step_24774 : 0 ≤ N * G' + aux_sym_9065 * N * (N * (G' + 2)) * L₁ := by linarith
  have hH₁ : N * G' + aux_sym_9065 * N * (N * (G' + 2)) * L₁ ≤ 13 * (aux_sym_9065 * N ^ 2 * T * G') := by
    have h := mul_le_mul (mul_le_mul_of_nonneg_left hA h_step_7475) h1b h_step_55372
      (by linarith [mul_nonneg h_step_7475 h_step_45726])
    linarith [mul_le_mul_of_nonneg_right hNN h_step_20820]
  have h_step_50544 : 0 ≤ N * (2 * (N * (G' + 2)) + 2) := by linarith [sq_nonneg N]
  have hM₂ : N * (2 * (N * (G' + 2)) + 2) ≤ 8 * N ^ 2 * G' := by linarith
  have h_step_6769 : 0 ≤ aux_sym_9065 * N * (N * (2 * (N * (G' + 2)) + 2)) * L₂ := mul_nonneg (mul_nonneg h_step_7475 h_step_50544) h_step_30231
  refine ⟨h_step_37854, hA, h_step_24774, hH₁, h_step_50544, hM₂, by linarith [mul_nonneg aux_sym_6804 h_step_24774], ?_⟩
  have h1 := mul_le_mul_of_nonneg_left hH₁ aux_sym_6804
  have h2 := mul_le_mul (mul_le_mul_of_nonneg_left hM₂ h_step_7475) h2b h_step_30231 (by linarith [mul_nonneg h_step_7475 h_step_45462])
  linarith

end AuxNs4519

theorem log_le_of_exp_lem_18 {d aux_sym_9065 N T G e Λ G' e' : ℝ} (aux_sym_1538 : 1 ≤ d) (hdc : d ≤ aux_sym_9065) (hN : 1 ≤ N) (hT : 100 ≤ T)
    (h_step_41943 : T ≤ G) (he : 0 < e) (he1 : e ≤ 1 / T) (hΛ : (G / e) ^ 20 ≤ Λ) (h_step_41258 : 1 ≤ G') (he'0 : 0 < e')
    (h_step_4642 : e' ≤ 1) (h_step_23409 : Real.log (G' / e') ≤ T) (h_step_38920 : N ≤ Real.exp T)
    (hG : (50 * aux_sym_9065 * N ^ 2 * T) ^ 2 * G' ≤ G) :
    0 ≤ N * G' + aux_sym_9065 * N * (N * (G' + 2)) * Real.log (2 * (N * (G' + 2)) / (e' / N)) ∧
    d * (8 * (N * (G' + 2)) * N ^ 3 *
        (N * G' + aux_sym_9065 * N * (N * (G' + 2)) * Real.log (2 * (N * (G' + 2)) / (e' / N)))) /
      (e / (4 * N)) ^ 3 ≤ Λ ∧
    d * (8 * (N * (2 * (N * (G' + 2)) + 2)) * N ^ 3 *
        (N * (N * G' + aux_sym_9065 * N * (N * (G' + 2)) * Real.log (2 * (N * (G' + 2)) / (e' / N))) +
          aux_sym_9065 * N * (N * (2 * (N * (G' + 2)) + 2)) * Real.log (2 * (N * (2 * (N * (G' + 2)) + 2)) / e'))) /
      (e / 4) ^ 3 ≤ Λ ∧
    2 * (N * (2 * (N * (G' + 2)) + 2)) ≤ G ∧
    N * (N * G' + aux_sym_9065 * N * (N * (G' + 2)) * Real.log (2 * (N * (G' + 2)) / (e' / N))) +
        aux_sym_9065 * N * (N * (2 * (N * (G' + 2)) + 2)) * Real.log (2 * (N * (2 * (N * (G' + 2)) + 2)) / e') ≤ G := by
  have aux_sym_6804 : 0 ≤ N := by linarith
  have h_step_20820 : 0 ≤ G' := by linarith
  have hNN : N ≤ N ^ 2 := by linarith [mul_le_mul_of_nonneg_left hN aux_sym_6804]
  have h_step_35241 : (1 : ℝ) ≤ N ^ 2 := one_le_pow₀ hN
  have h_step_6887 : N ^ 2 ≤ N ^ 2 * G' := by linarith [mul_le_mul_of_nonneg_left h_step_41258 (sq_nonneg N)]
  have h_step_45462 : 0 ≤ N ^ 2 * G' := mul_nonneg (sq_nonneg N) h_step_20820
  have h_step_31543 : 1 ≤ 2 * (N * (G' + 2)) / (e' / N) := by
    rw [div_div_eq_mul_div, le_div_iff₀ he'0]; linarith
  have h_step_16315 : 2 * (N * (G' + 2)) / (e' / N) ≤ 6 * N ^ 2 * (G' / e') := by
    rw [div_div_eq_mul_div, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right (by linarith) he'0.le
  have h_step_8727 : 1 ≤ 2 * (N * (2 * (N * (G' + 2)) + 2)) / e' := by
    rw [le_div_iff₀ he'0]; linarith
  have h_step_46497 : 2 * (N * (2 * (N * (G' + 2)) + 2)) / e' ≤ 16 * N ^ 2 * (G' / e') := by
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (by linarith) he'0.le
  obtain ⟨h_step_55372, h1b⟩ := AuxNs4519.log_le_of_exp_lem_26 hN hT h_step_41258 he'0 h_step_23409 h_step_38920 (by norm_num : (0 : ℝ) ≤ 6)
    (by norm_num) h_step_31543 h_step_16315
  obtain ⟨h_step_30231, h2b⟩ := AuxNs4519.log_le_of_exp_lem_26 hN hT h_step_41258 he'0 h_step_23409 h_step_38920 (by norm_num : (0 : ℝ) ≤ 16)
    (by norm_num) h_step_8727 h_step_46497
  generalize Real.log (2 * (N * (G' + 2)) / (e' / N)) = L₁ at h_step_55372 h1b ⊢
  generalize Real.log (2 * (N * (2 * (N * (G' + 2)) + 2)) / e') = L₂ at h_step_30231 h2b ⊢
  obtain ⟨h_step_37854, hA, h_step_24774, hH₁, h_step_50544, hM₂, h_step_32741, hH₂⟩ := AuxNs4519.aux_sym_6661 aux_sym_1538 hdc hN hT h_step_41258 h_step_55372 h1b h_step_30231 h2b
  exact ⟨h_step_24774, AuxNs4519.aux_lem_7957 aux_sym_1538 hdc hN hT h_step_41943 he he1 hΛ h_step_41258 hG h_step_37854 hA h_step_24774 hH₁ h_step_50544 hM₂ h_step_32741 hH₂⟩

end aux_sym_9833.Field.AuxNs305.AuxNs6649
