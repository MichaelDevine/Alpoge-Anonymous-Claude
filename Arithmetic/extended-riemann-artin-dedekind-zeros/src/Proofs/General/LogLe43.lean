module
public import Mathlib

@[expose] public section

namespace aux_sym_9833.Field.AuxNs305.AuxNs6897

theorem log_le_lem_799 {T β aux_sym_9563 aux_sym_9065 R : ℝ} (hT : 100 ≤ T) (hβ : 1 ≤ β) (hN1 : 1 ≤ aux_sym_9563) (h_step_38920 : aux_sym_9563 ≤ T)
    (hc0 : 0 ≤ aux_sym_9065) (h_step_14040 : aux_sym_9065 ≤ T) (hR : 1 ≤ R) :
    0 ≤ aux_sym_9563 * (β * R) + aux_sym_9065 * aux_sym_9563 * (aux_sym_9563 * (R + 2)) * Real.log (2 * (aux_sym_9563 * (R + 2)) / (T ^ 200)⁻¹) ∧
    aux_sym_9563 * (β * R) + aux_sym_9065 * aux_sym_9563 * (aux_sym_9563 * (R + 2)) * Real.log (2 * (aux_sym_9563 * (R + 2)) / (T ^ 200)⁻¹) ≤
      β * (19 * T ^ 204 * R ^ 2) := by
  have aux_sym_4786 : 0 < T := by linarith
  have hS : 0 < T ^ 200 := pow_pos aux_sym_4786 200
  have hA : aux_sym_9563 * (R + 2) ≤ 3 * T * R := by nlinarith
  have hA1 : 1 ≤ aux_sym_9563 * (R + 2) := by nlinarith
  have h_step_46413 : 0 ≤ Real.log (2 * (aux_sym_9563 * (R + 2)) / (T ^ 200)⁻¹) := by
    rw [div_inv_eq_mul]
    apply Real.log_nonneg
    have : 1 ≤ T ^ 200 := one_le_pow₀ (by linarith)
    nlinarith
  have aux_sym_5417 : Real.log (2 * (aux_sym_9563 * (R + 2)) / (T ^ 200)⁻¹) ≤ 6 * T ^ 201 * R := by
    rw [div_inv_eq_mul]
    refine (Real.log_le_self (by positivity)).trans ?_
    have h1 : T ^ 201 = T * T ^ 200 := by ring
    rw [h1]
    have := mul_le_mul_of_nonneg_right hA hS.le
    nlinarith
  set aux_sym_5128 := Real.log (2 * (aux_sym_9563 * (R + 2)) / (T ^ 200)⁻¹) with h_step_48459
  have h_step_7475 : aux_sym_9065 * aux_sym_9563 ≤ T * T := mul_le_mul h_step_14040 h_step_38920 (by linarith) aux_sym_4786.le
  have h_step_11206 : 0 ≤ aux_sym_9065 * aux_sym_9563 := mul_nonneg hc0 (by linarith)
  have h_step_8236 : aux_sym_9065 * aux_sym_9563 * (aux_sym_9563 * (R + 2)) ≤ T * T * (3 * T * R) :=
    mul_le_mul h_step_7475 hA (by linarith) (by positivity)
  have h_step_7655 : 0 ≤ aux_sym_9065 * aux_sym_9563 * (aux_sym_9563 * (R + 2)) := mul_nonneg h_step_11206 (by linarith)
  have h2 : aux_sym_9065 * aux_sym_9563 * (aux_sym_9563 * (R + 2)) * aux_sym_5128 ≤ T * T * (3 * T * R) * (6 * T ^ 201 * R) :=
    mul_le_mul h_step_8236 aux_sym_5417 h_step_46413 (by positivity)
  have h_step_41701 : 0 ≤ aux_sym_9065 * aux_sym_9563 * (aux_sym_9563 * (R + 2)) * aux_sym_5128 := mul_nonneg h_step_7655 h_step_46413
  have h3 : aux_sym_9563 * (β * R) ≤ T * (β * R) := mul_le_mul_of_nonneg_right h_step_38920 (by positivity)
  have h_step_38790 : 0 ≤ aux_sym_9563 * (β * R) := by positivity
  have e : T * T * (3 * T * R) * (6 * T ^ 201 * R) = 18 * (T ^ 204 * R ^ 2) := by ring
  have h_step_23329 : T ≤ T ^ 204 := by
    calc T = T ^ 1 := (pow_one T).symm
      _ ≤ T ^ 204 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have h_step_10213 : R ≤ R ^ 2 := by nlinarith
  have h4 : T * R ≤ T ^ 204 * R ^ 2 := mul_le_mul h_step_23329 h_step_10213 (by linarith) (by positivity)
  have h_step_54353 : 0 ≤ T ^ 204 * R ^ 2 := by positivity
  have h5 : 18 * (T ^ 204 * R ^ 2) ≤ 18 * (β * (T ^ 204 * R ^ 2)) := by
    have := mul_le_mul_of_nonneg_right hβ h_step_54353
    linarith
  have aux_sym_10106 : T * (β * R) = β * (T * R) := by ring
  have h7 : β * (T * R) ≤ β * (T ^ 204 * R ^ 2) := mul_le_mul_of_nonneg_left h4 (by linarith)
  refine ⟨by linarith, ?_⟩
  have e2 : β * (19 * T ^ 204 * R ^ 2) = β * (T ^ 204 * R ^ 2) + 18 * (β * (T ^ 204 * R ^ 2)) := by ring
  rw [e2]
  linarith

theorem log_le_lem_440 {T β aux_sym_9563 aux_sym_6630 aux_sym_9065 R : ℝ} (hT : 100 ≤ T) (hβ : 1 ≤ β) (hN1 : 1 ≤ aux_sym_9563) (h_step_38920 : aux_sym_9563 ≤ T)
    (aux_sym_6653 : 0 ≤ aux_sym_6630) (h_step_53920 : aux_sym_6630 ≤ T) (hc0 : 0 ≤ aux_sym_9065) (h_step_14040 : aux_sym_9065 ≤ T) (hR : 1 ≤ R) :
    aux_sym_6630 * (8 * (aux_sym_9563 * (R + 2)) * aux_sym_9563 ^ 3 * (aux_sym_9563 * (β * R) + aux_sym_9065 * aux_sym_9563 * (aux_sym_9563 * (R + 2)) *
      Real.log (2 * (aux_sym_9563 * (R + 2)) / (T ^ 200)⁻¹))) / ((T ^ 200)⁻¹) ^ 3 ≤ β * (T ^ 1000 * R ^ 3) := by
  obtain ⟨hI0, hI⟩ := log_le_lem_799 hT hβ hN1 h_step_38920 hc0 h_step_14040 hR
  have aux_sym_4786 : 0 < T := by linarith
  have hA : aux_sym_9563 * (R + 2) ≤ 3 * T * R := by nlinarith
  have h_step_37854 : 0 ≤ aux_sym_9563 * (R + 2) := by nlinarith
  have aux_sym_4271 : aux_sym_9563 ^ 3 ≤ T ^ 3 := pow_le_pow_left₀ (by linarith) h_step_38920 3
  rw [div_eq_mul_inv, inv_pow, inv_inv]
  set I := aux_sym_9563 * (β * R) + aux_sym_9065 * aux_sym_9563 * (aux_sym_9563 * (R + 2)) * Real.log (2 * (aux_sym_9563 * (R + 2)) / (T ^ 200)⁻¹) with h_step_23368
  have h1 : 8 * (aux_sym_9563 * (R + 2)) * aux_sym_9563 ^ 3 ≤ 8 * (3 * T * R) * T ^ 3 :=
    mul_le_mul (by linarith) aux_sym_4271 (by positivity) (by positivity)
  have h_step_42554 : 0 ≤ 8 * (aux_sym_9563 * (R + 2)) * aux_sym_9563 ^ 3 := mul_nonneg (by linarith) (by positivity)
  have h2 : 8 * (aux_sym_9563 * (R + 2)) * aux_sym_9563 ^ 3 * I ≤ 8 * (3 * T * R) * T ^ 3 * (β * (19 * T ^ 204 * R ^ 2)) :=
    mul_le_mul h1 hI hI0 (by positivity)
  have h3 : aux_sym_6630 * (8 * (aux_sym_9563 * (R + 2)) * aux_sym_9563 ^ 3 * I) ≤
      T * (8 * (3 * T * R) * T ^ 3 * (β * (19 * T ^ 204 * R ^ 2))) :=
    mul_le_mul h_step_53920 h2 (mul_nonneg h_step_42554 hI0) aux_sym_4786.le
  have h4 := mul_le_mul_of_nonneg_right h3 (by positivity : (0 : ℝ) ≤ (T ^ 200) ^ 3)
  refine h4.trans ?_
  have e : T * (8 * (3 * T * R) * T ^ 3 * (β * (19 * T ^ 204 * R ^ 2))) * (T ^ 200) ^ 3 =
      456 * T ^ 809 * (β * R ^ 3) := by ring
  rw [e]
  have h_step_53816 : (456 : ℝ) ≤ T ^ 191 := by
    have : T ^ 2 ≤ T ^ 191 := pow_le_pow_right₀ (by linarith) (by norm_num)
    nlinarith
  have h5 : 456 * T ^ 809 ≤ T ^ 1000 := by
    have e2 : T ^ 1000 = T ^ 809 * T ^ 191 := by ring
    rw [e2]
    have := mul_le_mul_of_nonneg_left h_step_53816 (pow_pos aux_sym_4786 809).le
    linarith
  have := mul_le_mul_of_nonneg_right h5 (by positivity : (0 : ℝ) ≤ β * R ^ 3)
  have aux_sym_7858 : β * (T ^ 1000 * R ^ 3) = T ^ 1000 * (β * R ^ 3) := by ring
  rw [aux_sym_7858]
  exact this

theorem log_le_lem_369 {T β aux_sym_9563 aux_sym_9065 aux_sym_998 R : ℝ} (hT : 100 ≤ T) (hβ : 1 ≤ β) (hN1 : 1 ≤ aux_sym_9563) (h_step_38920 : aux_sym_9563 ≤ T)
    (hc0 : 0 ≤ aux_sym_9065) (h_step_14040 : aux_sym_9065 ≤ T) (h_step_47831 : 0 ≤ aux_sym_998) (h_step_5902 : aux_sym_998 ≤ β * T ^ 2) (hR : 1 ≤ R) :
    aux_sym_998 * (aux_sym_9563 * (β * R) + aux_sym_9065 * aux_sym_9563 * (aux_sym_9563 * (R + 2)) *
      Real.log (2 * (aux_sym_9563 * (R + 2)) / (T ^ 200)⁻¹)) ≤ β ^ 2 * (T ^ 1000 * R ^ 3) := by
  obtain ⟨hI0, hI⟩ := log_le_lem_799 hT hβ hN1 h_step_38920 hc0 h_step_14040 hR
  have aux_sym_4786 : 0 < T := by linarith
  have h1 := mul_le_mul h_step_5902 hI hI0 (by positivity)
  refine h1.trans ?_
  have e : β * T ^ 2 * (β * (19 * T ^ 204 * R ^ 2)) = β ^ 2 * (19 * T ^ 206 * R ^ 2) := by ring
  rw [e]
  have h_step_9170 : 19 * T ^ 206 ≤ T ^ 1000 := by
    have e2 : T ^ 1000 = T ^ 206 * T ^ 794 := by ring
    have : T ^ 2 ≤ T ^ 794 := pow_le_pow_right₀ (by linarith) (by norm_num)
    have h' : (19 : ℝ) ≤ T ^ 794 := by nlinarith
    rw [e2]
    have := mul_le_mul_of_nonneg_left h' (pow_pos aux_sym_4786 206).le
    linarith
  have h_step_2079 : R ^ 2 ≤ R ^ 3 := pow_le_pow_right₀ hR (by norm_num)
  have h2 : 19 * T ^ 206 * R ^ 2 ≤ T ^ 1000 * R ^ 3 :=
    mul_le_mul h_step_9170 h_step_2079 (by positivity) (by positivity)
  exact mul_le_mul_of_nonneg_left h2 (by positivity)

theorem log_le_lem_608 {T β aux_sym_9563 aux_sym_6630 aux_sym_9065 Λ : ℝ} {cH : ℕ} (hT : 100 ≤ T) (hβ : 1 ≤ β) (hN1 : 1 ≤ aux_sym_9563) (h_step_38920 : aux_sym_9563 ≤ T)
    (aux_sym_6653 : 0 ≤ aux_sym_6630) (h_step_53920 : aux_sym_6630 ≤ T) (hc0 : 0 ≤ aux_sym_9065) (h_step_14040 : aux_sym_9065 ≤ T) (hΛ : (β * T) ^ (3 * cH + 1000) ≤ Λ) :
    aux_sym_6630 * (8 * (aux_sym_9563 * (T ^ cH + 2)) * aux_sym_9563 ^ 3 * (aux_sym_9563 * (β * T ^ cH) + aux_sym_9065 * aux_sym_9563 * (aux_sym_9563 * (T ^ cH + 2)) *
      Real.log (2 * (aux_sym_9563 * (T ^ cH + 2)) / (T ^ 200)⁻¹))) / ((T ^ 200)⁻¹) ^ 3 ≤ Λ := by
  have hR : 1 ≤ T ^ cH := one_le_pow₀ (by linarith)
  refine (log_le_lem_440 hT hβ hN1 h_step_38920 aux_sym_6653 h_step_53920 hc0 h_step_14040 hR).trans (le_trans ?_ hΛ)
  have aux_sym_4786 : 0 < T := by linarith
  have hb : β ≤ β ^ (3 * cH + 1000) := by
    have := pow_le_pow_right₀ hβ (show 1 ≤ 3 * cH + 1000 by omega)
    simpa using this
  have e : (β * T) ^ (3 * cH + 1000) = β ^ (3 * cH + 1000) * (T ^ 1000 * (T ^ cH) ^ 3) := by
    rw [mul_pow, ← pow_mul, pow_add T]
    ring
  rw [e]
  exact mul_le_mul_of_nonneg_right hb (by positivity)

theorem log_le_lem_528 {T β aux_sym_9563 aux_sym_9065 aux_sym_998 : ℝ} {cH : ℕ} (hT : 100 ≤ T) (hβ : 1 ≤ β) (hN1 : 1 ≤ aux_sym_9563) (h_step_38920 : aux_sym_9563 ≤ T)
    (hc0 : 0 ≤ aux_sym_9065) (h_step_14040 : aux_sym_9065 ≤ T) (h_step_47831 : 0 ≤ aux_sym_998) (h_step_5902 : aux_sym_998 ≤ β * T ^ 2) :
    aux_sym_998 * (aux_sym_9563 * (β * T ^ cH) + aux_sym_9065 * aux_sym_9563 * (aux_sym_9563 * (T ^ cH + 2)) *
      Real.log (2 * (aux_sym_9563 * (T ^ cH + 2)) / (T ^ 200)⁻¹)) ≤ (β * T) ^ (3 * cH + 1000) := by
  have hR : 1 ≤ T ^ cH := one_le_pow₀ (by linarith)
  refine (log_le_lem_369 hT hβ hN1 h_step_38920 hc0 h_step_14040 h_step_47831 h_step_5902 hR).trans ?_
  have aux_sym_4786 : 0 < T := by linarith
  have hb : β ^ 2 ≤ β ^ (3 * cH + 1000) := pow_le_pow_right₀ hβ (by omega)
  have e : (β * T) ^ (3 * cH + 1000) = β ^ (3 * cH + 1000) * (T ^ 1000 * (T ^ cH) ^ 3) := by
    rw [mul_pow, ← pow_mul, pow_add T]
    ring
  rw [e]
  exact mul_le_mul_of_nonneg_right hb (by positivity)

end aux_sym_9833.Field.AuxNs305.AuxNs6897
