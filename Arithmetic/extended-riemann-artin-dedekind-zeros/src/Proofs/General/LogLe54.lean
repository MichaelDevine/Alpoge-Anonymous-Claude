module

public import Mathlib

@[expose] public section

noncomputable section
namespace aux_sym_9833

theorem log_le_lem_703 {T β aux_sym_9563 R : ℝ} (hT : 100 ≤ T) (hβ : 1 ≤ β) (hN1 : 1 ≤ aux_sym_9563) (h_step_38920 : aux_sym_9563 ≤ T) (hR : 1 ≤ R) :
    aux_sym_9563 * (β * R) + 2000 * aux_sym_9563 * (aux_sym_9563 * (R + 2)) * Real.log (2 * (aux_sym_9563 * (R + 2)) / (T ^ 200)⁻¹) ≤
      β * (36001 * T ^ 203 * R ^ 2) := by
  have aux_sym_4786 : 0 < T := by linarith
  have hS : 0 < T ^ 200 := pow_pos aux_sym_4786 200
  have hA : aux_sym_9563 * (R + 2) ≤ 3 * T * R := by nlinarith
  have h_step_37854 : 0 < aux_sym_9563 * (R + 2) := by positivity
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
  have h2 : 2000 * aux_sym_9563 * (aux_sym_9563 * (R + 2)) * Real.log (2 * (aux_sym_9563 * (R + 2)) / (T ^ 200)⁻¹) ≤
      2000 * T * (3 * T * R) * (6 * T ^ 201 * R) := by
    have h_step_35558 : 2000 * aux_sym_9563 * (aux_sym_9563 * (R + 2)) ≤ 2000 * T * (3 * T * R) := by
      have := mul_le_mul h_step_38920 hA h_step_37854.le (by linarith)
      nlinarith
    exact mul_le_mul h_step_35558 aux_sym_5417 h_step_46413 (by positivity)
  have h3 : aux_sym_9563 * (β * R) ≤ T * (β * R) := mul_le_mul_of_nonneg_right h_step_38920 (by positivity)
  have h4 : T * (β * R) ≤ β * (T ^ 203 * R ^ 2) := by
    have h_step_23329 : T ≤ T ^ 203 := by
      calc T = T ^ 1 := (pow_one T).symm
        _ ≤ T ^ 203 := pow_le_pow_right₀ (by linarith) (by norm_num)
    have h_step_10213 : R ≤ R ^ 2 := by nlinarith
    have := mul_le_mul h_step_23329 h_step_10213 (by linarith) (by positivity)
    nlinarith
  have h5 : 2000 * T * (3 * T * R) * (6 * T ^ 201 * R) ≤ β * (36000 * T ^ 203 * R ^ 2) := by
    have e : 2000 * T * (3 * T * R) * (6 * T ^ 201 * R) = 36000 * T ^ 203 * R ^ 2 := by ring
    rw [e]
    have : 0 ≤ 36000 * T ^ 203 * R ^ 2 := by positivity
    nlinarith
  nlinarith

theorem aux_le_lem_6245 {T β aux_sym_9563 R Λ : ℝ} (hT : 100 ≤ T) (hβ : 1 ≤ β) (hN1 : 1 ≤ aux_sym_9563) (h_step_38920 : aux_sym_9563 ≤ T) (hR : 1 ≤ R)
    (hΛ : β * T ^ 810 * R ^ 3 ≤ Λ) :
    8 * (aux_sym_9563 * (R + 2)) * aux_sym_9563 ^ 3 * (aux_sym_9563 * (β * R) + 2000 * aux_sym_9563 * (aux_sym_9563 * (R + 2)) *
      Real.log (2 * (aux_sym_9563 * (R + 2)) / (T ^ 200)⁻¹)) / ((T ^ 200)⁻¹) ^ 3 ≤ Λ := by
  have aux_sym_4786 : 0 < T := by linarith
  have hA : aux_sym_9563 * (R + 2) ≤ 3 * T * R := by nlinarith
  have aux_sym_7472 := log_le_lem_703 hT hβ hN1 h_step_38920 hR
  have aux_sym_4271 : aux_sym_9563 ^ 3 ≤ T ^ 3 := pow_le_pow_left₀ (by linarith) h_step_38920 3
  rw [div_eq_mul_inv, inv_pow, inv_inv]
  have h_step_5343 : 0 ≤ aux_sym_9563 * (β * R) + 2000 * aux_sym_9563 * (aux_sym_9563 * (R + 2)) *
      Real.log (2 * (aux_sym_9563 * (R + 2)) / (T ^ 200)⁻¹) := by
    have : 0 ≤ Real.log (2 * (aux_sym_9563 * (R + 2)) / (T ^ 200)⁻¹) := by
      rw [div_inv_eq_mul]
      apply Real.log_nonneg
      have : 1 ≤ T ^ 200 := one_le_pow₀ (by linarith)
      have h1 : 1 ≤ aux_sym_9563 * (R + 2) := by nlinarith
      nlinarith
    positivity
  have step : 8 * (aux_sym_9563 * (R + 2)) * aux_sym_9563 ^ 3 * (aux_sym_9563 * (β * R) + 2000 * aux_sym_9563 * (aux_sym_9563 * (R + 2)) *
      Real.log (2 * (aux_sym_9563 * (R + 2)) / (T ^ 200)⁻¹)) * (T ^ 200) ^ 3 ≤
      8 * (3 * T * R) * T ^ 3 * (β * (36001 * T ^ 203 * R ^ 2)) * (T ^ 200) ^ 3 := by
    gcongr
  refine step.trans (le_trans ?_ hΛ)
  have e : 8 * (3 * T * R) * T ^ 3 * (β * (36001 * T ^ 203 * R ^ 2)) * (T ^ 200) ^ 3 =
      864024 * (β * T ^ 807 * R ^ 3) := by ring
  have e2 : β * T ^ 810 * R ^ 3 = T ^ 3 * (β * T ^ 807 * R ^ 3) := by ring
  rw [e, e2]
  have h3 : (864024 : ℝ) ≤ T ^ 3 := by
    have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 100) hT 3
    norm_num at this
    linarith
  have : 0 ≤ β * T ^ 807 * R ^ 3 := by positivity
  nlinarith

theorem aux_eq_lem_7230 {T : ℝ} (hT : 0 < T) : (T ^ 190)⁻¹ = T ^ 10 * (T ^ 200)⁻¹ := by
  have : T ^ 200 = T ^ 190 * T ^ 10 := by ring
  rw [this, mul_inv]
  field_simp

theorem aux_le_lem_1012 {T : ℝ} (hT : 100 ≤ T) {k : ℕ} (hk : 3 ≤ k) : (864024 : ℝ) ≤ T ^ k := by
  have h3 := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 100) hT 3
  have hk' : T ^ 3 ≤ T ^ k := pow_le_pow_right₀ (by linarith) hk
  norm_num at h3
  linarith

theorem aux_le_lem_9532 {T aux_sym_9563 : ℝ} (hT : 100 ≤ T) (h_step_38920 : aux_sym_9563 ≤ T) :
    aux_sym_9563 * (T ^ 200)⁻¹ + (T ^ 200)⁻¹ ≤ (T ^ 190)⁻¹ ∧ (T ^ 190)⁻¹ < 1 := by
  have aux_sym_4786 : 0 < T := by linarith
  have hu : 0 < (T ^ 200)⁻¹ := by positivity
  have h_step_42554 := aux_le_lem_1012 hT (k := 10) (by norm_num)
  rw [aux_eq_lem_7230 aux_sym_4786]
  refine ⟨?_, ?_⟩
  · have : aux_sym_9563 * (T ^ 200)⁻¹ ≤ T * (T ^ 200)⁻¹ := mul_le_mul_of_nonneg_right h_step_38920 hu.le
    have h1 : T + 1 ≤ T ^ 10 := by
      have h_step_256 := aux_le_lem_1012 hT (k := 9) (by norm_num)
      have e : T ^ 10 = T * T ^ 9 := by ring
      rw [e]
      nlinarith
    nlinarith
  · rw [← aux_eq_lem_7230 aux_sym_4786]
    apply inv_lt_one_of_one_lt₀
    have := aux_le_lem_1012 hT (k := 190) (by norm_num)
    linarith

theorem aux_le_lem_1264 {T β aux_sym_998 aux_sym_9563 : ℝ} (hT : 100 ≤ T) (aux_sym_6804 : 0 ≤ aux_sym_9563) (h_step_38920 : aux_sym_9563 ≤ T) (hβ : T ^ 200 ≤ β)
    (h_step_5902 : aux_sym_998 ≤ β * T ^ 2) :
    41 * aux_sym_9563 * (T ^ 200)⁻¹ + (T ^ 200)⁻¹ ≤ 1 ∧
    4 * (aux_sym_998 * (41 * aux_sym_9563 * (T ^ 200)⁻¹ + (T ^ 200)⁻¹)) + 2 * aux_sym_998 / T ^ 200 + 4 +
      aux_sym_998 * (41 * aux_sym_9563 * (T ^ 200)⁻¹ + (T ^ 200)⁻¹) ≤ β * (T ^ 190)⁻¹ := by
  have aux_sym_4786 : 0 < T := by linarith
  have hS : 0 < T ^ 200 := pow_pos aux_sym_4786 200
  have hu : 0 < (T ^ 200)⁻¹ := by positivity
  have h_step_35209 : (T ^ 200)⁻¹ * T ^ 200 = 1 := inv_mul_cancel₀ hS.ne'
  have h_step_45916 : 0 ≤ β := le_trans hS.le hβ
  have he : 41 * aux_sym_9563 * (T ^ 200)⁻¹ + (T ^ 200)⁻¹ ≤ 42 * T * (T ^ 200)⁻¹ := by
    have : aux_sym_9563 * (T ^ 200)⁻¹ ≤ T * (T ^ 200)⁻¹ := mul_le_mul_of_nonneg_right h_step_38920 hu.le
    nlinarith
  have he0 : 0 ≤ 41 * aux_sym_9563 * (T ^ 200)⁻¹ + (T ^ 200)⁻¹ := by positivity
  have h_step_42554 := aux_le_lem_1012 hT (k := 10) (by norm_num)
  have aux_sym_9278 : T ^ 3 * (T ^ 200)⁻¹ ≤ T ^ 10 * (T ^ 200)⁻¹ :=
    mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by linarith) (by norm_num)) hu.le
  refine ⟨?_, ?_⟩
  · have h1 : 42 * T ≤ T ^ 200 := by
      have : 42 * T ≤ T ^ 2 := by nlinarith
      have : T ^ 2 ≤ T ^ 200 := pow_le_pow_right₀ (by linarith) (by norm_num)
      linarith
    have := mul_le_mul_of_nonneg_right h1 hu.le
    rw [mul_inv_cancel₀ hS.ne'] at this
    linarith
  · rw [aux_eq_lem_7230 aux_sym_4786, div_eq_mul_inv]
    have hA1 : aux_sym_998 * (41 * aux_sym_9563 * (T ^ 200)⁻¹ + (T ^ 200)⁻¹) ≤ β * T ^ 2 * (42 * T * (T ^ 200)⁻¹) :=
      mul_le_mul h_step_5902 he he0 (by positivity)
    have hA2 : 2 * aux_sym_998 * (T ^ 200)⁻¹ ≤ 2 * (β * T ^ 2) * (T ^ 200)⁻¹ := by gcongr
    have aux_sym_5044 : (4 : ℝ) ≤ 4 * β * (T ^ 200)⁻¹ := by
      have := mul_le_mul_of_nonneg_right hβ hu.le
      rw [mul_inv_cancel₀ hS.ne'] at this
      linarith
    have aux_sym_8159 : 210 * T ^ 3 + 2 * T ^ 2 + 4 ≤ T ^ 10 := by
      have h7 := aux_le_lem_1012 hT (k := 7) (by norm_num)
      have e : T ^ 10 = T ^ 7 * T ^ 3 := by ring
      have h23 : T ^ 2 ≤ T ^ 3 := pow_le_pow_right₀ (by linarith) (by norm_num)
      have h13 : 1 ≤ T ^ 3 := one_le_pow₀ (by linarith)
      rw [e]
      nlinarith
    have hfin := mul_le_mul_of_nonneg_left aux_sym_8159 (by positivity : 0 ≤ β * (T ^ 200)⁻¹)
    have e1 : β * T ^ 2 * (42 * T * (T ^ 200)⁻¹) = 42 * (β * (T ^ 200)⁻¹) * T ^ 3 := by ring
    rw [e1] at hA1
    nlinarith

theorem aux_le_lem_9589 {T e τ : ℝ} {c : ℕ} (hT : 100 ≤ T) (hc : 1000 ≤ c) (he0 : 0 < e) (he : e ≤ (T ^ c)⁻¹)
    (hτ : τ ≤ (e / T) ^ 4) : τ ≤ (T ^ 1000)⁻¹ := by
  have aux_sym_9572 : 1 ≤ T := by linarith
  have hc1 : (T ^ c)⁻¹ ≤ (T ^ 1000)⁻¹ :=
    inv_anti₀ (by positivity) (pow_le_pow_right₀ aux_sym_9572 hc)
  have h1 : (T ^ 1000)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ aux_sym_9572)
  have he1 : e ≤ 1 := by linarith
  have hd : e / T ≤ e := div_le_self he0.le aux_sym_9572
  have h4 : (e / T) ^ 4 ≤ e ^ 4 := pow_le_pow_left₀ (by positivity) hd 4
  have h5 : e ^ 4 ≤ e := pow_le_of_le_one he0.le he1 (by norm_num)
  linarith

theorem aux_le_lem_1278 {T k aux_sym_4014 aux_sym_7106 : ℝ} {c : ℕ} (hT : 100 ≤ T) (hc : 1000 ≤ c) (hk : k ≤ T ^ 61)
    (h_step_17208 : 0 < aux_sym_4014) (h_step_17581 : aux_sym_4014 * T ^ c ≤ aux_sym_7106) : (k + 2) * aux_sym_4014 / aux_sym_7106 ≤ 3 * (T ^ 939)⁻¹ := by
  have aux_sym_4786 : 0 < T := by linarith
  have aux_sym_9572 : 1 ≤ T := by linarith
  have hc' : T ^ 1000 ≤ T ^ c := pow_le_pow_right₀ aux_sym_9572 hc
  have aux_sym_6804 : 0 < aux_sym_7106 := lt_of_lt_of_le (by positivity) h_step_17581
  rw [div_le_iff₀ aux_sym_6804]
  have aux_sym_6589 : (T ^ 939)⁻¹ * T ^ 939 = 1 := inv_mul_cancel₀ (by positivity)
  have hN' : aux_sym_4014 * (T ^ 939 * T ^ 61) ≤ aux_sym_7106 := by
    have : T ^ 1000 = T ^ 939 * T ^ 61 := by ring
    rw [← this]
    exact le_trans (mul_le_mul_of_nonneg_left hc' h_step_17208.le) h_step_17581
  have aux_sym_10642 : 0 ≤ (T ^ 939)⁻¹ := by positivity
  have h1 := mul_le_mul_of_nonneg_left hN' aux_sym_10642
  have e : (T ^ 939)⁻¹ * (aux_sym_4014 * (T ^ 939 * T ^ 61)) = aux_sym_4014 * T ^ 61 := by
    calc (T ^ 939)⁻¹ * (aux_sym_4014 * (T ^ 939 * T ^ 61)) = ((T ^ 939)⁻¹ * T ^ 939) * (aux_sym_4014 * T ^ 61) := by ring
      _ = aux_sym_4014 * T ^ 61 := by rw [aux_sym_6589, one_mul]
  rw [e] at h1
  have h2 : k + 2 ≤ 3 * T ^ 61 := by
    have : 1 ≤ T ^ 61 := one_le_pow₀ aux_sym_9572
    linarith
  have := mul_le_mul_of_nonneg_right h2 h_step_17208.le
  nlinarith

theorem aux_le_lem_336 {T τ w : ℝ} (hT : 100 ≤ T) (h_step_31128 : 0 ≤ τ) (hτ : τ ≤ (T ^ 1000)⁻¹) (hw : w ≤ 3 * (T ^ 939)⁻¹) :
    τ / 4 + (τ / 4 + w) ≤ (T ^ (4 * 200 + 4))⁻¹ := by
  have aux_sym_4786 : 0 < T := by linarith
  have aux_sym_9572 : 1 ≤ T := by linarith
  have h1 : (T ^ 1000)⁻¹ ≤ (T ^ 939)⁻¹ := inv_anti₀ (by positivity) (pow_le_pow_right₀ aux_sym_9572 (by norm_num))
  have h2 : 4 * (T ^ 939)⁻¹ ≤ (T ^ (4 * 200 + 4))⁻¹ := by
    rw [← div_eq_mul_inv, div_le_iff₀ (by positivity)]
    have e : T ^ 939 = T ^ 135 * T ^ (4 * 200 + 4) := by ring
    rw [e, mul_comm (T ^ 135), ← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]
    have := aux_le_lem_1012 hT (k := 135) (by norm_num)
    linarith
  linarith

theorem aux_le_lem_6450 {T aux_sym_4373 h_step_11684 G aux_sym_4014 aux_sym_7106 : ℝ} {c : ℕ} (hT : 100 ≤ T) (hc : 1000 ≤ c) (hP0 : 0 ≤ aux_sym_4373)
    (h_step_43370 : aux_sym_4373 ≤ h_step_11684) (hG : 1 ≤ G) (h_step_30366 : h_step_11684 * G ≤ aux_sym_4014) (h_step_17581 : aux_sym_4014 * T ^ c ≤ aux_sym_7106) : aux_sym_4373 / aux_sym_7106 ≤ (T ^ 1000)⁻¹ := by
  have aux_sym_9572 : 1 ≤ T := by linarith
  have h_step_33655 : 0 ≤ h_step_11684 := le_trans hP0 h_step_43370
  have hc' : T ^ 1000 ≤ T ^ c := pow_le_pow_right₀ aux_sym_9572 hc
  have hS : 0 < T ^ 1000 := by positivity
  have hN : aux_sym_4373 * T ^ 1000 ≤ aux_sym_7106 := by
    have a1 : aux_sym_4373 * T ^ 1000 ≤ h_step_11684 * T ^ c := mul_le_mul h_step_43370 hc' hS.le h_step_33655
    have a2 : h_step_11684 ≤ aux_sym_4014 := le_trans (le_mul_of_one_le_right h_step_33655 hG) h_step_30366
    have a3 : h_step_11684 * T ^ c ≤ aux_sym_4014 * T ^ c := mul_le_mul_of_nonneg_right a2 (by positivity)
    linarith
  rcases hP0.lt_or_eq with hP | hP
  · have aux_sym_6804 : 0 < aux_sym_7106 := lt_of_lt_of_le (by positivity) hN
    rw [div_le_iff₀ aux_sym_6804, ← div_eq_inv_mul, le_div_iff₀ hS]
    linarith
  · rw [← hP, zero_div]
    positivity

theorem aux_le_lem_2043 {T β Λ : ℝ} {cH : ℕ} (hT : 100 ≤ T) (hβ : 1 ≤ β) (hΛ : (β * T) ^ (3 * cH + 1000) ≤ Λ) :
    β * T ^ 810 * (T ^ cH) ^ 3 ≤ Λ := by
  have aux_sym_9572 : 1 ≤ T := by linarith
  refine le_trans ?_ hΛ
  rw [mul_pow, ← pow_mul]
  have h1 : β ≤ β ^ (3 * cH + 1000) := by
    calc β = β ^ 1 := (pow_one β).symm
      _ ≤ β ^ (3 * cH + 1000) := pow_le_pow_right₀ hβ (by omega)
  have h2 : T ^ 810 * T ^ (cH * 3) ≤ T ^ (3 * cH + 1000) := by
    rw [← pow_add]
    exact pow_le_pow_right₀ aux_sym_9572 (by omega)
  have : 0 ≤ T ^ 810 * T ^ (cH * 3) := by positivity
  calc β * T ^ 810 * T ^ (cH * 3) = β * (T ^ 810 * T ^ (cH * 3)) := by ring
    _ ≤ β ^ (3 * cH + 1000) * T ^ (3 * cH + 1000) := mul_le_mul h1 h2 this (by positivity)

theorem aux_le_lem_1403 {T β aux_sym_998 : ℝ} {cH : ℕ} (hT : 100 ≤ T) (hβ : 1 ≤ β) (h_step_47831 : 0 ≤ aux_sym_998) (h_step_5902 : aux_sym_998 ≤ β * T ^ 2) :
    aux_sym_998 * (β * (36001 * T ^ 203 * (T ^ cH) ^ 2)) ≤ (β * T) ^ (3 * cH + 1000) := by
  have aux_sym_9572 : 1 ≤ T := by linarith
  have h0 : 0 ≤ β * (36001 * T ^ 203 * (T ^ cH) ^ 2) := by positivity
  refine le_trans (mul_le_mul_of_nonneg_right h_step_5902 h0) ?_
  rw [mul_pow, ← pow_mul]
  have h1 : β ^ 2 ≤ β ^ (3 * cH + 1000) := pow_le_pow_right₀ hβ (by omega)
  have h5 := aux_le_lem_1012 hT (k := 5) (by norm_num)
  have h2 : 36001 * T ^ 205 * T ^ (cH * 2) ≤ T ^ (3 * cH + 1000) := by
    have e : T ^ (3 * cH + 1000) = T ^ 5 * T ^ 205 * T ^ (cH * 2) * T ^ (cH + 790) := by
      rw [← pow_add, ← pow_add, ← pow_add, show 5 + 205 + cH * 2 + (cH + 790) = 3 * cH + 1000 by omega]
    rw [e]
    have a : 1 ≤ T ^ (cH + 790) := one_le_pow₀ aux_sym_9572
    have b : 0 ≤ T ^ 205 * T ^ (cH * 2) := by positivity
    have c2 : 36001 * (T ^ 205 * T ^ (cH * 2)) ≤ T ^ 5 * (T ^ 205 * T ^ (cH * 2)) :=
      mul_le_mul_of_nonneg_right (by linarith) b
    have aux_sym_10146 : T ^ 5 * (T ^ 205 * T ^ (cH * 2)) ≤ T ^ 5 * (T ^ 205 * T ^ (cH * 2)) * T ^ (cH + 790) :=
      le_mul_of_one_le_right (by positivity) a
    calc 36001 * T ^ 205 * T ^ (cH * 2) = 36001 * (T ^ 205 * T ^ (cH * 2)) := by ring
      _ ≤ _ := c2.trans aux_sym_10146
      _ = T ^ 5 * T ^ 205 * T ^ (cH * 2) * T ^ (cH + 790) := by ring
  have e2 : β * T ^ 2 * (β * (36001 * T ^ 203 * T ^ (cH * 2))) = β ^ 2 * (36001 * T ^ 205 * T ^ (cH * 2)) := by
    ring
  rw [e2]
  exact mul_le_mul h1 h2 (by positivity) (by positivity)

end aux_sym_9833
