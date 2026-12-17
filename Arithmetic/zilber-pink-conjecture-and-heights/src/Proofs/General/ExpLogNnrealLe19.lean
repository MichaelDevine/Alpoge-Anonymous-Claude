module

public import Proofs.Measure.MeasurableMeasureZmod67

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section
open scoped NNReal BigOperators
namespace aux_sym_9833.AuxNs3631
open aux_sym_4249 aux_sym_10020 aux_sym_4249.aux_sym_1256


theorem aux_le_lem_610 {T β B τ h_step_11684 X : ℝ} {ch cS E : ℕ} (hT : 100 ≤ T) (h_step_10953 : 1 ≤ β) (hB : B = β * T)
    (hτ : β⁻¹ ≤ τ) (h_step_29079 : 1 ≤ h_step_11684) (hE : 41 * ch + 120 * cS + 1759 ≤ E) (h_step_9377 : h_step_11684 * B ^ E ≤ X) :
    h_step_11684 * (β * T ^ 3) ^ cS ≤ X ∧ h_step_11684 * B ^ ch ≤ X ∧
      4 * h_step_11684 ≤ (T ^ (4 * (3 * cS + 30) + 4))⁻¹ * X ∧ 10 * h_step_11684 ≤ min τ (T ^ (12 * cS + 130))⁻¹ * X := by
  have aux_sym_4786 : (0:ℝ) < T := by linarith
  have aux_sym_9572 : (1:ℝ) ≤ T := by linarith
  have h_step_23350 : (0:ℝ) < h_step_11684 := by linarith
  have h_step_39657 : T ≤ B := hB ▸ le_mul_of_one_le_left aux_sym_4786.le h_step_10953
  have h_step_47962 : β ≤ B := hB ▸ le_mul_of_one_le_right (by linarith) aux_sym_9572
  have hB1 : 1 ≤ B := by linarith
  have hB0 : 0 < B := by linarith
  have h_step_44218 : ∀ a b : ℕ, a ≤ b → B ^ a ≤ B ^ b := fun a b hab => pow_le_pow_right₀ hB1 hab
  have h_step_1261 : ∀ a : ℕ, T ^ a ≤ B ^ a := fun a => pow_le_pow_left₀ aux_sym_4786.le h_step_39657 a
  have hm : ∀ a : ℕ, a ≤ E → h_step_11684 * B ^ a ≤ X := fun a ha =>
    le_trans (mul_le_mul_of_nonneg_left (h_step_44218 a E ha) h_step_23350.le) h_step_9377
  have h_step_54353 : 0 ≤ X := le_trans (by positivity) h_step_9377
  refine ⟨?_, hm ch (by omega), ?_, ?_⟩
  · have h3 : β * T ^ 3 ≤ B ^ 3 := by
      rw [hB, mul_pow]
      have : β ≤ β ^ 3 := by
        calc β = β * 1 * 1 := by ring
          _ ≤ β * β * β := by gcongr
          _ = β ^ 3 := by ring
      exact mul_le_mul_of_nonneg_right this (by positivity)
    have h4 : (β * T ^ 3) ^ cS ≤ B ^ (3 * cS) := by
      rw [pow_mul]; exact pow_le_pow_left₀ (by positivity) h3 cS
    exact le_trans (mul_le_mul_of_nonneg_left h4 h_step_23350.le) (hm _ (by omega))
  · rw [inv_mul_eq_div, le_div_iff₀ (by positivity)]
    have h5 : 4 * T ^ (4 * (3 * cS + 30) + 4) ≤ B ^ (4 * (3 * cS + 30) + 4 + 1) := by
      calc 4 * T ^ (4 * (3 * cS + 30) + 4) ≤ B * B ^ (4 * (3 * cS + 30) + 4) :=
            mul_le_mul (by linarith) (h_step_1261 _) (by positivity) hB0.le
        _ = B ^ (4 * (3 * cS + 30) + 4 + 1) := (pow_succ' B _).symm
    calc 4 * h_step_11684 * T ^ (4 * (3 * cS + 30) + 4) = h_step_11684 * (4 * T ^ (4 * (3 * cS + 30) + 4)) := by ring
      _ ≤ h_step_11684 * B ^ (4 * (3 * cS + 30) + 4 + 1) := mul_le_mul_of_nonneg_left h5 h_step_23350.le
      _ ≤ X := hm _ (by omega)
  · have aux_sym_2099 : (B ^ (12 * cS + 130))⁻¹ ≤ min τ (T ^ (12 * cS + 130))⁻¹ := by
      apply le_min
      · refine le_trans ?_ hτ
        apply inv_anti₀ (by linarith)
        exact le_trans h_step_47962 (by simpa using h_step_44218 1 (12 * cS + 130) (by omega))
      · exact inv_anti₀ (by positivity) (h_step_1261 _)
    refine le_trans ?_ (mul_le_mul_of_nonneg_right aux_sym_2099 h_step_54353)
    rw [inv_mul_eq_div, le_div_iff₀ (by positivity)]
    have h5 : 10 * B ^ (12 * cS + 130) ≤ B ^ (12 * cS + 130 + 1) := by
      calc 10 * B ^ (12 * cS + 130) ≤ B * B ^ (12 * cS + 130) :=
            mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = B ^ (12 * cS + 130 + 1) := (pow_succ' B _).symm
    calc 10 * h_step_11684 * B ^ (12 * cS + 130) = h_step_11684 * (10 * B ^ (12 * cS + 130)) := by ring
      _ ≤ h_step_11684 * B ^ (12 * cS + 130 + 1) := mul_le_mul_of_nonneg_left h5 h_step_23350.le
      _ ≤ X := hm _ (by omega)

theorem aux_le_lem_8996 {T P Q D U H : ℝ} {cS : ℕ} (hT : 100 ≤ T) (hP : P ≤ T)
    (hD1 : 1 ≤ D) (h_step_8519 : 0 ≤ H) (hH : H ≤ 2 * T ^ 40)
    (h_step_46571 : D * T ^ (12 * cS + 262) ≤ 2 * Q) (h_step_35108 : Q ≤ 2 * U * T ^ 40) (h_step_36029 : U * T ^ 40 ≤ Q) :
    P * H * D * T ^ 41 ≤ Q ∧ D * H ^ 2 * (T ^ 3) ^ cS ≤ U ∧
      4 * P * (D * H ^ 2) ≤ (T ^ (4 * (3 * cS + 30) + 4))⁻¹ * U ∧ D * H ^ 2 ≤ U ∧ U ≤ Q := by
  have aux_sym_4786 : (0:ℝ) < T := by linarith
  have aux_sym_9572 : (1:ℝ) ≤ T := by linarith
  have hD0 : (0:ℝ) ≤ D := by linarith
  have aux_sym_5406 : ∀ a b : ℕ, a ≤ b → T ^ a ≤ T ^ b := fun a b hab => pow_le_pow_right₀ aux_sym_9572 hab
  have h_step_26069 : (0:ℝ) < T ^ 40 := pow_pos aux_sym_4786 _
  have hsq : H ^ 2 ≤ 4 * T ^ 80 := by
    have e : 4 * T ^ 80 = (2 * T ^ 40) ^ 2 := by rw [mul_pow, ← pow_mul]; norm_num
    rw [e]; exact pow_le_pow_left₀ h_step_8519 hH 2
  have h_step_2030 : D * T ^ (12 * cS + 222) ≤ 4 * U := by
    have h1 : D * T ^ (12 * cS + 262) ≤ 4 * U * T ^ 40 := by linarith
    have hsplit : T ^ (12 * cS + 262) = T ^ (12 * cS + 222) * T ^ 40 := by
      rw [← pow_add]
    rw [hsplit, ← mul_assoc] at h1
    exact le_of_mul_le_mul_right h1 h_step_26069
  have h_step_23455 : 0 ≤ U := by
    have : 0 ≤ D * T ^ (12 * cS + 222) := by positivity
    linarith
  have h_step_54591 : U ≤ Q := by
    have : U * 1 ≤ U * T ^ 40 := mul_le_mul_of_nonneg_left (one_le_pow₀ aux_sym_9572) h_step_23455
    linarith
  have ha : P * H * D * T ^ 41 ≤ Q := by
    have h1 : P * H ≤ T * (2 * T ^ 40) := mul_le_mul hP hH h_step_8519 aux_sym_4786.le
    have h2 : P * H * D * T ^ 41 ≤ T * (2 * T ^ 40) * D * T ^ 41 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 hD0) (by positivity)
    have h3 : 4 * T ^ 82 ≤ T ^ (12 * cS + 262) := by
      have e : T ^ (12 * cS + 262) = T ^ 82 * T ^ (12 * cS + 180) := by rw [← pow_add]; exact congrArg _ (by omega)
      rw [e]
      have : (4:ℝ) ≤ T ^ (12 * cS + 180) := le_trans (by linarith : (4:ℝ) ≤ T) (by simpa using aux_sym_5406 1 (12 * cS + 180) (by omega))
      have := mul_le_mul_of_nonneg_left this (pow_pos aux_sym_4786 82).le
      linarith
    have h4 : D * (4 * T ^ 82) ≤ D * T ^ (12 * cS + 262) := mul_le_mul_of_nonneg_left h3 hD0
    have e : T * (2 * T ^ 40) * D * T ^ 41 = 2 * (D * T ^ 82) := by ring
    linarith
  have hb : D * H ^ 2 * (T ^ 3) ^ cS ≤ U := by
    rw [← pow_mul]
    have h1 : D * H ^ 2 * T ^ (3 * cS) ≤ D * (4 * T ^ 80) * T ^ (3 * cS) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsq hD0) (by positivity)
    have h_step_17156 : 16 * T ^ (80 + 3 * cS) ≤ T ^ (12 * cS + 222) := by
      have e : T ^ (12 * cS + 222) = T ^ (80 + 3 * cS) * T ^ (9 * cS + 142) := by rw [← pow_add]; exact congrArg _ (by omega)
      rw [e]
      have : (16:ℝ) ≤ T ^ (9 * cS + 142) := le_trans (by linarith : (16:ℝ) ≤ T) (by simpa using aux_sym_5406 1 (9 * cS + 142) (by omega))
      have := mul_le_mul_of_nonneg_left this (pow_pos aux_sym_4786 (80 + 3 * cS)).le
      linarith
    have h2 : D * (16 * T ^ (80 + 3 * cS)) ≤ D * T ^ (12 * cS + 222) := mul_le_mul_of_nonneg_left h_step_17156 hD0
    have e : D * (4 * T ^ 80) * T ^ (3 * cS) = 4 * (D * T ^ (80 + 3 * cS)) := by rw [pow_add]; ring
    have e2 : D * (16 * T ^ (80 + 3 * cS)) = 16 * (D * T ^ (80 + 3 * cS)) := by ring
    linarith
  have hc : 4 * P * (D * H ^ 2) ≤ (T ^ (4 * (3 * cS + 30) + 4))⁻¹ * U := by
    rw [inv_mul_eq_div, le_div_iff₀ (by positivity)]
    have h1 : 4 * P * (D * H ^ 2) ≤ 4 * T * (D * (4 * T ^ 80)) :=
      mul_le_mul (by linarith) (mul_le_mul_of_nonneg_left hsq hD0) (by positivity) (by positivity)
    have h2 := mul_le_mul_of_nonneg_right h1 (pow_pos aux_sym_4786 (4 * (3 * cS + 30) + 4)).le
    have h_step_504 : 64 * T ^ (12 * cS + 205) ≤ T ^ (12 * cS + 222) := by
      have e : T ^ (12 * cS + 222) = T ^ (12 * cS + 205) * T ^ 17 := by rw [← pow_add]
      rw [e]
      have : (64:ℝ) ≤ T ^ 17 := le_trans (by linarith : (64:ℝ) ≤ T) (by simpa using aux_sym_5406 1 17 (by omega))
      have := mul_le_mul_of_nonneg_left this (pow_pos aux_sym_4786 (12 * cS + 205)).le
      linarith
    have h3 : D * (64 * T ^ (12 * cS + 205)) ≤ D * T ^ (12 * cS + 222) := mul_le_mul_of_nonneg_left h_step_504 hD0
    have e : 4 * T * (D * (4 * T ^ 80)) * T ^ (4 * (3 * cS + 30) + 4) = 16 * (D * T ^ (12 * cS + 205)) := by
      rw [show 4 * (3 * cS + 30) + 4 = 12 * cS + 124 by ring, show 12 * cS + 205 = 12 * cS + 124 + 81 by ring]; ring
    have e2 : D * (64 * T ^ (12 * cS + 205)) = 64 * (D * T ^ (12 * cS + 205)) := by ring
    linarith
  have hd : D * H ^ 2 ≤ U := by
    have : D * H ^ 2 * 1 ≤ D * H ^ 2 * (T ^ 3) ^ cS :=
      mul_le_mul_of_nonneg_left (one_le_pow₀ (one_le_pow₀ aux_sym_9572)) (by positivity)
    linarith
  exact ⟨ha, hb, hc, hd, h_step_54591⟩

theorem exp_log_le_lem_30 {T β h_step_11684 τ P : ℝ} {ch cS q h : ℕ} (hT : 100 ≤ T)
    (hβ : T ^ (20 * (2 * ch + 3 * cS + 40) + 60 * cS + (12 * cS + 262) + ch + 1000) ≤ β) (h_step_29079 : 1 ≤ h_step_11684)
    (hq : h_step_11684 * (β * T) ^ (20 * (2 * ch + 3 * cS + 40) + 60 * cS + (12 * cS + 262) + ch + 1000) ≤ q)
    (h_step_7959 : Real.log q ≤ T) (h_step_9218 : 1 ≤ P) (hP : P ≤ T) (hτ : β⁻¹ ≤ τ)
    (h_step_23650 : T ^ 40 ≤ h) (h_step_269 : (h : ℝ) ≤ 2 * T ^ 40) :
    ∃ aux_sym_687 h_step_4302 : ℕ, 1 ≤ aux_sym_687 ∧ 1 ≤ h_step_4302 ∧ (h_step_4302 : ℝ) * T ^ 40 ≤ q ∧ (q : ℝ) ≤ 2 * aux_sym_687 * T ^ (12 * cS + 262) ∧
      P * h * aux_sym_687 * T ^ 41 ≤ q ∧
      h_step_11684 * (β * T ^ 3) ^ cS ≤ ((aux_sym_687 * h ^ 2 : ℕ) : ℝ) ∧ ((aux_sym_687 * h ^ 2 : ℕ) : ℝ) * (T ^ 3) ^ cS ≤ h_step_4302 ∧
      4 * P * ((aux_sym_687 * h ^ 2 : ℕ) : ℝ) ≤ (T ^ (4 * (3 * cS + 30) + 4))⁻¹ * h_step_4302 ∧
      4 * h_step_11684 ≤ (T ^ (4 * (3 * cS + 30) + 4))⁻¹ * ((aux_sym_687 * h ^ 2 : ℕ) : ℝ) ∧
      h_step_11684 * (β * T) ^ ch ≤ (h_step_4302 : ℝ) ∧ (h_step_4302 : ℝ) ≤ Real.exp T ∧
      h_step_11684 * (β * T) ^ ch ≤ ((aux_sym_687 * h ^ 2 : ℕ) : ℝ) ∧ ((aux_sym_687 * h ^ 2 : ℕ) : ℝ) ≤ Real.exp T ∧
      10 * h_step_11684 ≤ min τ (T ^ (12 * cS + 130))⁻¹ * h_step_4302 ∧
      10 * h_step_11684 ≤ min τ (T ^ (12 * cS + 130))⁻¹ * ((aux_sym_687 * h ^ 2 : ℕ) : ℝ) ∧
      10 * h_step_11684 ≤ min τ (T ^ (12 * cS + 130))⁻¹ * q ∧
      Real.log h_step_4302 ≤ T ∧ Real.log ((aux_sym_687 * h ^ 2 : ℕ) : ℝ) ≤ T := by
  have aux_sym_4786 : (0:ℝ) < T := by linarith
  have aux_sym_9572 : (1:ℝ) ≤ T := by linarith
  have h_step_23350 : (0:ℝ) < h_step_11684 := by linarith
  have hC : 20 * (2 * ch + 3 * cS + 40) + 60 * cS + (12 * cS + 262) + ch + 1000 =
      (12 * cS + 262) + 41 + (41 * ch + 120 * cS + 1759) := by omega
  rw [hC] at hβ hq
  set k := 12 * cS + 262 with hk
  set E := 41 * ch + 120 * cS + 1759 with hE
  clear_value k E
  have h_step_10953 : 1 ≤ β := le_trans (one_le_pow₀ aux_sym_9572) hβ
  clear hβ
  have h_step_39657 : T ≤ β * T := le_mul_of_one_le_left aux_sym_4786.le h_step_10953
  have h_step_47962 : β ≤ β * T := le_mul_of_one_le_right (by linarith) aux_sym_9572
  set B := β * T with hB
  clear_value B
  have hB1 : 1 ≤ B := by linarith
  have hB0 : 0 < B := by linarith
  have h_step_19943 : 100 ≤ B := by linarith
  have h_step_31046 : 1 ≤ B ^ E := one_le_pow₀ hB1
  have h_step_35489 : 0 < T ^ k := pow_pos aux_sym_4786 _
  have h_step_26069 : 0 < T ^ 40 := pow_pos aux_sym_4786 _
  set Q : ℝ := (q : ℝ) with hQ
  clear_value Q
  have h_step_8207 : h_step_11684 * T ^ k * T ^ 41 * B ^ E ≤ Q := by
    calc h_step_11684 * T ^ k * T ^ 41 * B ^ E ≤ h_step_11684 * B ^ k * B ^ 41 * B ^ E := by gcongr
      _ = h_step_11684 * B ^ (k + 41 + E) := by rw [pow_add, pow_add]; ring
      _ ≤ Q := hq
  clear hq
  have h_step_17065 : T ^ k * T ^ 41 ≤ Q := by
    have : T ^ k * T ^ 41 ≤ h_step_11684 * T ^ k * T ^ 41 * B ^ E := by
      have h1 : (1:ℝ) ≤ h_step_11684 * B ^ E := by nlinarith
      nlinarith [mul_pos h_step_35489 (pow_pos aux_sym_4786 41)]
    linarith
  have h_step_14497 : (1:ℝ) ≤ T ^ 41 := one_le_pow₀ aux_sym_9572
  have h_step_17208 : 0 < Q := by nlinarith [mul_pos h_step_35489 (pow_pos aux_sym_4786 41)]
  set aux_sym_687 := ⌈Q / T ^ k⌉₊ with h_step_3639
  set h_step_4302 := ⌊Q / T ^ 40⌋₊ with h_step_7095
  have h_step_23423 : 1 ≤ Q / T ^ k := by rw [le_div_iff₀ h_step_35489]; nlinarith
  have hD1 : Q / T ^ k ≤ aux_sym_687 := Nat.le_ceil _
  have aux_sym_8433 : (aux_sym_687 : ℝ) < Q / T ^ k + 1 := Nat.ceil_lt_add_one (by positivity)
  have h_step_47264 : Q ≤ aux_sym_687 * T ^ k := by rw [div_le_iff₀ h_step_35489] at hD1; linarith
  have h_step_46571 : (aux_sym_687 : ℝ) * T ^ k ≤ 2 * Q := by
    have : (aux_sym_687 : ℝ) ≤ 2 * (Q / T ^ k) := by linarith
    calc (aux_sym_687 : ℝ) * T ^ k ≤ 2 * (Q / T ^ k) * T ^ k := by gcongr
      _ = 2 * Q := by field_simp
  have h_step_35758 : T ^ 40 * T ^ 2 ≤ T ^ k * T ^ 41 := by
    rw [← pow_add, ← pow_add]; exact pow_le_pow_right₀ aux_sym_9572 (by omega)
  have h_step_55574 : 2 ≤ Q / T ^ 40 := by
    rw [le_div_iff₀ h_step_26069]
    have : 2 * T ^ 40 ≤ T ^ 40 * T ^ 2 := by nlinarith [one_le_pow₀ (n := 2) aux_sym_9572]
    linarith
  have aux_sym_8118 : (h_step_4302 : ℝ) ≤ Q / T ^ 40 := Nat.floor_le (by positivity)
  have aux_sym_3777 : Q / T ^ 40 < h_step_4302 + 1 := Nat.lt_floor_add_one _
  have h_step_36029 : (h_step_4302 : ℝ) * T ^ 40 ≤ Q := by rw [le_div_iff₀ h_step_26069] at aux_sym_8118; linarith
  have h_step_35108 : Q ≤ 2 * h_step_4302 * T ^ 40 := by
    have : Q / T ^ 40 ≤ 2 * h_step_4302 := by linarith
    rw [div_le_iff₀ h_step_26069] at this; linarith
  have h_step_42301 : (1 : ℝ) ≤ aux_sym_687 := by linarith
  have h_step_49702 : (1 : ℝ) ≤ h_step_4302 := by linarith
  have hD0 : (0:ℝ) < aux_sym_687 := by linarith
  have aux_sym_8602 : (0 : ℝ) ≤ h := by positivity
  have h_step_11315 : (1 : ℝ) ≤ T ^ 80 := one_le_pow₀ aux_sym_9572
  have h_step_50534 : T ^ 80 ≤ (h : ℝ) ^ 2 := by
    have e : T ^ 80 = (T ^ 40) ^ 2 := by rw [← pow_mul]
    rw [e]; exact pow_le_pow_left₀ h_step_26069.le h_step_23650 2
  have h_step_11713 : (aux_sym_687 : ℝ) ≤ aux_sym_687 * (h : ℝ) ^ 2 := by
    have := mul_le_mul_of_nonneg_left (le_trans h_step_11315 h_step_50534) hD0.le; linarith
  have h_step_49671 : 0 ≤ h_step_11684 * B ^ E := by positivity
  have h_step_22353 : h_step_11684 * B ^ E ≤ aux_sym_687 := by
    have h0 : h_step_11684 * B ^ E ≤ h_step_11684 * B ^ E * T ^ 41 := by
      have := mul_le_mul_of_nonneg_left h_step_14497 h_step_49671; linarith
    have h1 : h_step_11684 * B ^ E * T ^ 41 * T ^ k ≤ aux_sym_687 * T ^ k := by
      have e : h_step_11684 * B ^ E * T ^ 41 * T ^ k = h_step_11684 * T ^ k * T ^ 41 * B ^ E := by ring
      linarith
    have h2 := le_of_mul_le_mul_right h1 h_step_35489
    linarith
  have aux_sym_10464 : (2 : ℝ) * T ^ 40 ≤ T ^ k * T ^ 41 := by
    have : (2 : ℝ) ≤ T ^ 2 := le_trans (by linarith : (2:ℝ) ≤ T) (by simpa using pow_le_pow_right₀ aux_sym_9572 (show 1 ≤ 2 by omega))
    have := mul_le_mul_of_nonneg_left this h_step_26069.le
    linarith
  have h_step_6875 : h_step_11684 * B ^ E ≤ h_step_4302 := by
    have h1 : h_step_11684 * B ^ E * (2 * T ^ 40) ≤ h_step_11684 * B ^ E * (T ^ k * T ^ 41) := mul_le_mul_of_nonneg_left aux_sym_10464 h_step_49671
    have h2 : h_step_11684 * B ^ E * (2 * T ^ 40) ≤ h_step_4302 * (2 * T ^ 40) := by
      have e : h_step_11684 * B ^ E * (T ^ k * T ^ 41) = h_step_11684 * T ^ k * T ^ 41 * B ^ E := by ring
      have e2 : (h_step_4302 : ℝ) * (2 * T ^ 40) = 2 * h_step_4302 * T ^ 40 := by ring
      linarith
    exact le_of_mul_le_mul_right h2 (by positivity)
  have h_step_54300 : h_step_11684 * B ^ E ≤ Q := by
    have h1 : (1 : ℝ) ≤ T ^ k * T ^ 41 := le_trans (by linarith [one_le_pow₀ (n := 40) aux_sym_9572] : (1:ℝ) ≤ 2 * T ^ 40) aux_sym_10464
    have := mul_le_mul_of_nonneg_left h1 h_step_49671
    have e : h_step_11684 * B ^ E * (T ^ k * T ^ 41) = h_step_11684 * T ^ k * T ^ 41 * B ^ E := by ring
    linarith
  have hX : ((aux_sym_687 * h ^ 2 : ℕ) : ℝ) = aux_sym_687 * (h : ℝ) ^ 2 := by push_cast; ring
  have h_step_29637 : 41 * ch + 120 * cS + 1759 ≤ E := le_of_eq hE.symm
  obtain ⟨a1, a2, a3, aux_sym_6438⟩ := aux_le_lem_610 hT h_step_10953 hB hτ h_step_29079 h_step_29637 h_step_6875
  obtain ⟨aux_sym_8407, aux_sym_6691, aux_sym_5404, aux_sym_9087⟩ := aux_le_lem_610 hT h_step_10953 hB hτ h_step_29079 h_step_29637 (le_trans h_step_22353 h_step_11713)
  obtain ⟨-, -, -, aux_sym_10046⟩ := aux_le_lem_610 hT h_step_10953 hB hτ h_step_29079 h_step_29637 h_step_54300
  rw [hk] at h_step_46571
  obtain ⟨u1, aux_sym_8753, aux_sym_10939, u4, h_step_45198⟩ := aux_le_lem_8996 (H := (h : ℝ)) hT hP h_step_42301 aux_sym_8602 h_step_269 h_step_46571 h_step_35108 h_step_36029
  have h_step_43752 : Q ≤ Real.exp T := (Real.log_le_iff_le_exp h_step_17208).1 h_step_7959
  have h_step_23455 : (0 : ℝ) < h_step_4302 := by linarith
  have h_step_54353 : (0 : ℝ) < aux_sym_687 * (h : ℝ) ^ 2 := by linarith
  refine ⟨aux_sym_687, h_step_4302, ?_⟩
  rw [hX]
  refine ⟨by exact_mod_cast h_step_42301, by exact_mod_cast h_step_49702, h_step_36029, ?_, u1, aux_sym_8407, aux_sym_8753, aux_sym_10939, aux_sym_5404, a2, h_step_45198.trans h_step_43752, aux_sym_6691,
    u4.trans (h_step_45198.trans h_step_43752), aux_sym_6438, aux_sym_9087, aux_sym_10046, (Real.log_le_log h_step_23455 h_step_45198).trans h_step_7959,
    (Real.log_le_log h_step_54353 (u4.trans h_step_45198)).trans h_step_7959⟩
  have := mul_pos hD0 h_step_35489
  linarith


end aux_sym_9833.AuxNs3631
