module

public import Proofs.ConvexMeasure.CombinatoricsGraphNs618CoreArithmeticNs2604

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section
open scoped NNReal BigOperators
namespace AnalyticZeroFree.CombinatoricsGraphNs556
open PlacedTensorLiouville CoreArithmeticNs3666 PlacedTensorLiouville.MatrixLinearNs370


theorem core_arithmetic_le_lem_466 {T β B τ h_step_hyp_13250 X : ℝ} {ch cS E : ℕ} (hT : 100 ≤ T) (h_le_hyp_2972 : 1 ≤ β) (hB : B = β * T)
    (hτ : β⁻¹ ≤ τ) (h_step_hyp_32994 : 1 ≤ h_step_hyp_13250) (hE : 41 * ch + 120 * cS + 1759 ≤ E) (h_poly_hyp_12 : h_step_hyp_13250 * B ^ E ≤ X) :
    h_step_hyp_13250 * (β * T ^ 3) ^ cS ≤ X ∧ h_step_hyp_13250 * B ^ ch ≤ X ∧
      4 * h_step_hyp_13250 ≤ (T ^ (4 * (3 * cS + 30) + 4))⁻¹ * X ∧ 10 * h_step_hyp_13250 ≤ min τ (T ^ (12 * cS + 130))⁻¹ * X := by
  have val_fld_2864 : (0:ℝ) < T := by linarith
  have val_fld_5822 : (1:ℝ) ≤ T := by linarith
  have h_lt_hyp_922 : (0:ℝ) < h_step_hyp_13250 := by linarith
  have h_step_hyp_44922 : T ≤ B := hB ▸ le_mul_of_one_le_left val_fld_2864.le h_le_hyp_2972
  have h_le_hyp_13302 : β ≤ B := hB ▸ le_mul_of_one_le_right (by linarith) val_fld_5822
  have hB1 : 1 ≤ B := by linarith
  have hB0 : 0 < B := by linarith
  have h_step_hyp_49982 : ∀ a b : ℕ, a ≤ b → B ^ a ≤ B ^ b := fun a b hab => pow_le_pow_right₀ hB1 hab
  have h_step_hyp_1482 : ∀ a : ℕ, T ^ a ≤ B ^ a := fun a => pow_le_pow_left₀ val_fld_2864.le h_step_hyp_44922 a
  have hm : ∀ a : ℕ, a ≤ E → h_step_hyp_13250 * B ^ a ≤ X := fun a ha =>
    le_trans (mul_le_mul_of_nonneg_left (h_step_hyp_49982 a E ha) h_lt_hyp_922.le) h_poly_hyp_12
  have h_step_hyp_61424 : 0 ≤ X := le_trans (by positivity) h_poly_hyp_12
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
    exact le_trans (mul_le_mul_of_nonneg_left h4 h_lt_hyp_922.le) (hm _ (by omega))
  · rw [inv_mul_eq_div, le_div_iff₀ (by positivity)]
    have h5 : 4 * T ^ (4 * (3 * cS + 30) + 4) ≤ B ^ (4 * (3 * cS + 30) + 4 + 1) := by
      calc 4 * T ^ (4 * (3 * cS + 30) + 4) ≤ B * B ^ (4 * (3 * cS + 30) + 4) :=
            mul_le_mul (by linarith) (h_step_hyp_1482 _) (by positivity) hB0.le
        _ = B ^ (4 * (3 * cS + 30) + 4 + 1) := (pow_succ' B _).symm
    calc 4 * h_step_hyp_13250 * T ^ (4 * (3 * cS + 30) + 4) = h_step_hyp_13250 * (4 * T ^ (4 * (3 * cS + 30) + 4)) := by ring
      _ ≤ h_step_hyp_13250 * B ^ (4 * (3 * cS + 30) + 4 + 1) := mul_le_mul_of_nonneg_left h5 h_lt_hyp_922.le
      _ ≤ X := hm _ (by omega)
  · have artin_galois_exists_of_submodule_matrix_lem : (B ^ (12 * cS + 130))⁻¹ ≤ min τ (T ^ (12 * cS + 130))⁻¹ := by
      apply le_min
      · refine le_trans ?_ hτ
        apply inv_anti₀ (by linarith)
        exact le_trans h_le_hyp_13302 (by simpa using h_step_hyp_49982 1 (12 * cS + 130) (by omega))
      · exact inv_anti₀ (by positivity) (h_step_hyp_1482 _)
    refine le_trans ?_ (mul_le_mul_of_nonneg_right artin_galois_exists_of_submodule_matrix_lem h_step_hyp_61424)
    rw [inv_mul_eq_div, le_div_iff₀ (by positivity)]
    have h5 : 10 * B ^ (12 * cS + 130) ≤ B ^ (12 * cS + 130 + 1) := by
      calc 10 * B ^ (12 * cS + 130) ≤ B * B ^ (12 * cS + 130) :=
            mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = B ^ (12 * cS + 130 + 1) := (pow_succ' B _).symm
    calc 10 * h_step_hyp_13250 * B ^ (12 * cS + 130) = h_step_hyp_13250 * (10 * B ^ (12 * cS + 130)) := by ring
      _ ≤ h_step_hyp_13250 * B ^ (12 * cS + 130 + 1) := mul_le_mul_of_nonneg_left h5 h_lt_hyp_922.le
      _ ≤ X := hm _ (by omega)

theorem core_arithmetic_le_lem_5710 {T P Q D U H : ℝ} {cS : ℕ} (hT : 100 ≤ T) (hP : P ≤ T)
    (hD1 : 1 ≤ D) (h_ne_zero_hyp_280 : 0 ≤ H) (hH : H ≤ 2 * T ^ 40)
    (h_step_hyp_52604 : D * T ^ (12 * cS + 262) ≤ 2 * Q) (h_step_hyp_39754 : Q ≤ 2 * U * T ^ 40) (h_step_hyp_40784 : U * T ^ 40 ≤ Q) :
    P * H * D * T ^ 41 ≤ Q ∧ D * H ^ 2 * (T ^ 3) ^ cS ≤ U ∧
      4 * P * (D * H ^ 2) ≤ (T ^ (4 * (3 * cS + 30) + 4))⁻¹ * U ∧ D * H ^ 2 ≤ U ∧ U ≤ Q := by
  have val_fld_2864 : (0:ℝ) < T := by linarith
  have val_fld_5822 : (1:ℝ) ≤ T := by linarith
  have hD0 : (0:ℝ) ≤ D := by linarith
  have deriv_coeff_nat_deg_le_lem_6 : ∀ a b : ℕ, a ≤ b → T ^ a ≤ T ^ b := fun a b hab => pow_le_pow_right₀ val_fld_5822 hab
  have h_lt_hyp_1052 : (0:ℝ) < T ^ 40 := pow_pos val_fld_2864 _
  have hsq : H ^ 2 ≤ 4 * T ^ 80 := by
    have e : 4 * T ^ 80 = (2 * T ^ 40) ^ 2 := by rw [mul_pow, ← pow_mul]; norm_num
    rw [e]; exact pow_le_pow_left₀ h_ne_zero_hyp_280 hH 2
  have h_eq_hyp_322 : D * T ^ (12 * cS + 222) ≤ 4 * U := by
    have h1 : D * T ^ (12 * cS + 262) ≤ 4 * U * T ^ 40 := by linarith
    have hsplit : T ^ (12 * cS + 262) = T ^ (12 * cS + 222) * T ^ 40 := by
      rw [← pow_add]
    rw [hsplit, ← mul_assoc] at h1
    exact le_of_mul_le_mul_right h1 h_lt_hyp_1052
  have h_le_hyp_6554 : 0 ≤ U := by
    have : 0 ≤ D * T ^ (12 * cS + 222) := by positivity
    linarith
  have h_le_hyp_15030 : U ≤ Q := by
    have : U * 1 ≤ U * T ^ 40 := mul_le_mul_of_nonneg_left (one_le_pow₀ val_fld_5822) h_le_hyp_6554
    linarith
  have ha : P * H * D * T ^ 41 ≤ Q := by
    have h1 : P * H ≤ T * (2 * T ^ 40) := mul_le_mul hP hH h_ne_zero_hyp_280 val_fld_2864.le
    have h2 : P * H * D * T ^ 41 ≤ T * (2 * T ^ 40) * D * T ^ 41 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 hD0) (by positivity)
    have h3 : 4 * T ^ 82 ≤ T ^ (12 * cS + 262) := by
      have e : T ^ (12 * cS + 262) = T ^ 82 * T ^ (12 * cS + 180) := by rw [← pow_add]; exact congrArg _ (by omega)
      rw [e]
      have : (4:ℝ) ≤ T ^ (12 * cS + 180) := le_trans (by linarith : (4:ℝ) ≤ T) (by simpa using deriv_coeff_nat_deg_le_lem_6 1 (12 * cS + 180) (by omega))
      have := mul_le_mul_of_nonneg_left this (pow_pos val_fld_2864 82).le
      linarith
    have h4 : D * (4 * T ^ 82) ≤ D * T ^ (12 * cS + 262) := mul_le_mul_of_nonneg_left h3 hD0
    have e : T * (2 * T ^ 40) * D * T ^ 41 = 2 * (D * T ^ 82) := by ring
    linarith
  have hb : D * H ^ 2 * (T ^ 3) ^ cS ≤ U := by
    rw [← pow_mul]
    have h1 : D * H ^ 2 * T ^ (3 * cS) ≤ D * (4 * T ^ 80) * T ^ (3 * cS) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsq hD0) (by positivity)
    have h_norm_lt_hyp_22 : 16 * T ^ (80 + 3 * cS) ≤ T ^ (12 * cS + 222) := by
      have e : T ^ (12 * cS + 222) = T ^ (80 + 3 * cS) * T ^ (9 * cS + 142) := by rw [← pow_add]; exact congrArg _ (by omega)
      rw [e]
      have : (16:ℝ) ≤ T ^ (9 * cS + 142) := le_trans (by linarith : (16:ℝ) ≤ T) (by simpa using deriv_coeff_nat_deg_le_lem_6 1 (9 * cS + 142) (by omega))
      have := mul_le_mul_of_nonneg_left this (pow_pos val_fld_2864 (80 + 3 * cS)).le
      linarith
    have h2 : D * (16 * T ^ (80 + 3 * cS)) ≤ D * T ^ (12 * cS + 222) := mul_le_mul_of_nonneg_left h_norm_lt_hyp_22 hD0
    have e : D * (4 * T ^ 80) * T ^ (3 * cS) = 4 * (D * T ^ (80 + 3 * cS)) := by rw [pow_add]; ring
    have e2 : D * (16 * T ^ (80 + 3 * cS)) = 16 * (D * T ^ (80 + 3 * cS)) := by ring
    linarith
  have hc : 4 * P * (D * H ^ 2) ≤ (T ^ (4 * (3 * cS + 30) + 4))⁻¹ * U := by
    rw [inv_mul_eq_div, le_div_iff₀ (by positivity)]
    have h1 : 4 * P * (D * H ^ 2) ≤ 4 * T * (D * (4 * T ^ 80)) :=
      mul_le_mul (by linarith) (mul_le_mul_of_nonneg_left hsq hD0) (by positivity) (by positivity)
    have h2 := mul_le_mul_of_nonneg_right h1 (pow_pos val_fld_2864 (4 * (3 * cS + 30) + 4)).le
    have h_le_hyp_118 : 64 * T ^ (12 * cS + 205) ≤ T ^ (12 * cS + 222) := by
      have e : T ^ (12 * cS + 222) = T ^ (12 * cS + 205) * T ^ 17 := by rw [← pow_add]
      rw [e]
      have : (64:ℝ) ≤ T ^ 17 := le_trans (by linarith : (64:ℝ) ≤ T) (by simpa using deriv_coeff_nat_deg_le_lem_6 1 17 (by omega))
      have := mul_le_mul_of_nonneg_left this (pow_pos val_fld_2864 (12 * cS + 205)).le
      linarith
    have h3 : D * (64 * T ^ (12 * cS + 205)) ≤ D * T ^ (12 * cS + 222) := mul_le_mul_of_nonneg_left h_le_hyp_118 hD0
    have e : 4 * T * (D * (4 * T ^ 80)) * T ^ (4 * (3 * cS + 30) + 4) = 16 * (D * T ^ (12 * cS + 205)) := by
      rw [show 4 * (3 * cS + 30) + 4 = 12 * cS + 124 by ring, show 12 * cS + 205 = 12 * cS + 124 + 81 by ring]; ring
    have e2 : D * (64 * T ^ (12 * cS + 205)) = 64 * (D * T ^ (12 * cS + 205)) := by ring
    linarith
  have hd : D * H ^ 2 ≤ U := by
    have : D * H ^ 2 * 1 ≤ D * H ^ 2 * (T ^ 3) ^ cS :=
      mul_le_mul_of_nonneg_left (one_le_pow₀ (one_le_pow₀ val_fld_5822)) (by positivity)
    linarith
  exact ⟨ha, hb, hc, hd, h_le_hyp_15030⟩

theorem core_arithmetic_le_of_log_lem_4 {T β h_step_hyp_13250 τ P : ℝ} {ch cS q h : ℕ} (hT : 100 ≤ T)
    (hβ : T ^ (20 * (2 * ch + 3 * cS + 40) + 60 * cS + (12 * cS + 262) + ch + 1000) ≤ β) (h_step_hyp_32994 : 1 ≤ h_step_hyp_13250)
    (hq : h_step_hyp_13250 * (β * T) ^ (20 * (2 * ch + 3 * cS + 40) + 60 * cS + (12 * cS + 262) + ch + 1000) ≤ q)
    (h_log_hyp_70 : Real.log q ≤ T) (h_le_hyp_2528 : 1 ≤ P) (hP : P ≤ T) (hτ : β⁻¹ ≤ τ)
    (h_step_hyp_26740 : T ^ 40 ≤ h) (h_log_height_hyp : (h : ℝ) ≤ 2 * T ^ 40) :
    ∃ polyDef_4 h_mem_hyp_376 : ℕ, 1 ≤ polyDef_4 ∧ 1 ≤ h_mem_hyp_376 ∧ (h_mem_hyp_376 : ℝ) * T ^ 40 ≤ q ∧ (q : ℝ) ≤ 2 * polyDef_4 * T ^ (12 * cS + 262) ∧
      P * h * polyDef_4 * T ^ 41 ≤ q ∧
      h_step_hyp_13250 * (β * T ^ 3) ^ cS ≤ ((polyDef_4 * h ^ 2 : ℕ) : ℝ) ∧ ((polyDef_4 * h ^ 2 : ℕ) : ℝ) * (T ^ 3) ^ cS ≤ h_mem_hyp_376 ∧
      4 * P * ((polyDef_4 * h ^ 2 : ℕ) : ℝ) ≤ (T ^ (4 * (3 * cS + 30) + 4))⁻¹ * h_mem_hyp_376 ∧
      4 * h_step_hyp_13250 ≤ (T ^ (4 * (3 * cS + 30) + 4))⁻¹ * ((polyDef_4 * h ^ 2 : ℕ) : ℝ) ∧
      h_step_hyp_13250 * (β * T) ^ ch ≤ (h_mem_hyp_376 : ℝ) ∧ (h_mem_hyp_376 : ℝ) ≤ Real.exp T ∧
      h_step_hyp_13250 * (β * T) ^ ch ≤ ((polyDef_4 * h ^ 2 : ℕ) : ℝ) ∧ ((polyDef_4 * h ^ 2 : ℕ) : ℝ) ≤ Real.exp T ∧
      10 * h_step_hyp_13250 ≤ min τ (T ^ (12 * cS + 130))⁻¹ * h_mem_hyp_376 ∧
      10 * h_step_hyp_13250 ≤ min τ (T ^ (12 * cS + 130))⁻¹ * ((polyDef_4 * h ^ 2 : ℕ) : ℝ) ∧
      10 * h_step_hyp_13250 ≤ min τ (T ^ (12 * cS + 130))⁻¹ * q ∧
      Real.log h_mem_hyp_376 ≤ T ∧ Real.log ((polyDef_4 * h ^ 2 : ℕ) : ℝ) ≤ T := by
  have val_fld_2864 : (0:ℝ) < T := by linarith
  have val_fld_5822 : (1:ℝ) ≤ T := by linarith
  have h_lt_hyp_922 : (0:ℝ) < h_step_hyp_13250 := by linarith
  have hC : 20 * (2 * ch + 3 * cS + 40) + 60 * cS + (12 * cS + 262) + ch + 1000 =
      (12 * cS + 262) + 41 + (41 * ch + 120 * cS + 1759) := by omega
  rw [hC] at hβ hq
  set k := 12 * cS + 262 with hk
  set E := 41 * ch + 120 * cS + 1759 with hE
  clear_value k E
  have h_le_hyp_2972 : 1 ≤ β := le_trans (one_le_pow₀ val_fld_5822) hβ
  clear hβ
  have h_step_hyp_44922 : T ≤ β * T := le_mul_of_one_le_left val_fld_2864.le h_le_hyp_2972
  have h_le_hyp_13302 : β ≤ β * T := le_mul_of_one_le_right (by linarith) val_fld_5822
  set B := β * T with hB
  clear_value B
  have hB1 : 1 ≤ B := by linarith
  have hB0 : 0 < B := by linarith
  have h_le_hyp_5546 : 100 ≤ B := by linarith
  have h_step_hyp_35208 : 1 ≤ B ^ E := one_le_pow₀ hB1
  have h_mem_hyp_2734 : 0 < T ^ k := pow_pos val_fld_2864 _
  have h_lt_hyp_1052 : 0 < T ^ 40 := pow_pos val_fld_2864 _
  set Q : ℝ := (q : ℝ) with hQ
  clear_value Q
  have h_le_hyp_2238 : h_step_hyp_13250 * T ^ k * T ^ 41 * B ^ E ≤ Q := by
    calc h_step_hyp_13250 * T ^ k * T ^ 41 * B ^ E ≤ h_step_hyp_13250 * B ^ k * B ^ 41 * B ^ E := by gcongr
      _ = h_step_hyp_13250 * B ^ (k + 41 + E) := by rw [pow_add, pow_add]; ring
      _ ≤ Q := hq
  clear hq
  have h_coeff_mem_hyp_6 : T ^ k * T ^ 41 ≤ Q := by
    have : T ^ k * T ^ 41 ≤ h_step_hyp_13250 * T ^ k * T ^ 41 * B ^ E := by
      have h1 : (1:ℝ) ≤ h_step_hyp_13250 * B ^ E := by nlinarith
      nlinarith [mul_pos h_mem_hyp_2734 (pow_pos val_fld_2864 41)]
    linarith
  have h_eq_hyp_2530 : (1:ℝ) ≤ T ^ 41 := one_le_pow₀ val_fld_5822
  have h_ne_zero_hyp_604 : 0 < Q := by nlinarith [mul_pos h_mem_hyp_2734 (pow_pos val_fld_2864 41)]
  set polyDef_4 := ⌈Q / T ^ k⌉₊ with h_eq_hyp_594
  set h_mem_hyp_376 := ⌊Q / T ^ 40⌋₊ with h_le_hyp_1918
  have h_le_hyp_6546 : 1 ≤ Q / T ^ k := by rw [le_div_iff₀ h_mem_hyp_2734]; nlinarith
  have hD1 : Q / T ^ k ≤ polyDef_4 := Nat.le_ceil _
  have val_fld_5152 : (polyDef_4 : ℝ) < Q / T ^ k + 1 := Nat.ceil_lt_add_one (by positivity)
  have h_eq_hyp_8248 : Q ≤ polyDef_4 * T ^ k := by rw [div_le_iff₀ h_mem_hyp_2734] at hD1; linarith
  have h_step_hyp_52604 : (polyDef_4 : ℝ) * T ^ k ≤ 2 * Q := by
    have : (polyDef_4 : ℝ) ≤ 2 * (Q / T ^ k) := by linarith
    calc (polyDef_4 : ℝ) * T ^ k ≤ 2 * (Q / T ^ k) * T ^ k := by gcongr
      _ = 2 * Q := by field_simp
  have h_le_hyp_10032 : T ^ 40 * T ^ 2 ≤ T ^ k * T ^ 41 := by
    rw [← pow_add, ← pow_add]; exact pow_le_pow_right₀ val_fld_5822 (by omega)
  have h_le_hyp_15292 : 2 ≤ Q / T ^ 40 := by
    rw [le_div_iff₀ h_lt_hyp_1052]
    have : 2 * T ^ 40 ≤ T ^ 40 * T ^ 2 := by nlinarith [one_le_pow₀ (n := 2) val_fld_5822]
    linarith
  have val_fld_4958 : (h_mem_hyp_376 : ℝ) ≤ Q / T ^ 40 := Nat.floor_le (by positivity)
  have polynomial_rings_le_lem_644 : Q / T ^ 40 < h_mem_hyp_376 + 1 := Nat.lt_floor_add_one _
  have h_step_hyp_40784 : (h_mem_hyp_376 : ℝ) * T ^ 40 ≤ Q := by rw [le_div_iff₀ h_lt_hyp_1052] at val_fld_4958; linarith
  have h_step_hyp_39754 : Q ≤ 2 * h_mem_hyp_376 * T ^ 40 := by
    have : Q / T ^ 40 ≤ 2 * h_mem_hyp_376 := by linarith
    rw [div_le_iff₀ h_lt_hyp_1052] at this; linarith
  have h_le_hyp_11776 : (1 : ℝ) ≤ polyDef_4 := by linarith
  have h_le_hyp_13724 : (1 : ℝ) ≤ h_mem_hyp_376 := by linarith
  have hD0 : (0:ℝ) < polyDef_4 := by linarith
  have infPlaceFinPlaceDiscrDef : (0 : ℝ) ≤ h := by positivity
  have h_le_hyp_3066 : (1 : ℝ) ≤ T ^ 80 := one_le_pow₀ val_fld_5822
  have h_step_hyp_57098 : T ^ 80 ≤ (h : ℝ) ^ 2 := by
    have e : T ^ 80 = (T ^ 40) ^ 2 := by rw [← pow_mul]
    rw [e]; exact pow_le_pow_left₀ h_lt_hyp_1052.le h_step_hyp_26740 2
  have h_le_hyp_3202 : (polyDef_4 : ℝ) ≤ polyDef_4 * (h : ℝ) ^ 2 := by
    have := mul_le_mul_of_nonneg_left (le_trans h_le_hyp_3066 h_step_hyp_57098) hD0.le; linarith
  have h_step_hyp_56102 : 0 ≤ h_step_hyp_13250 * B ^ E := by positivity
  have h_sum_hyp_112 : h_step_hyp_13250 * B ^ E ≤ polyDef_4 := by
    have h0 : h_step_hyp_13250 * B ^ E ≤ h_step_hyp_13250 * B ^ E * T ^ 41 := by
      have := mul_le_mul_of_nonneg_left h_eq_hyp_2530 h_step_hyp_56102; linarith
    have h1 : h_step_hyp_13250 * B ^ E * T ^ 41 * T ^ k ≤ polyDef_4 * T ^ k := by
      have e : h_step_hyp_13250 * B ^ E * T ^ 41 * T ^ k = h_step_hyp_13250 * T ^ k * T ^ 41 * B ^ E := by ring
      linarith
    have h2 := le_of_mul_le_mul_right h1 h_mem_hyp_2734
    linarith
  have val_fld_6406 : (2 : ℝ) * T ^ 40 ≤ T ^ k * T ^ 41 := by
    have : (2 : ℝ) ≤ T ^ 2 := le_trans (by linarith : (2:ℝ) ≤ T) (by simpa using pow_le_pow_right₀ val_fld_5822 (show 1 ≤ 2 by omega))
    have := mul_le_mul_of_nonneg_left this h_lt_hyp_1052.le
    linarith
  have h_step_hyp_7812 : h_step_hyp_13250 * B ^ E ≤ h_mem_hyp_376 := by
    have h1 : h_step_hyp_13250 * B ^ E * (2 * T ^ 40) ≤ h_step_hyp_13250 * B ^ E * (T ^ k * T ^ 41) := mul_le_mul_of_nonneg_left val_fld_6406 h_step_hyp_56102
    have h2 : h_step_hyp_13250 * B ^ E * (2 * T ^ 40) ≤ h_mem_hyp_376 * (2 * T ^ 40) := by
      have e : h_step_hyp_13250 * B ^ E * (T ^ k * T ^ 41) = h_step_hyp_13250 * T ^ k * T ^ 41 * B ^ E := by ring
      have e2 : (h_mem_hyp_376 : ℝ) * (2 * T ^ 40) = 2 * h_mem_hyp_376 * T ^ 40 := by ring
      linarith
    exact le_of_mul_le_mul_right h2 (by positivity)
  have h_step_hyp_61370 : h_step_hyp_13250 * B ^ E ≤ Q := by
    have h1 : (1 : ℝ) ≤ T ^ k * T ^ 41 := le_trans (by linarith [one_le_pow₀ (n := 40) val_fld_5822] : (1:ℝ) ≤ 2 * T ^ 40) val_fld_6406
    have := mul_le_mul_of_nonneg_left h1 h_step_hyp_56102
    have e : h_step_hyp_13250 * B ^ E * (T ^ k * T ^ 41) = h_step_hyp_13250 * T ^ k * T ^ 41 * B ^ E := by ring
    linarith
  have hX : ((polyDef_4 * h ^ 2 : ℕ) : ℝ) = polyDef_4 * (h : ℝ) ^ 2 := by push_cast; ring
  have h_le_hyp_8260 : 41 * ch + 120 * cS + 1759 ≤ E := le_of_eq hE.symm
  obtain ⟨a1, a2, a3, polynomial_rings_le_lem_1128⟩ := core_arithmetic_le_lem_466 hT h_le_hyp_2972 hB hτ h_step_hyp_32994 h_le_hyp_8260 h_step_hyp_7812
  obtain ⟨mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, polynomial_rings_eq_lem_3516, polynomial_rings_exists_lem_690⟩ := core_arithmetic_le_lem_466 hT h_le_hyp_2972 hB hτ h_step_hyp_32994 h_le_hyp_8260 (le_trans h_sum_hyp_112 h_le_hyp_3202)
  obtain ⟨-, -, -, combinatoricsGraphDef_634⟩ := core_arithmetic_le_lem_466 hT h_le_hyp_2972 hB hτ h_step_hyp_32994 h_le_hyp_8260 h_step_hyp_61370
  rw [hk] at h_step_hyp_52604
  obtain ⟨u1, core_arithmetic_eq_lem_20322, wittMvpolyPolyDef_84, u4, h_lt_hyp_1872⟩ := core_arithmetic_le_lem_5710 (H := (h : ℝ)) hT hP h_le_hyp_11776 infPlaceFinPlaceDiscrDef h_log_height_hyp h_step_hyp_52604 h_step_hyp_39754 h_step_hyp_40784
  have h_step_hyp_49418 : Q ≤ Real.exp T := (Real.log_le_iff_le_exp h_ne_zero_hyp_604).1 h_log_hyp_70
  have h_le_hyp_6554 : (0 : ℝ) < h_mem_hyp_376 := by linarith
  have h_step_hyp_61424 : (0 : ℝ) < polyDef_4 * (h : ℝ) ^ 2 := by linarith
  refine ⟨polyDef_4, h_mem_hyp_376, ?_⟩
  rw [hX]
  refine ⟨by exact_mod_cast h_le_hyp_11776, by exact_mod_cast h_le_hyp_13724, h_step_hyp_40784, ?_, u1, mvpoly_poly_eq_lem_1986, core_arithmetic_eq_lem_20322, wittMvpolyPolyDef_84, polynomial_rings_eq_lem_3516, a2, h_lt_hyp_1872.trans h_step_hyp_49418, polynomial_rings_eq_lem_4406,
    u4.trans (h_lt_hyp_1872.trans h_step_hyp_49418), polynomial_rings_le_lem_1128, polynomial_rings_exists_lem_690, combinatoricsGraphDef_634, (Real.log_le_log h_le_hyp_6554 h_lt_hyp_1872).trans h_log_hyp_70,
    (Real.log_le_log h_step_hyp_61424 (u4.trans h_lt_hyp_1872)).trans h_log_hyp_70⟩
  have := mul_pos hD0 h_mem_hyp_2734
  linarith


end AnalyticZeroFree.CombinatoricsGraphNs556
