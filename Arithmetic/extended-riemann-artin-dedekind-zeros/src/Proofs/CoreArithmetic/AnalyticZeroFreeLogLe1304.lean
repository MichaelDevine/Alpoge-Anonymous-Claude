module

public import Mathlib

@[expose] public section

noncomputable section
namespace AnalyticZeroFree

theorem log_le_lem_1304 {T β CoreArithmeticNs3504 R : ℝ} (hT : 100 ≤ T) (hβ : 1 ≤ β) (hN1 : 1 ≤ CoreArithmeticNs3504) (h_step_hyp_44056 : CoreArithmeticNs3504 ≤ T) (hR : 1 ≤ R) :
    CoreArithmeticNs3504 * (β * R) + 2000 * CoreArithmeticNs3504 * (CoreArithmeticNs3504 * (R + 2)) * Real.log (2 * (CoreArithmeticNs3504 * (R + 2)) / (T ^ 200)⁻¹) ≤
      β * (36001 * T ^ 203 * R ^ 2) := by
  have val_fld_2864 : 0 < T := by linarith
  have hS : 0 < T ^ 200 := pow_pos val_fld_2864 200
  have hA : CoreArithmeticNs3504 * (R + 2) ≤ 3 * T * R := by nlinarith
  have h_ne_zero_hyp_1368 : 0 < CoreArithmeticNs3504 * (R + 2) := by positivity
  have h_log_le_hyp_998 : 0 ≤ Real.log (2 * (CoreArithmeticNs3504 * (R + 2)) / (T ^ 200)⁻¹) := by
    rw [div_inv_eq_mul]
    apply Real.log_nonneg
    have : 1 ≤ T ^ 200 := one_le_pow₀ (by linarith)
    nlinarith
  have diff_on_diff_exists_lem_8 : Real.log (2 * (CoreArithmeticNs3504 * (R + 2)) / (T ^ 200)⁻¹) ≤ 6 * T ^ 201 * R := by
    rw [div_inv_eq_mul]
    refine (Real.log_le_self (by positivity)).trans ?_
    have h1 : T ^ 201 = T * T ^ 200 := by ring
    rw [h1]
    have := mul_le_mul_of_nonneg_right hA hS.le
    nlinarith
  have h2 : 2000 * CoreArithmeticNs3504 * (CoreArithmeticNs3504 * (R + 2)) * Real.log (2 * (CoreArithmeticNs3504 * (R + 2)) / (T ^ 200)⁻¹) ≤
      2000 * T * (3 * T * R) * (6 * T ^ 201 * R) := by
    have h_mem_hyp_2742 : 2000 * CoreArithmeticNs3504 * (CoreArithmeticNs3504 * (R + 2)) ≤ 2000 * T * (3 * T * R) := by
      have := mul_le_mul h_step_hyp_44056 hA h_ne_zero_hyp_1368.le (by linarith)
      nlinarith
    exact mul_le_mul h_mem_hyp_2742 diff_on_diff_exists_lem_8 h_log_le_hyp_998 (by positivity)
  have h3 : CoreArithmeticNs3504 * (β * R) ≤ T * (β * R) := mul_le_mul_of_nonneg_right h_step_hyp_44056 (by positivity)
  have h4 : T * (β * R) ≤ β * (T ^ 203 * R ^ 2) := by
    have h_step_hyp_26376 : T ≤ T ^ 203 := by
      calc T = T ^ 1 := (pow_one T).symm
        _ ≤ T ^ 203 := pow_le_pow_right₀ (by linarith) (by norm_num)
    have h_eq_hyp_1778 : R ≤ R ^ 2 := by nlinarith
    have := mul_le_mul h_step_hyp_26376 h_eq_hyp_1778 (by linarith) (by positivity)
    nlinarith
  have h5 : 2000 * T * (3 * T * R) * (6 * T ^ 201 * R) ≤ β * (36000 * T ^ 203 * R ^ 2) := by
    have e : 2000 * T * (3 * T * R) * (6 * T ^ 201 * R) = 36000 * T ^ 203 * R ^ 2 := by ring
    rw [e]
    have : 0 ≤ 36000 * T ^ 203 * R ^ 2 := by positivity
    nlinarith
  nlinarith

theorem core_arithmetic_le_of_sum_lem_34 {T β CoreArithmeticNs3504 R Λ : ℝ} (hT : 100 ≤ T) (hβ : 1 ≤ β) (hN1 : 1 ≤ CoreArithmeticNs3504) (h_step_hyp_44056 : CoreArithmeticNs3504 ≤ T) (hR : 1 ≤ R)
    (hΛ : β * T ^ 810 * R ^ 3 ≤ Λ) :
    8 * (CoreArithmeticNs3504 * (R + 2)) * CoreArithmeticNs3504 ^ 3 * (CoreArithmeticNs3504 * (β * R) + 2000 * CoreArithmeticNs3504 * (CoreArithmeticNs3504 * (R + 2)) *
      Real.log (2 * (CoreArithmeticNs3504 * (R + 2)) / (T ^ 200)⁻¹)) / ((T ^ 200)⁻¹) ^ 3 ≤ Λ := by
  have val_fld_2864 : 0 < T := by linarith
  have hA : CoreArithmeticNs3504 * (R + 2) ≤ 3 * T * R := by nlinarith
  have core_arithmetic_prop_lem_2620 := log_le_lem_1304 hT hβ hN1 h_step_hyp_44056 hR
  have prop_fld_854 : CoreArithmeticNs3504 ^ 3 ≤ T ^ 3 := pow_le_pow_left₀ (by linarith) h_step_hyp_44056 3
  rw [div_eq_mul_inv, inv_pow, inv_inv]
  have h_eq_zero_hyp_18 : 0 ≤ CoreArithmeticNs3504 * (β * R) + 2000 * CoreArithmeticNs3504 * (CoreArithmeticNs3504 * (R + 2)) *
      Real.log (2 * (CoreArithmeticNs3504 * (R + 2)) / (T ^ 200)⁻¹) := by
    have : 0 ≤ Real.log (2 * (CoreArithmeticNs3504 * (R + 2)) / (T ^ 200)⁻¹) := by
      rw [div_inv_eq_mul]
      apply Real.log_nonneg
      have : 1 ≤ T ^ 200 := one_le_pow₀ (by linarith)
      have h1 : 1 ≤ CoreArithmeticNs3504 * (R + 2) := by nlinarith
      nlinarith
    positivity
  have step : 8 * (CoreArithmeticNs3504 * (R + 2)) * CoreArithmeticNs3504 ^ 3 * (CoreArithmeticNs3504 * (β * R) + 2000 * CoreArithmeticNs3504 * (CoreArithmeticNs3504 * (R + 2)) *
      Real.log (2 * (CoreArithmeticNs3504 * (R + 2)) / (T ^ 200)⁻¹)) * (T ^ 200) ^ 3 ≤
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

theorem core_arithmetic_eq_lem_11264 {T : ℝ} (hT : 0 < T) : (T ^ 190)⁻¹ = T ^ 10 * (T ^ 200)⁻¹ := by
  have : T ^ 200 = T ^ 190 * T ^ 10 := by ring
  rw [this, mul_inv]
  field_simp

theorem combinatorics_graph_le_lem_316 {T : ℝ} (hT : 100 ≤ T) {k : ℕ} (hk : 3 ≤ k) : (864024 : ℝ) ≤ T ^ k := by
  have h3 := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 100) hT 3
  have hk' : T ^ 3 ≤ T ^ k := pow_le_pow_right₀ (by linarith) hk
  norm_num at h3
  linarith

theorem core_arithmetic_le_lem_6046 {T CoreArithmeticNs3504 : ℝ} (hT : 100 ≤ T) (h_step_hyp_44056 : CoreArithmeticNs3504 ≤ T) :
    CoreArithmeticNs3504 * (T ^ 200)⁻¹ + (T ^ 200)⁻¹ ≤ (T ^ 190)⁻¹ ∧ (T ^ 190)⁻¹ < 1 := by
  have val_fld_2864 : 0 < T := by linarith
  have hu : 0 < (T ^ 200)⁻¹ := by positivity
  have h_step_hyp_48100 := combinatorics_graph_le_lem_316 hT (k := 10) (by norm_num)
  rw [core_arithmetic_eq_lem_11264 val_fld_2864]
  refine ⟨?_, ?_⟩
  · have : CoreArithmeticNs3504 * (T ^ 200)⁻¹ ≤ T * (T ^ 200)⁻¹ := mul_le_mul_of_nonneg_right h_step_hyp_44056 hu.le
    have h1 : T + 1 ≤ T ^ 10 := by
      have h_eq_hyp_32 := combinatorics_graph_le_lem_316 hT (k := 9) (by norm_num)
      have e : T ^ 10 = T * T ^ 9 := by ring
      rw [e]
      nlinarith
    nlinarith
  · rw [← core_arithmetic_eq_lem_11264 val_fld_2864]
    apply inv_lt_one_of_one_lt₀
    have := combinatorics_graph_le_lem_316 hT (k := 190) (by norm_num)
    linarith

theorem core_arithmetic_le_lem_896 {T β MatrixLinearNs298 CoreArithmeticNs3504 : ℝ} (hT : 100 ≤ T) (val_fld_4070 : 0 ≤ CoreArithmeticNs3504) (h_step_hyp_44056 : CoreArithmeticNs3504 ≤ T) (hβ : T ^ 200 ≤ β)
    (h_measurable_hyp_14 : MatrixLinearNs298 ≤ β * T ^ 2) :
    41 * CoreArithmeticNs3504 * (T ^ 200)⁻¹ + (T ^ 200)⁻¹ ≤ 1 ∧
    4 * (MatrixLinearNs298 * (41 * CoreArithmeticNs3504 * (T ^ 200)⁻¹ + (T ^ 200)⁻¹)) + 2 * MatrixLinearNs298 / T ^ 200 + 4 +
      MatrixLinearNs298 * (41 * CoreArithmeticNs3504 * (T ^ 200)⁻¹ + (T ^ 200)⁻¹) ≤ β * (T ^ 190)⁻¹ := by
  have val_fld_2864 : 0 < T := by linarith
  have hS : 0 < T ^ 200 := pow_pos val_fld_2864 200
  have hu : 0 < (T ^ 200)⁻¹ := by positivity
  have h_step_hyp_39884 : (T ^ 200)⁻¹ * T ^ 200 = 1 := inv_mul_cancel₀ hS.ne'
  have h_ne_zero_hyp_1696 : 0 ≤ β := le_trans hS.le hβ
  have he : 41 * CoreArithmeticNs3504 * (T ^ 200)⁻¹ + (T ^ 200)⁻¹ ≤ 42 * T * (T ^ 200)⁻¹ := by
    have : CoreArithmeticNs3504 * (T ^ 200)⁻¹ ≤ T * (T ^ 200)⁻¹ := mul_le_mul_of_nonneg_right h_step_hyp_44056 hu.le
    nlinarith
  have he0 : 0 ≤ 41 * CoreArithmeticNs3504 * (T ^ 200)⁻¹ + (T ^ 200)⁻¹ := by positivity
  have h_step_hyp_48100 := combinatorics_graph_le_lem_316 hT (k := 10) (by norm_num)
  have val_fld_5644 : T ^ 3 * (T ^ 200)⁻¹ ≤ T ^ 10 * (T ^ 200)⁻¹ :=
    mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by linarith) (by norm_num)) hu.le
  refine ⟨?_, ?_⟩
  · have h1 : 42 * T ≤ T ^ 200 := by
      have : 42 * T ≤ T ^ 2 := by nlinarith
      have : T ^ 2 ≤ T ^ 200 := pow_le_pow_right₀ (by linarith) (by norm_num)
      linarith
    have := mul_le_mul_of_nonneg_right h1 hu.le
    rw [mul_inv_cancel₀ hS.ne'] at this
    linarith
  · rw [core_arithmetic_eq_lem_11264 val_fld_2864, div_eq_mul_inv]
    have hA1 : MatrixLinearNs298 * (41 * CoreArithmeticNs3504 * (T ^ 200)⁻¹ + (T ^ 200)⁻¹) ≤ β * T ^ 2 * (42 * T * (T ^ 200)⁻¹) :=
      mul_le_mul h_measurable_hyp_14 he he0 (by positivity)
    have hA2 : 2 * MatrixLinearNs298 * (T ^ 200)⁻¹ ≤ 2 * (β * T ^ 2) * (T ^ 200)⁻¹ := by gcongr
    have val_fld_2980 : (4 : ℝ) ≤ 4 * β * (T ^ 200)⁻¹ := by
      have := mul_le_mul_of_nonneg_right hβ hu.le
      rw [mul_inv_cancel₀ hS.ne'] at this
      linarith
    have matrix_linear_eq_of_mvpoly_poly_lem_444 : 210 * T ^ 3 + 2 * T ^ 2 + 4 ≤ T ^ 10 := by
      have h7 := combinatorics_graph_le_lem_316 hT (k := 7) (by norm_num)
      have e : T ^ 10 = T ^ 7 * T ^ 3 := by ring
      have h23 : T ^ 2 ≤ T ^ 3 := pow_le_pow_right₀ (by linarith) (by norm_num)
      have h13 : 1 ≤ T ^ 3 := one_le_pow₀ (by linarith)
      rw [e]
      nlinarith
    have hfin := mul_le_mul_of_nonneg_left matrix_linear_eq_of_mvpoly_poly_lem_444 (by positivity : 0 ≤ β * (T ^ 200)⁻¹)
    have e1 : β * T ^ 2 * (42 * T * (T ^ 200)⁻¹) = 42 * (β * (T ^ 200)⁻¹) * T ^ 3 := by ring
    rw [e1] at hA1
    nlinarith

theorem core_arithmetic_le_lem_6088 {T e τ : ℝ} {c : ℕ} (hT : 100 ≤ T) (hc : 1000 ≤ c) (he0 : 0 < e) (he : e ≤ (T ^ c)⁻¹)
    (hτ : τ ≤ (e / T) ^ 4) : τ ≤ (T ^ 1000)⁻¹ := by
  have val_fld_5822 : 1 ≤ T := by linarith
  have hc1 : (T ^ c)⁻¹ ≤ (T ^ 1000)⁻¹ :=
    inv_anti₀ (by positivity) (pow_le_pow_right₀ val_fld_5822 hc)
  have h1 : (T ^ 1000)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ val_fld_5822)
  have he1 : e ≤ 1 := by linarith
  have hd : e / T ≤ e := div_le_self he0.le val_fld_5822
  have h4 : (e / T) ^ 4 ≤ e ^ 4 := pow_le_pow_left₀ (by positivity) hd 4
  have h5 : e ^ 4 ≤ e := pow_le_of_le_one he0.le he1 (by norm_num)
  linarith

theorem core_arithmetic_le_lem_916 {T k AlgebraicNumbers ArtinGaloisNs2082 : ℝ} {c : ℕ} (hT : 100 ≤ T) (hc : 1000 ≤ c) (hk : k ≤ T ^ 61)
    (h_ne_zero_hyp_604 : 0 < AlgebraicNumbers) (h_le_hyp_4876 : AlgebraicNumbers * T ^ c ≤ ArtinGaloisNs2082) : (k + 2) * AlgebraicNumbers / ArtinGaloisNs2082 ≤ 3 * (T ^ 939)⁻¹ := by
  have val_fld_2864 : 0 < T := by linarith
  have val_fld_5822 : 1 ≤ T := by linarith
  have hc' : T ^ 1000 ≤ T ^ c := pow_le_pow_right₀ val_fld_5822 hc
  have val_fld_4070 : 0 < ArtinGaloisNs2082 := lt_of_lt_of_le (by positivity) h_le_hyp_4876
  rw [div_le_iff₀ val_fld_4070]
  have core_arithmetic_eq_lem_15176 : (T ^ 939)⁻¹ * T ^ 939 = 1 := inv_mul_cancel₀ (by positivity)
  have hN' : AlgebraicNumbers * (T ^ 939 * T ^ 61) ≤ ArtinGaloisNs2082 := by
    have : T ^ 1000 = T ^ 939 * T ^ 61 := by ring
    rw [← this]
    exact le_trans (mul_le_mul_of_nonneg_left hc' h_ne_zero_hyp_604.le) h_le_hyp_4876
  have abs_sum_le_lem_246 : 0 ≤ (T ^ 939)⁻¹ := by positivity
  have h1 := mul_le_mul_of_nonneg_left hN' abs_sum_le_lem_246
  have e : (T ^ 939)⁻¹ * (AlgebraicNumbers * (T ^ 939 * T ^ 61)) = AlgebraicNumbers * T ^ 61 := by
    calc (T ^ 939)⁻¹ * (AlgebraicNumbers * (T ^ 939 * T ^ 61)) = ((T ^ 939)⁻¹ * T ^ 939) * (AlgebraicNumbers * T ^ 61) := by ring
      _ = AlgebraicNumbers * T ^ 61 := by rw [core_arithmetic_eq_lem_15176, one_mul]
  rw [e] at h1
  have h2 : k + 2 ≤ 3 * T ^ 61 := by
    have : 1 ≤ T ^ 61 := one_le_pow₀ val_fld_5822
    linarith
  have := mul_le_mul_of_nonneg_right h2 h_ne_zero_hyp_604.le
  nlinarith

theorem core_arithmetic_le_lem_274 {T τ w : ℝ} (hT : 100 ≤ T) (h_le_hyp_8702 : 0 ≤ τ) (hτ : τ ≤ (T ^ 1000)⁻¹) (hw : w ≤ 3 * (T ^ 939)⁻¹) :
    τ / 4 + (τ / 4 + w) ≤ (T ^ (4 * 200 + 4))⁻¹ := by
  have val_fld_2864 : 0 < T := by linarith
  have val_fld_5822 : 1 ≤ T := by linarith
  have h1 : (T ^ 1000)⁻¹ ≤ (T ^ 939)⁻¹ := inv_anti₀ (by positivity) (pow_le_pow_right₀ val_fld_5822 (by norm_num))
  have h2 : 4 * (T ^ 939)⁻¹ ≤ (T ^ (4 * 200 + 4))⁻¹ := by
    rw [← div_eq_mul_inv, div_le_iff₀ (by positivity)]
    have e : T ^ 939 = T ^ 135 * T ^ (4 * 200 + 4) := by ring
    rw [e, mul_comm (T ^ 135), ← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]
    have := combinatorics_graph_le_lem_316 hT (k := 135) (by norm_num)
    linarith
  linarith

theorem core_arithmetic_le_lem_4184 {T MatrixLinearNs1132 h_step_hyp_13250 G AlgebraicNumbers ArtinGaloisNs2082 : ℝ} {c : ℕ} (hT : 100 ≤ T) (hc : 1000 ≤ c) (hP0 : 0 ≤ MatrixLinearNs1132)
    (h_step_hyp_49020 : MatrixLinearNs1132 ≤ h_step_hyp_13250) (hG : 1 ≤ G) (h_step_hyp_34450 : h_step_hyp_13250 * G ≤ AlgebraicNumbers) (h_le_hyp_4876 : AlgebraicNumbers * T ^ c ≤ ArtinGaloisNs2082) : MatrixLinearNs1132 / ArtinGaloisNs2082 ≤ (T ^ 1000)⁻¹ := by
  have val_fld_5822 : 1 ≤ T := by linarith
  have h_mem_hyp_2608 : 0 ≤ h_step_hyp_13250 := le_trans hP0 h_step_hyp_49020
  have hc' : T ^ 1000 ≤ T ^ c := pow_le_pow_right₀ val_fld_5822 hc
  have hS : 0 < T ^ 1000 := by positivity
  have hN : MatrixLinearNs1132 * T ^ 1000 ≤ ArtinGaloisNs2082 := by
    have a1 : MatrixLinearNs1132 * T ^ 1000 ≤ h_step_hyp_13250 * T ^ c := mul_le_mul h_step_hyp_49020 hc' hS.le h_mem_hyp_2608
    have a2 : h_step_hyp_13250 ≤ AlgebraicNumbers := le_trans (le_mul_of_one_le_right h_mem_hyp_2608 hG) h_step_hyp_34450
    have a3 : h_step_hyp_13250 * T ^ c ≤ AlgebraicNumbers * T ^ c := mul_le_mul_of_nonneg_right a2 (by positivity)
    linarith
  rcases hP0.lt_or_eq with hP | hP
  · have val_fld_4070 : 0 < ArtinGaloisNs2082 := lt_of_lt_of_le (by positivity) hN
    rw [div_le_iff₀ val_fld_4070, ← div_eq_inv_mul, le_div_iff₀ hS]
    linarith
  · rw [← hP, zero_div]
    positivity

theorem core_arithmetic_le_lem_1404 {T β Λ : ℝ} {cH : ℕ} (hT : 100 ≤ T) (hβ : 1 ≤ β) (hΛ : (β * T) ^ (3 * cH + 1000) ≤ Λ) :
    β * T ^ 810 * (T ^ cH) ^ 3 ≤ Λ := by
  have val_fld_5822 : 1 ≤ T := by linarith
  refine le_trans ?_ hΛ
  rw [mul_pow, ← pow_mul]
  have h1 : β ≤ β ^ (3 * cH + 1000) := by
    calc β = β ^ 1 := (pow_one β).symm
      _ ≤ β ^ (3 * cH + 1000) := pow_le_pow_right₀ hβ (by omega)
  have h2 : T ^ 810 * T ^ (cH * 3) ≤ T ^ (3 * cH + 1000) := by
    rw [← pow_add]
    exact pow_le_pow_right₀ val_fld_5822 (by omega)
  have : 0 ≤ T ^ 810 * T ^ (cH * 3) := by positivity
  calc β * T ^ 810 * T ^ (cH * 3) = β * (T ^ 810 * T ^ (cH * 3)) := by ring
    _ ≤ β ^ (3 * cH + 1000) * T ^ (3 * cH + 1000) := mul_le_mul h1 h2 this (by positivity)

theorem core_arithmetic_le_lem_992 {T β MatrixLinearNs298 : ℝ} {cH : ℕ} (hT : 100 ≤ T) (hβ : 1 ≤ β) (h_le_hyp_13260 : 0 ≤ MatrixLinearNs298) (h_measurable_hyp_14 : MatrixLinearNs298 ≤ β * T ^ 2) :
    MatrixLinearNs298 * (β * (36001 * T ^ 203 * (T ^ cH) ^ 2)) ≤ (β * T) ^ (3 * cH + 1000) := by
  have val_fld_5822 : 1 ≤ T := by linarith
  have h0 : 0 ≤ β * (36001 * T ^ 203 * (T ^ cH) ^ 2) := by positivity
  refine le_trans (mul_le_mul_of_nonneg_right h_measurable_hyp_14 h0) ?_
  rw [mul_pow, ← pow_mul]
  have h1 : β ^ 2 ≤ β ^ (3 * cH + 1000) := pow_le_pow_right₀ hβ (by omega)
  have h5 := combinatorics_graph_le_lem_316 hT (k := 5) (by norm_num)
  have h2 : 36001 * T ^ 205 * T ^ (cH * 2) ≤ T ^ (3 * cH + 1000) := by
    have e : T ^ (3 * cH + 1000) = T ^ 5 * T ^ 205 * T ^ (cH * 2) * T ^ (cH + 790) := by
      rw [← pow_add, ← pow_add, ← pow_add, show 5 + 205 + cH * 2 + (cH + 790) = 3 * cH + 1000 by omega]
    rw [e]
    have a : 1 ≤ T ^ (cH + 790) := one_le_pow₀ val_fld_5822
    have b : 0 ≤ T ^ 205 * T ^ (cH * 2) := by positivity
    have c2 : 36001 * (T ^ 205 * T ^ (cH * 2)) ≤ T ^ 5 * (T ^ 205 * T ^ (cH * 2)) :=
      mul_le_mul_of_nonneg_right (by linarith) b
    have matrix_linear_eq_lem_12938 : T ^ 5 * (T ^ 205 * T ^ (cH * 2)) ≤ T ^ 5 * (T ^ 205 * T ^ (cH * 2)) * T ^ (cH + 790) :=
      le_mul_of_one_le_right (by positivity) a
    calc 36001 * T ^ 205 * T ^ (cH * 2) = 36001 * (T ^ 205 * T ^ (cH * 2)) := by ring
      _ ≤ _ := c2.trans matrix_linear_eq_lem_12938
      _ = T ^ 5 * T ^ 205 * T ^ (cH * 2) * T ^ (cH + 790) := by ring
  have e2 : β * T ^ 2 * (β * (36001 * T ^ 203 * T ^ (cH * 2))) = β ^ 2 * (36001 * T ^ 205 * T ^ (cH * 2)) := by
    ring
  rw [e2]
  exact mul_le_mul h1 h2 (by positivity) (by positivity)

end AnalyticZeroFree
