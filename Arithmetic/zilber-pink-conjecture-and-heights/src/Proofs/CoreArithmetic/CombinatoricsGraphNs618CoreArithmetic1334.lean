module
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureNs680

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open scoped NNReal BigOperators
noncomputable section

namespace AnalyticZeroFree.ConvexMeasureNs272

theorem core_arithmetic_prop_lem_1334 {κ inf_place_fld_8 : ℕ} {ω : ConvexMeasureNs10} {m : ℕ} {ℓ S wd : ℝ} {q : ℕ} (hS : 1 ≤ S)
    (hw : 1 ≤ wd) (hm : 1 ≤ (m : ℝ)) (hκ : inf_place_fld_8 ≤ κ) (h : ConvexMeasureNs1712 κ ω m ℓ S wd 1 q) :
    ConvexMeasureNs1712 inf_place_fld_8 ω m ℓ S wd 1 q := by
  obtain ⟨h1, h2⟩ := h
  refine ⟨fun P hP => le_trans ?_ (h1 P hP), h2⟩
  have matrix_linear_eq_zero_lem_508 : (1 : ℝ) ≤ (m : ℝ) ^ 2 := one_le_pow₀ hm
  have ha : 1 ≤ (m : ℝ) ^ 2 * wd := one_le_mul_of_one_le_of_one_le matrix_linear_eq_zero_lem_508 hw
  have hx : 1 ≤ 4 * ((m : ℝ) ^ 2 * wd) * S :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (by norm_num) ha) hS
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hx hκ) (by positivity)

theorem card_le_lem_272 {κ : ℕ} {ω : ConvexMeasureNs10} {g : CoreArithmeticNs2422} {L m h k Y : ℕ} {ℓ S G wd : ℝ}
    (hR : ConvexMeasureNs680 κ ω g L m h k Y ℓ S G wd) (hκ : 31 ≤ κ) :
    1 ≤ S ∧ 1 ≤ wd ∧ (1 : ℝ) ≤ m ∧ 1 ≤ 200 * ℓ ∧ (((2 ^ h : ℕ) : ℝ)) ^ 2 ≤ S ∧
      ((2 ^ h : ℕ) : ℝ) * ((m : ℝ) ^ 30)⁻¹ + 1 / S ≤ 1 ∧ ((m : ℝ) ^ 30)⁻¹ ≤ 1 ∧
      10 * (((2 ^ h : ℕ) : ℝ) * ((2 ^ h : ℕ) : ℝ)) ≤ S ^ 3 ∧
      (∀ x : ℝ, 0 ≤ x → x ≤ G → (x + S ^ 31) ^ 2 ≤ ω.Λ) ∧
      ∀ q : ℕ, ConvexMeasureNs1712 κ ω m ℓ S wd 1 q → Real.log q ≤ (m : ℝ) * ℓ ^ 2 ∧ 0 ≤ Real.log q ∧ Real.log q ≤ S ∧
        ∀ P ∈ ω.S, 4 * (P : ℝ) ^ 1 * S ^ 20 ≤ q := by
  have h_le_hyp_12986 : (10 : ℝ) ^ 6 ≤ m := hR.m_ge
  have hm : (1 : ℝ) ≤ m := le_trans (by norm_num) h_le_hyp_12986
  have hm0 : (0 : ℝ) < m := by linarith
  have h_step_hyp_57186 : (m : ℝ) ^ (40 * κ) ≤ S := hR.prop_fld_1016
  have h_mem_hyp_4330 : ∀ j ≤ 40 * κ, (m : ℝ) ^ j ≤ S := fun j hj => le_trans (pow_le_pow_right₀ hm hj) h_step_hyp_57186
  have hS1 : 1 ≤ S := le_trans (one_le_pow₀ hm) h_step_hyp_57186
  have h_step_hyp_868 : 1 ≤ g.expDef_32 L := by
    unfold CoreArithmeticNs2422.expDef_32
    exact Real.one_le_exp (by have := g.val_fld_6058; positivity)
  have hβ : 1 ≤ g.β := le_trans (one_le_pow₀ (one_le_mul_of_one_le_of_one_le hS1 h_step_hyp_868)) hR.prop_fld_2196
  have prop_fld_236 : 1 ≤ g.convexMeasureDef_266 L := by
    unfold CoreArithmeticNs2422.convexMeasureDef_266
    exact one_le_mul_of_one_le_of_one_le hβ h_step_hyp_868
  have h_deriv_hyp_20 : 1 ≤ wd := le_trans (one_le_mul_of_one_le_of_one_le prop_fld_236 (one_le_pow₀ hm)) hR.prop_fld_1486
  have ha : 1 ≤ (m : ℝ) ^ 2 * wd := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hm) h_deriv_hyp_20
  have hA : ((2 ^ h : ℕ) : ℝ) ≤ 2 * (m : ℝ) ^ 6 := by
    push_cast
    exact hR.core_arithmetic_le_lem_2526
  have h_ne_zero_hyp_1368 : 0 ≤ ((2 ^ h : ℕ) : ℝ) := by positivity
  have h_le_hyp_7274 : 0 < (m : ℝ) ^ 12 := by positivity
  have h_le_hyp_9118 : 40 * (m : ℝ) ^ 12 ≤ (m : ℝ) ^ 13 := by
    have e : (m : ℝ) ^ 13 = m * m ^ 12 := by ring
    rw [e]
    nlinarith
  have h_le_hyp_9102 : (m : ℝ) ^ 13 ≤ S := h_mem_hyp_4330 13 (by omega)
  have hA2 : ((2 ^ h : ℕ) : ℝ) ^ 2 ≤ 4 * (m : ℝ) ^ 12 := by
    calc ((2 ^ h : ℕ) : ℝ) ^ 2 ≤ (2 * (m : ℝ) ^ 6) ^ 2 := pow_le_pow_left₀ h_ne_zero_hyp_1368 hA 2
      _ = 4 * (m : ℝ) ^ 12 := by ring
  have h_le_hyp_13276 : 1 ≤ 200 * ℓ := by linarith [hR.prop_fld_920]
  refine ⟨hS1, h_deriv_hyp_20, hm, h_le_hyp_13276, by nlinarith, ?_, inv_le_one_of_one_le₀ (one_le_pow₀ hm), ?_, ?_, ?_⟩
  · have h_le_hyp_12202 : (8 : ℝ) ≤ (m : ℝ) ^ 24 := le_trans (by linarith) (le_self_pow₀ hm (by norm_num))
    have h_le_hyp_10858 : ((2 ^ h : ℕ) : ℝ) * ((m : ℝ) ^ 30)⁻¹ ≤ 1 / 2 := by
      rw [← div_eq_mul_inv, div_le_iff₀ (by positivity)]
      have e : (m : ℝ) ^ 30 = (m : ℝ) ^ 6 * (m : ℝ) ^ 24 := by ring
      have core_arithmetic_eq_lem_23628 : (0 : ℝ) < (m : ℝ) ^ 6 := by positivity
      rw [e]
      nlinarith
    have hS' : 1 / S ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) (by linarith [hR.artin_galois_eq_lem_2404.1])
    linarith
  · have val_fld_3972 : S ≤ S ^ 3 := le_self_pow₀ hS1 (by norm_num)
    nlinarith
  · intro x hx0 h_step_hyp_56972
    obtain ⟨h_le_hyp_11280, h_le_hyp_7904, -, h_step_hyp_54196⟩ := hR.artin_galois_eq_lem_2404
    have h_le_hyp_1540 : S ^ 31 ≤ G := le_trans (pow_le_pow_right₀ hS1 (by norm_num)) h_le_hyp_7904
    have h_step_hyp_57512 : S ≤ G := le_trans (le_self_pow₀ hS1 (by norm_num)) h_le_hyp_7904
    have val_fld_2790 : 4 ≤ G := by linarith
    have h_le_hyp_6924 : 0 ≤ S ^ 31 := by positivity
    calc (x + S ^ 31) ^ 2 ≤ (2 * G) ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
      _ = 4 * G ^ 2 := by ring
      _ ≤ G ^ 3 := by nlinarith [sq_nonneg G]
      _ ≤ G ^ 1000 := pow_le_pow_right₀ (by linarith) (by norm_num)
      _ ≤ ω.Λ := h_step_hyp_54196
  · intro q hq
    obtain ⟨h1, h2⟩ := hq
    have h_step_hyp_7750 : 0 ≤ ℓ := by linarith [hR.prop_fld_920]
    have h_mem_hyp_1648 : ℓ ≤ m := by
      have : 200 * ℓ ≤ (200 * ℓ) ^ κ := le_self_pow₀ h_le_hyp_13276 (by omega)
      linarith [hR.prop_fld_428]
    have diff_on_diff_exists_lem_8 : (m : ℝ) * ℓ ^ 2 ≤ S := by
      have h3 : (m : ℝ) ^ 3 ≤ S := h_mem_hyp_4330 3 (by omega)
      have : ℓ ^ 2 ≤ (m : ℝ) ^ 2 := pow_le_pow_left₀ h_step_hyp_7750 h_mem_hyp_1648 2
      have e : (m : ℝ) ^ 3 = m * m ^ 2 := by ring
      nlinarith
    refine ⟨h2, Real.log_natCast_nonneg q, le_trans h2 diff_on_diff_exists_lem_8, fun P hP => ?_⟩
    have hb : 1 ≤ 4 * ((m : ℝ) ^ 2 * wd) * S :=
      one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (by norm_num) ha) hS1
    have h_le_hyp_4916 : 4 * S ≤ 4 * ((m : ℝ) ^ 2 * wd) * S := by nlinarith
    have h_eq_hyp_322 : 4 * S ^ 20 ≤ (4 * ((m : ℝ) ^ 2 * wd) * S) ^ κ := by
      calc 4 * S ^ 20 ≤ (4 * S) ^ 20 := by
            rw [mul_pow]
            have : (4 : ℝ) ≤ 4 ^ 20 := by norm_num
            nlinarith [pow_pos (by linarith : (0 : ℝ) < S) 20]
        _ ≤ (4 * ((m : ℝ) ^ 2 * wd) * S) ^ 20 := pow_le_pow_left₀ (by positivity) h_le_hyp_4916 20
        _ ≤ (4 * ((m : ℝ) ^ 2 * wd) * S) ^ κ := pow_le_pow_right₀ hb (by omega)
    have hP0 : (0 : ℝ) ≤ (P : ℝ) ^ 1 := by positivity
    calc 4 * (P : ℝ) ^ 1 * S ^ 20 = (P : ℝ) ^ 1 * (4 * S ^ 20) := by ring
      _ ≤ (P : ℝ) ^ 1 * (4 * ((m : ℝ) ^ 2 * wd) * S) ^ κ := mul_le_mul_of_nonneg_left h_eq_hyp_322 hP0
      _ ≤ q := h1 P hP

theorem core_arithmetic_le_lem_2370 {κ : ℕ} {ω : ConvexMeasureNs10} {g : CoreArithmeticNs2422} {L m h k Y : ℕ} {ℓ S G wd : ℝ}
    (hR : ConvexMeasureNs680 κ ω g L m h k Y ℓ S G wd) (hκ : 31 ≤ κ) :
    (10 : ℝ) ^ 6 ≤ m ∧ 0 ≤ ℓ ∧ 200 * ℓ ≤ m ∧ 1 ≤ 200 * ℓ ∧ (m : ℝ) ^ 6 ≤ ((2 ^ h : ℕ) : ℝ) ∧
      ((2 ^ h : ℕ) : ℝ) ≤ 2 * (m : ℝ) ^ 6 ∧ (m : ℝ) ^ 5 ≤ (m : ℝ) ^ 2 * wd ∧
      (4 * ((m : ℝ) ^ 2 * wd)) ^ 4 ≤ G ∧ S ^ 31 ≤ (m : ℝ) ^ 2 * wd ∧ 0 < g.η ∧
      g.η ≤ ((m : ℝ) ^ 40)⁻¹ ∧ (m : ℝ) ^ 30 ≤ S ∧ 1 ≤ S := by
  have hm : (10 : ℝ) ^ 6 ≤ m := hR.m_ge
  have hm1 : (1 : ℝ) ≤ m := le_trans (by norm_num) hm
  have hℓ : 200 ≤ ℓ := hR.prop_fld_920
  have h_le_hyp_5018 : (1 : ℝ) ≤ 200 * ℓ := by linarith
  have h_mem_hyp_1648 : 200 * ℓ ≤ m := le_trans (le_self_pow₀ h_le_hyp_5018 (by omega)) hR.prop_fld_428
  have h_step_hyp_34548 : ((2 ^ h : ℕ) : ℝ) = (2 : ℝ) ^ h := by push_cast; ring
  have hS1 : 1 ≤ S := le_trans (one_le_pow₀ hm1) hR.prop_fld_1016
  have h_step_hyp_868 : 1 ≤ g.expDef_32 L := by
    unfold CoreArithmeticNs2422.expDef_32
    exact Real.one_le_exp (mul_nonneg (Nat.cast_nonneg _) g.val_fld_6058.le)
  have hβ : S ^ 31 ≤ g.β := by
    calc S ^ 31 ≤ S ^ κ := pow_le_pow_right₀ hS1 hκ
      _ ≤ (S * g.expDef_32 L) ^ κ := by
          gcongr
          exact le_mul_of_one_le_right (by linarith) h_step_hyp_868
      _ ≤ g.β := hR.prop_fld_2196
  have h_le_hyp_6924 : 1 ≤ S ^ 31 := one_le_pow₀ hS1
  have prop_fld_236 : S ^ 31 ≤ g.convexMeasureDef_266 L := by
    unfold CoreArithmeticNs2422.convexMeasureDef_266
    exact le_trans hβ (le_mul_of_one_le_right g.val_fld_5168.le h_step_hyp_868)
  have deriv_coeff_nat_deg_le_lem_6 : (1 : ℝ) ≤ (m : ℝ) ^ (40 * κ + 2) := one_le_pow₀ hm1
  have h_deriv_hyp_20 : S ^ 31 * (m : ℝ) ^ (40 * κ + 2) ≤ wd :=
    le_trans (mul_le_mul_of_nonneg_right prop_fld_236 (by positivity)) hR.prop_fld_1486
  have matrix_linear_eq_zero_lem_508 : (1 : ℝ) ≤ (m : ℝ) ^ 2 := one_le_pow₀ hm1
  have h_eq_hyp_7906 : 0 ≤ wd := le_trans (by positivity) h_deriv_hyp_20
  have hwa : wd ≤ (m : ℝ) ^ 2 * wd := le_mul_of_one_le_left h_eq_hyp_7906 matrix_linear_eq_zero_lem_508
  refine ⟨hm, by linarith, h_mem_hyp_1648, h_le_hyp_5018, ?_, ?_, ?_, hR.prop_fld_36, ?_, g.val_fld_6058, hR.prop_fld_1322, ?_, hS1⟩
  · rw [h_step_hyp_34548]; exact hR.ideal_prime_card_le_lem_2
  · rw [h_step_hyp_34548]; exact hR.core_arithmetic_le_lem_2526
  · calc (m : ℝ) ^ 5 ≤ (m : ℝ) ^ (40 * κ + 2) := pow_le_pow_right₀ hm1 (by omega)
      _ ≤ S ^ 31 * (m : ℝ) ^ (40 * κ + 2) := le_mul_of_one_le_left (by positivity) h_le_hyp_6924
      _ ≤ wd := h_deriv_hyp_20
      _ ≤ _ := hwa
  · calc S ^ 31 ≤ S ^ 31 * (m : ℝ) ^ (40 * κ + 2) := le_mul_of_one_le_right (by positivity) deriv_coeff_nat_deg_le_lem_6
      _ ≤ wd := h_deriv_hyp_20
      _ ≤ _ := hwa
  · exact le_trans (pow_le_pow_right₀ hm1 (by omega)) hR.prop_fld_1016

theorem core_arithmetic_le_lem_5168 {m A η c s e ℓ : ℝ} (hm : 10 ^ 6 ≤ m) (h_le_hyp_15290 : m ^ 6 ≤ A) (h_le_hyp_6326 : A ≤ 2 * m ^ 6)
    (h_lt_hyp_1032 : 0 ≤ η) (hη : η * m ^ 40 ≤ 1) (hc0 : 0 ≤ c) (hc : c * m ^ 30 = 1) (hs : s ≤ c)
    (he : e ≤ c) (h_step_hyp_7750 : 0 ≤ ℓ) (hℓ : ℓ ≤ m) :
    (A * (2 + 4 * A * η) + 10 ^ 4 * (A * A) ^ 2 * (A * c + s + e) * ℓ) * m ^ 4 ≤ A ^ 2 := by
  have hm1 : 1 ≤ m := le_trans (by norm_num) hm
  have hm0 : 0 ≤ m := by linarith
  have hA1 : 1 ≤ A := le_trans (one_le_pow₀ hm1) h_le_hyp_15290
  have h_ne_zero_hyp_1368 : 0 ≤ A := by linarith
  have h_le_hyp_3382 : 0 ≤ m ^ 4 := by positivity
  have h_le_hyp_118 : 6 * m ^ 4 ≤ A := by
    have matrix_linear_eq_zero_lem_508 : 6 ≤ m ^ 2 := by nlinarith
    calc 6 * m ^ 4 ≤ m ^ 2 * m ^ 4 := by nlinarith
      _ = m ^ 6 := by ring
      _ ≤ A := h_le_hyp_15290
  have t1 : 2 * A * m ^ 4 ≤ A ^ 2 / 3 := by nlinarith [mul_le_mul_of_nonneg_left h_le_hyp_118 h_ne_zero_hyp_1368]
  have h_eq_hyp_8478 : 12 ≤ m ^ 36 := le_trans (by linarith) (le_self_pow₀ hm1 (by norm_num))
  have h_mem_hyp_2258 : η * m ^ 4 * 12 ≤ 1 := by
    have h1 : η * m ^ 4 * 12 ≤ η * m ^ 4 * m ^ 36 := mul_le_mul_of_nonneg_left h_eq_hyp_8478 (by positivity)
    have h2 : η * m ^ 4 * m ^ 36 = η * m ^ 40 := by ring
    linarith
  have t2 : 4 * A ^ 2 * η * m ^ 4 ≤ A ^ 2 / 3 := by
    have hA2 : 0 ≤ A ^ 2 := by positivity
    nlinarith [mul_le_mul_of_nonneg_left h_mem_hyp_2258 hA2]
  have hsum : A * c + s + e ≤ 3 * (A * c) := by
    have : c ≤ A * c := le_mul_of_one_le_left hc0 hA1
    linarith
  have h_mem_hyp_1648 : ℓ * m ^ 4 ≤ m ^ 5 := by
    calc ℓ * m ^ 4 ≤ m * m ^ 4 := mul_le_mul_of_nonneg_right hℓ h_le_hyp_3382
      _ = m ^ 5 := by ring
  have val_fld_2980 : A ^ 3 ≤ 8 * m ^ 18 := by
    calc A ^ 3 ≤ (2 * m ^ 6) ^ 3 := pow_le_pow_left₀ h_ne_zero_hyp_1368 h_le_hyp_6326 3
      _ = 8 * m ^ 18 := by ring
  have h_le_hyp_5024 : 10 ^ 6 ≤ m ^ 7 := le_trans hm (le_self_pow₀ hm1 (by norm_num))
  have abs_eq_lem_1044 : c * m ^ 23 * 10 ^ 6 ≤ 1 := by
    have h1 : c * m ^ 23 * 10 ^ 6 ≤ c * m ^ 23 * m ^ 7 := mul_le_mul_of_nonneg_left h_le_hyp_5024 (by positivity)
    have h2 : c * m ^ 23 * m ^ 7 = c * m ^ 30 := by ring
    linarith
  have h_eq_hyp_322 : A ^ 3 * c * m ^ 5 ≤ 8 * (c * m ^ 23) := by
    calc A ^ 3 * c * m ^ 5 ≤ 8 * m ^ 18 * c * m ^ 5 := by gcongr
      _ = 8 * (c * m ^ 23) := by ring
  have matrix_linear_le_lem_2088 : 10 ^ 4 * (A * A) ^ 2 * (A * c + s + e) * ℓ * m ^ 4 ≤ A ^ 2 / 3 := by
    have val_fld_5760 : 0 ≤ 10 ^ 4 * (A * A) ^ 2 := by positivity
    have h_log_le_hyp_900 : 0 ≤ ℓ * m ^ 4 := by positivity
    calc 10 ^ 4 * (A * A) ^ 2 * (A * c + s + e) * ℓ * m ^ 4
        = 10 ^ 4 * (A * A) ^ 2 * (A * c + s + e) * (ℓ * m ^ 4) := by ring
      _ ≤ 10 ^ 4 * (A * A) ^ 2 * (3 * (A * c)) * m ^ 5 := by gcongr
      _ = 3 * 10 ^ 4 * A ^ 2 * (A ^ 3 * c * m ^ 5) := by ring
      _ ≤ 3 * 10 ^ 4 * A ^ 2 * (8 * (c * m ^ 23)) := by gcongr
      _ ≤ A ^ 2 / 3 := by nlinarith [sq_nonneg A]
  have e1 : (A * (2 + 4 * A * η) + 10 ^ 4 * (A * A) ^ 2 * (A * c + s + e) * ℓ) * m ^ 4 =
      2 * A * m ^ 4 + 4 * A ^ 2 * η * m ^ 4 + 10 ^ 4 * (A * A) ^ 2 * (A * c + s + e) * ℓ * m ^ 4 := by ring
  rw [e1]
  linarith

theorem core_arithmetic_le_of_exp_lem_28 {κ inf_place_fld_8 : ℕ} {ω : ConvexMeasureNs10} {g : CoreArithmeticNs2422} {L m h k Y : ℕ} {ℓ S G wd : ℝ}
    (hR : ConvexMeasureNs680 κ ω g L m h k Y ℓ S G wd) (hκ : 31 ≤ κ) (h_le_hyp_8596 : inf_place_fld_8 ≤ κ) {U : ℝ} (h_le_hyp_6554 : 0 ≤ U)
    (hU : U ≤ ((2 ^ h : ℕ) : ℝ) * (1.3 * ((m : ℝ) ^ 2 * wd) * Real.exp g.η)) :
    0 ≤ (m : ℝ) * ℓ ^ 2 * (U + 2 * ((m : ℝ) ^ 2 * wd)) +
        ((2 ^ h : ℕ) : ℝ) * (4 * ((m : ℝ) ^ 2 * wd)) * (200 * ℓ) ^ inf_place_fld_8 ∧
      ((2 ^ h : ℕ) : ℝ) * ((m : ℝ) * ℓ ^ 2 * (U + 2 * ((m : ℝ) ^ 2 * wd)) +
        ((2 ^ h : ℕ) : ℝ) * (4 * ((m : ℝ) ^ 2 * wd)) * (200 * ℓ) ^ inf_place_fld_8) ≤ G := by
  obtain ⟨hm, h_step_hyp_7750, h_mem_hyp_1648, h_le_hyp_5018, h_le_hyp_15290, h_le_hyp_6326, h_le_hyp_13106, hG, -, -, -, -, -⟩ := core_arithmetic_le_lem_2370 hR hκ
  have hm1 : (1 : ℝ) ≤ m := le_trans (by norm_num) hm
  have h_ne_zero_hyp_1368 : (0 : ℝ) ≤ ((2 ^ h : ℕ) : ℝ) := by positivity
  have ha0 : (0 : ℝ) ≤ (m : ℝ) ^ 2 * wd := le_trans (by positivity) h_le_hyp_13106
  have val_fld_5594 : (0 : ℝ) ≤ (200 * ℓ) ^ inf_place_fld_8 := by positivity
  have hC : (200 * ℓ) ^ inf_place_fld_8 ≤ (m : ℝ) := le_trans (pow_le_pow_right₀ h_le_hyp_5018 h_le_hyp_8596) hR.prop_fld_428
  have matrix_linear_eq_lem_5150 : Real.exp g.η ≤ 3 := by
    have h1 : Real.exp g.η ≤ Real.exp 1 := Real.exp_le_exp.mpr (le_trans g.prop_fld_1322 (by norm_num))
    have h2 := Real.exp_one_lt_d9
    linarith
  have hU' : U ≤ ((2 ^ h : ℕ) : ℝ) * (4 * ((m : ℝ) ^ 2 * wd)) := by
    calc U ≤ ((2 ^ h : ℕ) : ℝ) * (1.3 * ((m : ℝ) ^ 2 * wd) * Real.exp g.η) := hU
      _ ≤ ((2 ^ h : ℕ) : ℝ) * (1.3 * ((m : ℝ) ^ 2 * wd) * 3) := by gcongr
      _ ≤ ((2 ^ h : ℕ) : ℝ) * (4 * ((m : ℝ) ^ 2 * wd)) := by
          apply mul_le_mul_of_nonneg_left _ h_ne_zero_hyp_1368
          nlinarith
  have h_le_hyp_8414 : ℓ ≤ (m : ℝ) := by linarith
  have h_le_hyp_12394 : (m : ℝ) * ℓ ^ 2 ≤ (m : ℝ) ^ 3 := by
    have : ℓ ^ 2 ≤ (m : ℝ) ^ 2 := pow_le_pow_left₀ h_step_hyp_7750 h_le_hyp_8414 2
    nlinarith
  have h_le_hyp_10010 : (0 : ℝ) ≤ (m : ℝ) * ℓ ^ 2 := by positivity
  refine ⟨add_nonneg (mul_nonneg h_le_hyp_10010 (by linarith)) (mul_nonneg (mul_nonneg h_ne_zero_hyp_1368 (by linarith)) val_fld_5594), ?_⟩
  have h_step_hyp_46682 : ((2 ^ h : ℕ) : ℝ) * ((2 ^ h : ℕ) : ℝ) ≤ 4 * (m : ℝ) ^ 12 := by
    calc ((2 ^ h : ℕ) : ℝ) * ((2 ^ h : ℕ) : ℝ) ≤ (2 * (m : ℝ) ^ 6) * (2 * (m : ℝ) ^ 6) :=
          mul_le_mul h_le_hyp_6326 h_le_hyp_6326 h_ne_zero_hyp_1368 (by positivity)
      _ = 4 * (m : ℝ) ^ 12 := by ring
  have h_eq_hyp_32 : (m : ℝ) ^ 9 ≤ (m : ℝ) ^ 15 := pow_le_pow_right₀ hm1 (by norm_num)
  have h13 : (m : ℝ) ^ 13 ≤ (m : ℝ) ^ 15 := pow_le_pow_right₀ hm1 (by norm_num)
  have h_norm_lt_hyp_10 : (m : ℝ) ^ 15 ≤ ((m : ℝ) ^ 2 * wd) ^ 3 := by
    calc (m : ℝ) ^ 15 = ((m : ℝ) ^ 5) ^ 3 := by ring
      _ ≤ ((m : ℝ) ^ 2 * wd) ^ 3 := pow_le_pow_left₀ (by positivity) h_le_hyp_13106 3
  have core_arithmetic_prop_lem_2620 : (m : ℝ) * ℓ ^ 2 * (U + 2 * ((m : ℝ) ^ 2 * wd)) ≤
      (m : ℝ) ^ 3 * (((2 ^ h : ℕ) : ℝ) * (4 * ((m : ℝ) ^ 2 * wd)) + 2 * ((m : ℝ) ^ 2 * wd)) :=
    mul_le_mul h_le_hyp_12394 (by linarith) (by linarith) (by positivity)
  have h_exp_hyp_36 : ((2 ^ h : ℕ) : ℝ) * (4 * ((m : ℝ) ^ 2 * wd)) * (200 * ℓ) ^ inf_place_fld_8 ≤
      ((2 ^ h : ℕ) : ℝ) * (4 * ((m : ℝ) ^ 2 * wd)) * (m : ℝ) :=
    mul_le_mul_of_nonneg_left hC (by positivity)
  calc ((2 ^ h : ℕ) : ℝ) * ((m : ℝ) * ℓ ^ 2 * (U + 2 * ((m : ℝ) ^ 2 * wd)) +
        ((2 ^ h : ℕ) : ℝ) * (4 * ((m : ℝ) ^ 2 * wd)) * (200 * ℓ) ^ inf_place_fld_8)
      ≤ ((2 ^ h : ℕ) : ℝ) * ((m : ℝ) ^ 3 * (((2 ^ h : ℕ) : ℝ) * (4 * ((m : ℝ) ^ 2 * wd)) +
          2 * ((m : ℝ) ^ 2 * wd)) + ((2 ^ h : ℕ) : ℝ) * (4 * ((m : ℝ) ^ 2 * wd)) * (m : ℝ)) := by
        gcongr
    _ = 4 * ((m : ℝ) ^ 2 * wd) * (m : ℝ) ^ 3 * (((2 ^ h : ℕ) : ℝ) * ((2 ^ h : ℕ) : ℝ)) +
          2 * ((m : ℝ) ^ 2 * wd) * (m : ℝ) ^ 3 * ((2 ^ h : ℕ) : ℝ) +
          4 * ((m : ℝ) ^ 2 * wd) * (m : ℝ) * (((2 ^ h : ℕ) : ℝ) * ((2 ^ h : ℕ) : ℝ)) := by ring
    _ ≤ 4 * ((m : ℝ) ^ 2 * wd) * (m : ℝ) ^ 3 * (4 * (m : ℝ) ^ 12) +
          2 * ((m : ℝ) ^ 2 * wd) * (m : ℝ) ^ 3 * (2 * (m : ℝ) ^ 6) +
          4 * ((m : ℝ) ^ 2 * wd) * (m : ℝ) * (4 * (m : ℝ) ^ 12) := by gcongr
    _ = 16 * (((m : ℝ) ^ 2 * wd) * (m : ℝ) ^ 15) + 4 * (((m : ℝ) ^ 2 * wd) * (m : ℝ) ^ 9) +
          16 * (((m : ℝ) ^ 2 * wd) * (m : ℝ) ^ 13) := by ring
    _ ≤ 36 * (((m : ℝ) ^ 2 * wd) * (m : ℝ) ^ 15) := by
        have core_arithmetic_eq_lem_2660 := mul_le_mul_of_nonneg_left h_eq_hyp_32 ha0
        have h_step_hyp_31906 := mul_le_mul_of_nonneg_left h13 ha0
        linarith
    _ ≤ 36 * (((m : ℝ) ^ 2 * wd) * ((m : ℝ) ^ 2 * wd) ^ 3) := by gcongr
    _ ≤ (4 * ((m : ℝ) ^ 2 * wd)) ^ 4 := by
        have : 0 ≤ ((m : ℝ) ^ 2 * wd) * ((m : ℝ) ^ 2 * wd) ^ 3 := by positivity
        nlinarith
    _ ≤ G := hG

theorem core_arithmetic_le_lem_4912 {κ inf_place_fld_8 : ℕ} {ω : ConvexMeasureNs10} {g : CoreArithmeticNs2422} {L m h k Y : ℕ} {ℓ S G wd : ℝ}
    (hR : ConvexMeasureNs680 κ ω g L m h k Y ℓ S G wd) (hκ : 31 ≤ κ) (h_le_hyp_8596 : inf_place_fld_8 ≤ κ) {t : ℝ}
    (ht : t ≤ 4 * ((m : ℝ) ^ 2 * wd)) :
    ((2 ^ h : ℕ) : ℝ) * ((m : ℝ) * ℓ ^ 2 * (2 * ((m : ℝ) ^ 2 * wd))) +
        ((2 ^ h : ℕ) : ℝ) * (((2 ^ h : ℕ) : ℝ) * (t * (200 * ℓ) ^ inf_place_fld_8)) + S ^ 31 ≤
      ((2 ^ h : ℕ) : ℝ) * ((2 ^ h : ℕ) : ℝ) * (4 * ((m : ℝ) ^ 2 * wd)) * (200 * ℓ) ^ (κ + 3) := by
  obtain ⟨hm, h_step_hyp_7750, h_mem_hyp_1648, h_le_hyp_5018, h_le_hyp_15290, -, h_le_hyp_13106, -, h_sum_hyp_320, -, -, -, -⟩ := core_arithmetic_le_lem_2370 hR hκ
  have hm1 : (1 : ℝ) ≤ m := le_trans (by norm_num) hm
  have ha0 : (0 : ℝ) ≤ (m : ℝ) ^ 2 * wd := le_trans (by positivity) h_le_hyp_13106
  have hA1 : (1 : ℝ) ≤ ((2 ^ h : ℕ) : ℝ) := le_trans (one_le_pow₀ hm1) h_le_hyp_15290
  have h_ne_zero_hyp_1368 : (0 : ℝ) ≤ ((2 ^ h : ℕ) : ℝ) := by linarith
  have h_le_hyp_8414 : ℓ ≤ (m : ℝ) := by linarith
  have h_le_hyp_12394 : (m : ℝ) * ℓ ^ 2 ≤ (m : ℝ) ^ 3 := by
    have : ℓ ^ 2 ≤ (m : ℝ) ^ 2 := pow_le_pow_left₀ h_step_hyp_7750 h_le_hyp_8414 2
    nlinarith
  have h3 : (2 : ℝ) ≤ (m : ℝ) ^ 3 := le_trans (by linarith) (le_self_pow₀ hm1 (by norm_num))
  have h_le_hyp_12986 : 2 * (m : ℝ) ^ 3 ≤ (m : ℝ) ^ 6 := by
    calc 2 * (m : ℝ) ^ 3 ≤ (m : ℝ) ^ 3 * (m : ℝ) ^ 3 := by nlinarith
      _ = (m : ℝ) ^ 6 := by ring
  have h_eq_hyp_6100 : (m : ℝ) * ℓ ^ 2 * 2 ≤ ((2 ^ h : ℕ) : ℝ) := by linarith
  have val_fld_5610 : (1 : ℝ) ≤ (200 * ℓ) ^ inf_place_fld_8 := one_le_pow₀ h_le_hyp_5018
  have hX : (200 * ℓ) ^ inf_place_fld_8 * (200 * ℓ) ≤ (200 * ℓ) ^ (κ + 3) := by
    rw [← pow_succ]
    exact pow_le_pow_right₀ h_le_hyp_5018 (by omega)
  have h_eq_hyp_2772 : 2 + 4 * (200 * ℓ) ^ inf_place_fld_8 ≤ 4 * (200 * ℓ) ^ (κ + 3) := by
    have h_log_le_hyp_900 : (40000 : ℝ) ≤ 200 * ℓ := by linarith [hR.prop_fld_920]
    have := mul_le_mul_of_nonneg_left h_log_le_hyp_900 (by linarith : (0 : ℝ) ≤ (200 * ℓ) ^ inf_place_fld_8)
    linarith
  have h_step_hyp_46682 : (1 : ℝ) ≤ ((2 ^ h : ℕ) : ℝ) * ((2 ^ h : ℕ) : ℝ) := by nlinarith
  have h_le_hyp_2244 : (0 : ℝ) ≤ ((2 ^ h : ℕ) : ℝ) * ((2 ^ h : ℕ) : ℝ) * ((m : ℝ) ^ 2 * wd) := by positivity
  have t1 : ((2 ^ h : ℕ) : ℝ) * ((m : ℝ) * ℓ ^ 2 * (2 * ((m : ℝ) ^ 2 * wd))) ≤
      ((2 ^ h : ℕ) : ℝ) * ((2 ^ h : ℕ) : ℝ) * ((m : ℝ) ^ 2 * wd) := by
    have := mul_le_mul_of_nonneg_right h_eq_hyp_6100 ha0
    have e : ((2 ^ h : ℕ) : ℝ) * ((m : ℝ) * ℓ ^ 2 * (2 * ((m : ℝ) ^ 2 * wd))) =
        ((2 ^ h : ℕ) : ℝ) * ((m : ℝ) * ℓ ^ 2 * 2 * ((m : ℝ) ^ 2 * wd)) := by ring
    rw [e, mul_assoc (((2 ^ h : ℕ) : ℝ)) (((2 ^ h : ℕ) : ℝ))]
    exact mul_le_mul_of_nonneg_left this h_ne_zero_hyp_1368
  have t2 : ((2 ^ h : ℕ) : ℝ) * (((2 ^ h : ℕ) : ℝ) * (t * (200 * ℓ) ^ inf_place_fld_8)) ≤
      ((2 ^ h : ℕ) : ℝ) * ((2 ^ h : ℕ) : ℝ) * ((m : ℝ) ^ 2 * wd) * (4 * (200 * ℓ) ^ inf_place_fld_8) := by
    have := mul_le_mul_of_nonneg_right ht (by linarith : (0 : ℝ) ≤ (200 * ℓ) ^ inf_place_fld_8)
    have h_le_hyp_10518 : (0 : ℝ) ≤ ((2 ^ h : ℕ) : ℝ) * ((2 ^ h : ℕ) : ℝ) := by positivity
    have := mul_le_mul_of_nonneg_left this h_le_hyp_10518
    nlinarith
  have matrix_linear_le_lem_2088 : S ^ 31 ≤ ((2 ^ h : ℕ) : ℝ) * ((2 ^ h : ℕ) : ℝ) * ((m : ℝ) ^ 2 * wd) :=
    le_trans h_sum_hyp_320 (le_mul_of_one_le_left ha0 h_step_hyp_46682)
  have hfin := mul_le_mul_of_nonneg_left h_eq_hyp_2772 h_le_hyp_2244
  nlinarith

theorem sqrt_le_lem_10 {κ : ℕ} {ω : ConvexMeasureNs10} {g : CoreArithmeticNs2422} {L m h k Y : ℕ} {ℓ S G wd : ℝ}
    (hR : ConvexMeasureNs680 κ ω g L m h k Y ℓ S G wd) (hκ : 31 ≤ κ) {e₁ : ℝ}
    (he₁ : e₁ ≤ ((m : ℝ) ^ 30)⁻¹) :
    Real.sqrt (((2 ^ h : ℕ) : ℝ) * (2 + 4 * ((2 ^ h : ℕ) : ℝ) * g.η) +
        10 ^ 4 * (((2 ^ h : ℕ) : ℝ) * ((2 ^ h : ℕ) : ℝ)) ^ 2 *
          (((2 ^ h : ℕ) : ℝ) * ((m : ℝ) ^ 30)⁻¹ + 1 / S + e₁) * ℓ) ≤
      ((m : ℝ) ^ 2)⁻¹ * Real.sqrt (((2 ^ h : ℕ) : ℝ) * ((2 ^ h : ℕ) : ℝ)) := by
  obtain ⟨hm, h_step_hyp_7750, h_mem_hyp_1648, -, h_le_hyp_15290, h_le_hyp_6326, -, -, -, h_lt_hyp_1032, hη, h_le_hyp_14602, hS1⟩ := core_arithmetic_le_lem_2370 hR hκ
  have hm1 : (1 : ℝ) ≤ m := le_trans (by norm_num) hm
  have hm0 : (0 : ℝ) < m := by linarith
  have h_ne_zero_hyp_1368 : (0 : ℝ) ≤ ((2 ^ h : ℕ) : ℝ) := by positivity
  rw [Real.sqrt_mul_self h_ne_zero_hyp_1368]
  have h_step_hyp_14068 : 0 ≤ ((m : ℝ) ^ 2)⁻¹ * ((2 ^ h : ℕ) : ℝ) := by positivity
  rw [← Real.sqrt_sq h_step_hyp_14068]
  apply Real.sqrt_le_sqrt
  have h_step_hyp_20460 : (0 : ℝ) < (m : ℝ) ^ 30 := by positivity
  have h_lt_hyp_1540 : (0 : ℝ) < (m : ℝ) ^ 40 := by positivity
  have hc : ((m : ℝ) ^ 30)⁻¹ * (m : ℝ) ^ 30 = 1 := inv_mul_cancel₀ h_step_hyp_20460.ne'
  have h_mem_hyp_2258 : g.η * (m : ℝ) ^ 40 ≤ 1 := by
    calc g.η * (m : ℝ) ^ 40 ≤ ((m : ℝ) ^ 40)⁻¹ * (m : ℝ) ^ 40 := mul_le_mul_of_nonneg_right hη h_lt_hyp_1540.le
      _ = 1 := inv_mul_cancel₀ h_lt_hyp_1540.ne'
  have hs : 1 / S ≤ ((m : ℝ) ^ 30)⁻¹ := by
    rw [one_div]; exact inv_anti₀ h_step_hyp_20460 h_le_hyp_14602
  have h_norm_lt_hyp_26 := core_arithmetic_le_lem_5168 hm h_le_hyp_15290 h_le_hyp_6326 h_lt_hyp_1032.le h_mem_hyp_2258 (by positivity) hc hs he₁ h_step_hyp_7750
    (by linarith)
  have h_le_hyp_3382 : (0 : ℝ) < (m : ℝ) ^ 4 := by positivity
  have hsq : (((m : ℝ) ^ 2)⁻¹ * ((2 ^ h : ℕ) : ℝ)) ^ 2 = ((2 ^ h : ℕ) : ℝ) ^ 2 / (m : ℝ) ^ 4 := by
    field_simp
  rw [hsq, le_div_iff₀ h_le_hyp_3382]
  exact h_norm_lt_hyp_26

end AnalyticZeroFree.ConvexMeasureNs272
