module

public import Proofs.ConvexMeasure.ConvexMeasureNs1734ConvexMeasureExists
public import Proofs.CoreArithmetic.CoreArithmeticNs470CoreArithmetic144
public import Proofs.CoreArithmetic.CoreArithmeticNs470CoreArithmeticLog

@[expose] public section

open scoped NNReal

noncomputable section

namespace ArtinDedekindLSeries.CoreArithmeticNs2200.ConvexMeasureNs1734

open ArtinDedekindLSeries.CoreArithmeticNs2200.ConvexMeasureNs1734.CoreArithmeticNs470

set_option maxHeartbeats 800000 in
theorem log_le_lem_756 (C : ℝ) (mvpoly_poly_coeff_le_lem_92 cN : ℕ) : ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c →
    ∀ {T Θ h η ϖ J o ε h_step_hyp_30626 R D z ℓ Hn matrix_linear_le_lem_2040 A h_step_hyp_5024 : ℝ} {t : ℝ≥0} {k M m a : ℕ},
    100 ≤ Real.log T → Real.log T ≤ Θ → Θ ^ c ≤ T → T ^ c ≤ h → T ^ c ≤ (t : ℝ) → (t : ℝ) ≤ h →
    16 * h ≤ k * (t : ℝ) → 3 ≤ k → (k : ℝ) ≤ T ^ (1 / 1000 : ℝ) →
    T ^ (-(1 / 2 : ℝ)) ≤ η → η ≤ Θ ^ (-(c : ℝ)) →
    4 ≤ J → J ≤ T → 0 ≤ ϖ → ϖ ^ 2 = 10 * Real.log J / J → (k : ℝ) * Θ ^ c * ϖ ≤ 1 →
    0 ≤ o → o ≤ T ^ (-(1 / 2 : ℝ)) → 0 ≤ h_step_hyp_30626 → h_step_hyp_30626 ≤ T⁻¹ → 0 ≤ ε → ε ≤ 1 →
    1 ≤ M → (M : ℝ) * z ≤ T ^ (1 / 1000 : ℝ) → 1 ≤ z → z ≤ Θ → (m : ℝ) ≤ Θ →
    0 ≤ R → R / Real.sqrt M ≤ Θ → 1 ≤ ℓ → ℓ ≤ Θ → 1 ≤ Hn → Real.log (2 * Hn) ≤ Θ →
    0 ≤ matrix_linear_le_lem_2040 → matrix_linear_le_lem_2040 ≤ 1 → 1 / 2 ≤ A → A ≤ 1 → 0 ≤ h_step_hyp_5024 → 1 ≤ a → a ≤ 2 →
    ∃ b R₀ : ℕ, 1 ≤ b ∧ b ∣ R₀ ∧
      (t : ℝ) * (R + 100 * Real.sqrt (M * z) * ℓ + 5) ≤ R₀ ∧
      (R₀ : ℝ) ≤ (t : ℝ) * (R + 200 * Real.sqrt (M * z) * ℓ + 6) ∧
      R₀ / (t : ℝ) + o + 3 * h_step_hyp_30626 + 5 / t + 300 * Real.sqrt (M * z) * ℓ ≤ R + 600 * Real.sqrt (M * z) * ℓ ∧
      ∀ (h_step_hyp_36044 CoreArithmeticNs3758 η' S S' h_step_hyp_55892 : ℝ),
        h_step_hyp_36044 ≤ k * t * (D + h_step_hyp_55892) →
        CoreArithmeticNs3758 ≤ (k * ((t : ℝ) * (Real.sqrt S + (ε + 2 * ϖ + matrix_linear_le_lem_2040) * Real.sqrt M)) - η') * η' +
          (k * ((t : ℝ) * (Real.sqrt S + (ε + 2 * ϖ + matrix_linear_le_lem_2040) * Real.sqrt M)) - η') ^ 2 / (2 * k) →
        0 ≤ η' →
        k * t * (Real.sqrt S' - (ε + Θ ^ cN * (Real.sqrt ϖ + η ^ (1 / 4 : ℝ) + Real.sqrt matrix_linear_le_lem_2040)) * Real.sqrt M) ≤ η' →
        3 / 4 * Real.sqrt S ≤ Real.sqrt S' → Real.sqrt S' ≤ Real.sqrt S → S ≤ m * M →
        k * t * (S - S') / 2 ≤ A * h * h_step_hyp_5024 + 2 * h * η * M →
        (h_step_hyp_36044 + Real.log a * CoreArithmeticNs3758 +
                 12 * R₀ * k ^ 2 * Real.log (2 * ⌈Hn⌉₊) *
                   (2 * ((t : ℝ) * (o + 3 * h_step_hyp_30626) + 4 + t * (ε + 9 * ϖ + 20 / T) * Real.sqrt M +
                     Real.sqrt (IsConvexMeasureExistsPred160 mvpoly_poly_coeff_le_lem_92 Θ M ⌊T ^ (1 / 100 : ℝ)⌋₊ h ϖ t T) / ⌊T ^ (1 / 100 : ℝ)⌋₊) + b) +
                 4 * R₀ * k ^ 2 * Real.log (2 * ⌈Hn⌉₊) * IsConvexMeasureExistsPred160 mvpoly_poly_coeff_le_lem_92 Θ M ⌊T ^ (1 / 100 : ℝ)⌋₊ h ϖ t T /
                   ((⌊T ^ (1 / 100 : ℝ)⌋₊ : ℝ) * b) +
                 C * k * (2 * R₀ : ℕ) ^ 2 * Real.log (Real.exp 1 * k) +
                 C * k ^ 2 * (2 * R₀ : ℕ) * Real.log (2 * a * ⌈Hn⌉₊ * k * (2 * R₀ : ℕ))) / (k * t) ≤
          D + h_step_hyp_55892 + A * h * h_step_hyp_5024 * Real.log a +
            M * Θ ^ c * (k * t * (ε + Real.sqrt ϖ + η ^ (1 / 4 : ℝ) + Real.sqrt matrix_linear_le_lem_2040) + t + Real.sqrt (k * (k * t) * h * ϖ) +
              (k * t + h) * T ^ (-(1 / 300 : ℝ))) := by
  obtain ⟨zmodDef_58, h_ne_zero_hyp_828⟩ : ∃ n : ℕ, |C| ≤ n := ⟨⌈|C|⌉₊, Nat.le_ceil _⟩
  refine ⟨3000 * (mvpoly_poly_coeff_le_lem_92 + cN + zmodDef_58 + 20), fun c hc => ?_⟩
  intro T Θ h η ϖ J o ε h_step_hyp_30626 R D z ℓ Hn matrix_linear_le_lem_2040 A h_step_hyp_5024 t k M m a h_log_height_hyp_12 hΘ h_eq_hyp_7168 h_eq_hyp_1070 h_tendsto_hyp_58 h_step_hyp_7972 hhk prop_fld_1940 h_mem_hyp_2636 h_le_hyp_6070 h_step_hyp_33804
    val_fld_6672 val_fld_6232 h_ne_zero_hyp_1776 h_step_hyp_27708 h_step_hyp_54902 h_le_hyp_1724 ho prop_fld_1244 hδ hε0 prop_fld_734 hM1 h_ne_zero_hyp_434 matrix_linear_eq_lem_13028 h_step_hyp_57702 h_le_hyp_6188 h_step_hyp_14068 h_step_hyp_16080 h_le_hyp_13276 h_step_hyp_634 h_le_hyp_3378 h_step_hyp_49210 h_le_hyp_1000 h_le_hyp_5696
    hA1 hA2 h_ne_zero_hyp_420 polynomial_rings_lt_lem_106 matrix_linear_eq_lem_2406
  have h_le_hyp_15204 : (mvpoly_poly_coeff_le_lem_92 + cN + zmodDef_58 + 20) * 3000 ≤ c := (Nat.mul_comm _ _).trans_le hc
  have hc1 : mvpoly_poly_coeff_le_lem_92 + cN + zmodDef_58 + 20 ≤ c := le_trans (Nat.le_mul_of_pos_right _ (by norm_num)) h_le_hyp_15204
  clear hc
  have h_le_hyp_4388 : (100 : ℝ) ≤ Θ := le_trans h_log_height_hyp_12 hΘ
  have h_le_hyp_10286 : (1 : ℝ) ≤ Θ := by linarith
  have h_le_hyp_6660 : (0 : ℝ) < Θ := by linarith
  have val_fld_2864 : 0 < T := lt_of_lt_of_le (pow_pos h_le_hyp_6660 c) h_eq_hyp_7168
  have h_step_hyp_8952 : ∀ j : ℕ, j ≤ c → Θ ^ j ≤ Θ ^ c := fun j hj => pow_le_pow_right₀ h_le_hyp_10286 hj
  have h_eq_hyp_6070 : ∀ j : ℕ, j + 4 ≤ c → 10 ^ 8 * Θ ^ j ≤ Θ ^ c := by
    intro j hj
    have e1 : (10 : ℝ) ^ 8 ≤ Θ ^ 4 := by
      calc (10 : ℝ) ^ 8 = 100 ^ 4 := by norm_num
        _ ≤ Θ ^ 4 := pow_le_pow_left₀ (by norm_num) h_le_hyp_4388 4
    calc (10 : ℝ) ^ 8 * Θ ^ j ≤ Θ ^ 4 * Θ ^ j := mul_le_mul_of_nonneg_right e1 (pow_nonneg h_le_hyp_6660.le _)
      _ = Θ ^ (j + 4) := by ring
      _ ≤ Θ ^ c := h_step_hyp_8952 _ hj
  set u := T ^ (1 / 3000 : ℝ) with h_step_hyp_27284
  have hu0 : 0 < u := Real.rpow_pos_of_pos val_fld_2864 _
  have h_nat_deg_hyp_74 : ∀ n : ℕ, u ^ n = T ^ ((n : ℝ) / 3000) := by
    intro n
    rw [h_step_hyp_27284, ← Real.rpow_natCast, ← Real.rpow_mul val_fld_2864.le]
    congr 1
    ring
  have h_step_hyp_98 : T = u ^ 3000 := by rw [h_nat_deg_hyp_74]; norm_num
  have h_step_hyp_54196 : T ^ (1 / 1000 : ℝ) = u ^ 3 := by rw [h_nat_deg_hyp_74]; norm_num
  have h_le_hyp_11280 : T ^ (1 / 100 : ℝ) = u ^ 30 := by rw [h_nat_deg_hyp_74]; norm_num
  have h_lt_hyp_26 : T ^ (-(1 / 300 : ℝ)) = (u ^ 10)⁻¹ := by rw [Real.rpow_neg val_fld_2864.le, h_nat_deg_hyp_74]; norm_num
  have h2 : T ^ (-(1 / 2 : ℝ)) = (u ^ 1500)⁻¹ := by rw [Real.rpow_neg val_fld_2864.le, h_nat_deg_hyp_74]; norm_num
  have h_step_hyp_36694 : Θ ^ (mvpoly_poly_coeff_le_lem_92 + cN + zmodDef_58 + 20) ≤ u := by
    have e1 : (Θ ^ (mvpoly_poly_coeff_le_lem_92 + cN + zmodDef_58 + 20)) ^ 3000 ≤ u ^ 3000 := by
      calc (Θ ^ (mvpoly_poly_coeff_le_lem_92 + cN + zmodDef_58 + 20)) ^ 3000 = Θ ^ ((mvpoly_poly_coeff_le_lem_92 + cN + zmodDef_58 + 20) * 3000) := (pow_mul Θ _ 3000).symm
        _ ≤ Θ ^ c := h_step_hyp_8952 _ h_le_hyp_15204
        _ ≤ T := h_eq_hyp_7168
        _ = u ^ 3000 := h_step_hyp_98
    exact (pow_le_pow_iff_left₀ (pow_nonneg h_le_hyp_6660.le _) hu0.le (by norm_num)).1 e1
  clear h_le_hyp_15204
  have h_le_hyp_8586 : Θ ≤ u := le_trans (le_self_pow₀ h_le_hyp_10286 (by omega)) h_step_hyp_36694
  have h_le_hyp_13306 : (100 : ℝ) ≤ u := le_trans h_le_hyp_4388 h_le_hyp_8586
  have hu1 : (1 : ℝ) ≤ u := by linarith
  have val_fld_5822 : (1 : ℝ) ≤ T := by rw [h_step_hyp_98]; exact one_le_pow₀ hu1
  have h_step_hyp_22974 : (4 : ℝ) ≤ u ^ 30 := le_trans (by norm_num) (le_trans h_le_hyp_13306 (le_self_pow₀ hu1 (by norm_num)))
  have matrix_linear_exists_lem_1318 : (0 : ℝ) < t := lt_of_lt_of_le (pow_pos val_fld_2864 c) h_tendsto_hyp_58
  have h_le_hyp_12134 : T ≤ (t : ℝ) := le_trans (by simpa using pow_le_pow_right₀ val_fld_5822 (by omega : 1 ≤ c)) h_tendsto_hyp_58
  have schemes_curves_mem_lem_272 : (1 : ℝ) ≤ k := by exact_mod_cast (by omega : 1 ≤ k)
  have hku : (k : ℝ) ≤ u ^ 3 := by rw [← h_step_hyp_54196]; exact h_mem_hyp_2636
  have h_le_hyp_13224 : (1 : ℝ) ≤ M := by exact_mod_cast hM1
  have h_det_hyp_42 : (M : ℝ) ≤ u ^ 3 := by
    rw [← h_step_hyp_54196]; exact le_trans (le_mul_of_one_le_right (by positivity) matrix_linear_eq_lem_13028) h_ne_zero_hyp_434
  have h_le_hyp_7630 : u ^ 3 ≤ T := by rw [h_step_hyp_98]; exact pow_le_pow_right₀ hu1 (by norm_num)
  have core_arithmetic_eq_lem_17526 : (k : ℝ) ≤ t := le_trans (le_trans hku h_le_hyp_7630) h_le_hyp_12134
  have infPlaceFinPlaceDiscrDef : 0 ≤ h := le_trans matrix_linear_exists_lem_1318.le h_step_hyp_7972
  set s := Real.sqrt (t : ℝ) with h_step_hyp_21154
  have primeSpectrumIdealPrimeDef : (t : ℝ) = s ^ 2 := (Real.sq_sqrt (NNReal.coe_nonneg t)).symm
  have hs : u ^ 3000 ≤ s := by
    rw [h_step_hyp_21154, ← h_step_hyp_98]
    calc T = Real.sqrt (T ^ 2) := (Real.sqrt_sq val_fld_2864.le).symm
      _ ≤ Real.sqrt t := Real.sqrt_le_sqrt (le_trans (pow_le_pow_right₀ val_fld_5822 (by omega)) h_tendsto_hyp_58)
  set abs_ne_zero_lem_140 := ⌊T ^ (1 / 100 : ℝ)⌋₊ with hkp
  have h_le_hyp_10168 : (abs_ne_zero_lem_140 : ℝ) ≤ u ^ 30 := by rw [hkp, h_le_hyp_11280]; exact Nat.floor_le (by positivity)
  have h_lt_hyp_1428 : u ^ 30 / 4 ≤ (abs_ne_zero_lem_140 : ℝ) := by
    have e := Nat.lt_floor_add_one (u ^ 30)
    rw [hkp, h_le_hyp_11280]
    linarith
  have h_step_hyp_33606 : (0 : ℝ) < abs_ne_zero_lem_140 := lt_of_lt_of_le (by positivity) h_lt_hyp_1428
  have h_le_hyp_6566 : (1 : ℝ) ≤ abs_ne_zero_lem_140 := by linarith
  have polynomial_rings_eq_lem_774 : (1 : ℝ) ≤ Θ ^ mvpoly_poly_coeff_le_lem_92 := one_le_pow₀ h_le_hyp_10286
  have h_eq_hyp_3954 : Θ ^ mvpoly_poly_coeff_le_lem_92 ≤ u := le_trans (pow_le_pow_right₀ h_le_hyp_10286 (by omega)) h_step_hyp_36694
  have h_le_hyp_2122 : Θ ^ mvpoly_poly_coeff_le_lem_92 * k * ϖ ≤ 1 := by
    calc Θ ^ mvpoly_poly_coeff_le_lem_92 * k * ϖ ≤ Θ ^ c * k * ϖ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (h_step_hyp_8952 _ (by omega)) (Nat.cast_nonneg _)) h_ne_zero_hyp_1776
      _ = k * Θ ^ c * ϖ := by ring
      _ ≤ 1 := h_step_hyp_54902
  have h32 : (t : ℝ) ^ ((3 : ℝ) / 2) = s ^ 3 := by
    rw [h_step_hyp_21154, Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (NNReal.coe_nonneg t)]
    norm_num
  set err := IsConvexMeasureExistsPred160 mvpoly_poly_coeff_le_lem_92 Θ M abs_ne_zero_lem_140 h ϖ t T with h_step_hyp_40224
  have h_sum_hyp_8 : err = Θ ^ mvpoly_poly_coeff_le_lem_92 * M * (abs_ne_zero_lem_140 * h * t * ϖ + h ^ 2 + M * abs_ne_zero_lem_140 ^ 2 * s ^ 3 + abs_ne_zero_lem_140 ^ 2 * t ^ 2 / T) := by
    rw [h_step_hyp_40224, IsConvexMeasureExistsPred160, h32]
  have h_step_hyp_51018 : 0 ≤ err := by
    rw [h_sum_hyp_8]
    apply mul_nonneg (mul_nonneg (pow_nonneg h_le_hyp_6660.le _) (Nat.cast_nonneg _))
    have a1 : 0 ≤ (abs_ne_zero_lem_140 : ℝ) * h * t * ϖ :=
      mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg abs_ne_zero_lem_140) infPlaceFinPlaceDiscrDef) matrix_linear_exists_lem_1318.le) h_ne_zero_hyp_1776
    have a3 : 0 ≤ (M : ℝ) * abs_ne_zero_lem_140 ^ 2 * s ^ 3 := mul_nonneg (by positivity) (pow_nonneg (Real.sqrt_nonneg _) 3)
    have polynomial_rings_le_lem_1128 : 0 ≤ (abs_ne_zero_lem_140 : ℝ) ^ 2 * t ^ 2 / T := div_nonneg (by positivity) val_fld_2864.le
    have a2 := sq_nonneg h
    linarith
  set w := Real.sqrt (err / abs_ne_zero_lem_140) with h_step_hyp_2108
  have hw0 : 0 ≤ w := Real.sqrt_nonneg _
  obtain ⟨val_fld_3716, val_fld_2744⟩ := sqrt_le_lem_130 (q := Θ ^ mvpoly_poly_coeff_le_lem_92) (u := u) (M := (M : ℝ)) (k := (k : ℝ)) (k' := (abs_ne_zero_lem_140 : ℝ))
    (T := T) (h := h) (ϖ := ϖ) (t := (t : ℝ)) (s := s) (pow_nonneg h_le_hyp_6660.le _) h_eq_hyp_3954 h_le_hyp_2122 h_ne_zero_hyp_1776 h_le_hyp_13306 h_le_hyp_13224 h_det_hyp_42
    schemes_curves_mem_lem_272 hku h_lt_hyp_1428 h_le_hyp_10168 h_step_hyp_98 infPlaceFinPlaceDiscrDef hhk primeSpectrumIdealPrimeDef hs
  rw [← h_sum_hyp_8, ← h_step_hyp_2108] at val_fld_3716 val_fld_2744
  set b : ℕ := max 1 ⌈w⌉₊ with h_step_hyp_47810
  have hb1 : 1 ≤ b := le_max_left _ _
  have polynomial_rings_eq_lem_496 : (0 : ℝ) < b := by exact_mod_cast (show 0 < b by omega)
  have h_step_hyp_9938 : (b : ℝ) ≠ 0 := polynomial_rings_eq_lem_496.ne'
  have h_step_hyp_29220 : (b : ℝ) ≤ w + 1 := by
    rw [h_step_hyp_47810, Nat.cast_max, Nat.cast_one]
    exact max_le (by linarith) (Nat.ceil_lt_add_one hw0).le
  have hbw : w ≤ b := by
    have e : (⌈w⌉₊ : ℝ) ≤ b := by exact_mod_cast (le_max_right 1 ⌈w⌉₊ : ⌈w⌉₊ ≤ b)
    exact le_trans (Nat.le_ceil w) e
  have h_sqrt_card_eq_hyp_2 := Real.sqrt_nonneg (M : ℝ)
  have h_sqrt_le_hyp_96 : Real.sqrt M ≤ Real.sqrt (M * z) :=
    Real.sqrt_le_sqrt (le_mul_of_one_le_right (Nat.cast_nonneg _) matrix_linear_eq_lem_13028)
  have h_card_le_hyp_332 : (1 : ℝ) ≤ Real.sqrt (M * z) := by
    have e := Real.sqrt_le_sqrt (one_le_mul_of_one_le_of_one_le h_le_hyp_13224 matrix_linear_eq_lem_13028)
    rwa [Real.sqrt_one] at e
  have h_sqrt_le_hyp_42 : (1 : ℝ) ≤ Real.sqrt (M * z) * ℓ := one_le_mul_of_one_le_of_one_le h_card_le_hyp_332 h_le_hyp_13276
  have h_sqrt_le_hyp_12 : Real.sqrt M ≤ 100 * Real.sqrt (M * z) * ℓ := by
    have := mul_le_mul_of_nonneg_left h_le_hyp_13276 (Real.sqrt_nonneg ((M : ℝ) * z))
    linarith
  have core_arithmetic_eq_lem_1284 : (1 : ℝ) ≤ t := le_trans val_fld_5822 h_le_hyp_12134
  have hbt : (b : ℝ) ≤ t * (100 * Real.sqrt (M * z) * ℓ + 1) := by
    have e := mul_le_mul_of_nonneg_left h_sqrt_le_hyp_12 matrix_linear_exists_lem_1318.le
    linarith
  set F := (t : ℝ) * (R + 100 * Real.sqrt (M * z) * ℓ + 5) with h_step_hyp_26032
  have hF0 : 0 ≤ F := by
    have := Real.sqrt_nonneg ((M : ℝ) * z)
    have : 0 ≤ R + 100 * Real.sqrt (M * z) * ℓ + 5 := by linarith only [h_step_hyp_14068, h_sqrt_le_hyp_42]
    exact mul_nonneg matrix_linear_exists_lem_1318.le this
  set R₀ : ℕ := b * ⌈F / b⌉₊ with h_step_hyp_12504
  have h_eq_hyp_4234 : (R₀ : ℝ) = b * ⌈F / b⌉₊ := by rw [h_step_hyp_12504, Nat.cast_mul]
  have h_step_hyp_46990 : F ≤ R₀ := by
    rw [h_eq_hyp_4234]
    calc F = b * (F / b) := by field_simp
      _ ≤ b * ⌈F / b⌉₊ := mul_le_mul_of_nonneg_left (Nat.le_ceil _) polynomial_rings_eq_lem_496.le
  have h_step_hyp_53930 : (R₀ : ℝ) ≤ F + b := by
    rw [h_eq_hyp_4234]
    have e := Nat.ceil_lt_add_one (div_nonneg hF0 polynomial_rings_eq_lem_496.le)
    calc (b : ℝ) * ⌈F / b⌉₊ ≤ b * (F / b + 1) := mul_le_mul_of_nonneg_left e.le polynomial_rings_eq_lem_496.le
      _ = F + b := by field_simp
  have h_sqrt_le_hyp_116 : (R₀ : ℝ) ≤ t * (R + 200 * Real.sqrt (M * z) * ℓ + 6) := by
    have : F + t * (100 * Real.sqrt (M * z) * ℓ + 1) = t * (R + 200 * Real.sqrt (M * z) * ℓ + 6) := by
      rw [h_step_hyp_26032]; ring
    linarith
  refine ⟨b, R₀, hb1, ⟨_, rfl⟩, h_step_hyp_46990, h_sqrt_le_hyp_116, ?_, ?_⟩
  · have h_eq_hyp_2992 : (R₀ : ℝ) / t ≤ R + 200 * Real.sqrt (M * z) * ℓ + 6 := by
      rw [div_le_iff₀ matrix_linear_exists_lem_1318]; linarith
    have h_le_hyp_1830 : o ≤ 1 := by
      have : T ^ (-(1 / 2 : ℝ)) ≤ 1 := by rw [h2]; exact inv_le_one_of_one_le₀ (one_le_pow₀ hu1)
      linarith
    have hδ1 : h_step_hyp_30626 ≤ 1 := le_trans hδ (inv_le_one_of_one_le₀ val_fld_5822)
    have h_step_hyp_5226 : 5 / (t : ℝ) ≤ 1 := by
      rw [div_le_one matrix_linear_exists_lem_1318]
      have : (100 : ℝ) ≤ T := le_trans h_le_hyp_13306 (by rw [h_step_hyp_98]; exact le_self_pow₀ hu1 (by norm_num))
      linarith
    linarith
  · intro h_step_hyp_36044 CoreArithmeticNs3758 η' S S' h_step_hyp_55892 h_eq_hyp_5872 h_subset_hyp_210 val_fld_128 polynomial_rings_le_of_mvpoly_poly_lem_152 complex_analytic_lt_lem_12 hle h_step_hyp_57186 h_step_hyp_9926
    have h_lt_hyp_976 : (0 : ℝ) < k * t := mul_pos (by linarith) matrix_linear_exists_lem_1318
    rw [div_le_iff₀ h_lt_hyp_976]
    have h_le_hyp_12958 : 1 ≤ k := by omega
    have h_step_hyp_49914 : ϖ ≤ 1 := by
      have e1 : (1 : ℝ) ≤ k * Θ ^ c := one_le_mul_of_one_le_of_one_le schemes_curves_mem_lem_272 (one_le_pow₀ h_le_hyp_10286)
      have e2 := mul_le_mul_of_nonneg_right e1 h_ne_zero_hyp_1776
      linarith
    have h_lt_hyp_260 : 0 < η := lt_of_lt_of_le (by rw [h2]; exact inv_pos.2 (pow_pos hu0 _)) h_le_hyp_6070
    have h_le_hyp_2850 : η ≤ 1 := le_trans h_step_hyp_33804 (Real.rpow_le_one_of_one_le_of_nonpos h_le_hyp_10286 (by simp))
    have h_le_hyp_6916 : (1 : ℝ) ≤ a := by exact_mod_cast polynomial_rings_lt_lem_106
    have h_ideal_hyp_156 : (a : ℝ) ≤ 2 := by exact_mod_cast matrix_linear_eq_lem_2406
    have h_eq_hyp_4444 := core_arithmetic_prop_lem_144 (c := c) (a := (a : ℝ)) h_le_hyp_12958 matrix_linear_exists_lem_1318 infPlaceFinPlaceDiscrDef hhk h_ne_zero_hyp_1776 h_step_hyp_49914 hε0 prop_fld_734 h_le_hyp_1000 h_le_hyp_5696 h_lt_hyp_260 h_le_hyp_2850 h_le_hyp_10286
      (h_eq_hyp_6070 (cN + 1) (by omega)) h_le_hyp_13224 h_le_hyp_6188 hA1 h_ne_zero_hyp_420 h_le_hyp_6916 h_ideal_hyp_156 val_fld_128 polynomial_rings_le_of_mvpoly_poly_lem_152 h_subset_hyp_210 complex_analytic_lt_lem_12 hle h_step_hyp_57186 h_step_hyp_9926
    have h_ne_zero_hyp_124 : (⌈Hn⌉₊ : ℝ) < Hn + 1 := Nat.ceil_lt_add_one (by linarith)
    have h_val_hyp_162 : Hn ≤ (⌈Hn⌉₊ : ℝ) := Nat.le_ceil Hn
    have h_lt_hyp_998 : (0 : ℝ) < 2 * ⌈Hn⌉₊ := by linarith
    have h_le_hyp_4022 : 0 ≤ Real.log (2 * ⌈Hn⌉₊) := Real.log_nonneg (by linarith)
    have h_log_eq_hyp_6 : Real.log 2 ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
      linarith
    have hL : Real.log (2 * ⌈Hn⌉₊) ≤ 2 * Θ := by
      have e1 : Real.log (2 * ⌈Hn⌉₊) ≤ Real.log (2 * (2 * Hn)) := Real.log_le_log h_lt_hyp_998 (by linarith)
      rw [Real.log_mul (x := 2) (y := 2 * Hn) (by norm_num) (ne_of_gt (by linarith))] at e1
      linarith
    have prop_fld_1538 : (0 : ℝ) ≤ M := Nat.cast_nonneg M
    have h_sqrt_hyp_6 : Real.sqrt (M : ℝ) ≤ M := sqrt_le_lem_156 h_le_hyp_13224
    have h_step_hyp_12692 : R ≤ Θ * Real.sqrt M := by
      have h_step_hyp_40234 : 0 < Real.sqrt (M : ℝ) := Real.sqrt_pos.2 (by linarith)
      have := (div_le_iff₀ h_step_hyp_40234).1 h_step_hyp_16080
      linarith
    have log_height_finrank_log_le_lem_8 : Real.sqrt z ≤ Θ := le_trans (sqrt_le_lem_156 matrix_linear_eq_lem_13028) h_step_hyp_57702
    have h_sqrt_hyp_76 : Real.sqrt (M * z) * ℓ ≤ Θ ^ 2 * Real.sqrt M := by
      rw [Real.sqrt_mul prop_fld_1538]
      have := mul_le_mul (mul_le_mul_of_nonneg_left log_height_finrank_log_le_lem_8 h_sqrt_card_eq_hyp_2) h_step_hyp_634 (by linarith) (mul_nonneg h_sqrt_card_eq_hyp_2 h_le_hyp_6660.le)
      have e : Real.sqrt (M : ℝ) * Θ * Θ = Θ ^ 2 * Real.sqrt M := by ring
      linarith
    have hρ : (R₀ : ℝ) ≤ 207 * Θ ^ 2 * Real.sqrt M * t := by
      have h_sqrt_le_hyp_82 : (1 : ℝ) ≤ Real.sqrt M := by
        have e := Real.sqrt_le_sqrt h_le_hyp_13224
        rwa [Real.sqrt_one] at e
      have h_le_hyp_2356 : (1 : ℝ) ≤ Θ ^ 2 := one_le_pow₀ h_le_hyp_10286
      have i0 : Θ * Real.sqrt M ≤ Θ ^ 2 * Real.sqrt M :=
        mul_le_mul_of_nonneg_right (le_self_pow₀ h_le_hyp_10286 (by norm_num)) h_sqrt_card_eq_hyp_2
      have core_arithmetic_le_lem_4728 : (1 : ℝ) ≤ Θ ^ 2 * Real.sqrt M := one_le_mul_of_one_le_of_one_le h_le_hyp_2356 h_sqrt_le_hyp_82
      have core_arithmetic_le_lem_2850 : R + 200 * Real.sqrt (M * z) * ℓ + 6 ≤ 207 * Θ ^ 2 * Real.sqrt M := by linarith
      have := mul_le_mul_of_nonneg_left core_arithmetic_le_lem_2850 matrix_linear_exists_lem_1318.le
      linarith
    have hτ : (R₀ : ℝ) * k ^ 2 * Real.log (2 * ⌈Hn⌉₊) ≤ 414 * Θ ^ 3 * Real.sqrt M * k ^ 2 * t := by
      have core_arithmetic_le_lem_4728 := mul_le_mul hρ hL h_le_hyp_4022 (by positivity)
      have core_arithmetic_le_lem_2850 := mul_le_mul_of_nonneg_left core_arithmetic_le_lem_4728 (sq_nonneg (k : ℝ))
      have e : (k : ℝ) ^ 2 * (207 * Θ ^ 2 * Real.sqrt M * t * (2 * Θ)) =
          414 * Θ ^ 3 * Real.sqrt M * k ^ 2 * t := by ring
      linarith
    have h_mem_hyp_2608 : 0 ≤ (t : ℝ) * (o + 3 * h_step_hyp_30626) + 4 + t * (ε + 9 * ϖ + 20 / T) * Real.sqrt M := by
      have := mul_nonneg matrix_linear_exists_lem_1318.le (by linarith : 0 ≤ o + 3 * h_step_hyp_30626)
      have h_le_hyp_11598 : 0 ≤ 20 / T := div_nonneg (by norm_num) val_fld_2864.le
      have := mul_nonneg (mul_nonneg matrix_linear_exists_lem_1318.le (by linarith : 0 ≤ ε + 9 * ϖ + 20 / T)) h_sqrt_card_eq_hyp_2
      linarith
    have he₁ : Real.sqrt err / abs_ne_zero_lem_140 ≤ w := by
      rw [h_step_hyp_2108, Real.sqrt_div h_step_hyp_51018]
      exact div_le_div_of_nonneg_left (Real.sqrt_nonneg _) (Real.sqrt_pos.2 h_step_hyp_33606) (sqrt_le_lem_156 h_le_hyp_6566)
    have he₂ : err / (abs_ne_zero_lem_140 * b) ≤ w := by
      have e1 : err / (abs_ne_zero_lem_140 * b) = w ^ 2 / b := by
        rw [h_step_hyp_2108, Real.sq_sqrt (div_nonneg h_step_hyp_51018 h_step_hyp_33606.le), div_div]
      rw [e1, div_le_iff₀ polynomial_rings_eq_lem_496]
      have := mul_le_mul_of_nonneg_left hbw hw0
      linarith
    have hV0 : 0 ≤ T ^ (-(1 / 300 : ℝ)) := by rw [h_lt_hyp_26]; exact inv_nonneg.2 (pow_nonneg hu0.le _)
    have h_step_hyp_13546 : ∀ n : ℕ, 10 ≤ n → (u ^ n)⁻¹ ≤ T ^ (-(1 / 300 : ℝ)) := fun n hn => by
      rw [h_lt_hyp_26]; exact inv_anti₀ (pow_pos hu0 10) (pow_le_pow_right₀ hu1 hn)
    have h_mem_hyp_1504 : o + 3 * h_step_hyp_30626 ≤ 4 * T ^ (-(1 / 300 : ℝ)) := by
      have core_arithmetic_le_lem_4728 : o ≤ T ^ (-(1 / 300 : ℝ)) := le_trans (by rw [← h2]; exact ho) (h_step_hyp_13546 1500 (by norm_num))
      have core_arithmetic_le_lem_2850 : h_step_hyp_30626 ≤ T ^ (-(1 / 300 : ℝ)) := le_trans (by rw [← h_step_hyp_98]; exact hδ) (h_step_hyp_13546 3000 (by norm_num))
      linarith
    have h_val_lt_hyp_40 : 20 / T ≤ 20 * T ^ (-(1 / 300 : ℝ)) := by
      have e : T⁻¹ ≤ T ^ (-(1 / 300 : ℝ)) := by
        calc T⁻¹ = (u ^ 3000)⁻¹ := by rw [← h_step_hyp_98]
          _ ≤ _ := h_step_hyp_13546 3000 (by norm_num)
      rw [div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_left e (by norm_num)
    have h_sqrt_le_hyp_70 : ϖ ≤ Real.sqrt ϖ := sqrt_le_lem_26 h_ne_zero_hyp_1776 h_step_hyp_49914
    have h_le_hyp_14512 : 0 ≤ η ^ (1 / 4 : ℝ) := Real.rpow_nonneg h_lt_hyp_260.le _
    have hso := Real.sqrt_nonneg matrix_linear_le_lem_2040
    have h_step_hyp_4904 : 0 ≤ ε + Real.sqrt ϖ + η ^ (1 / 4 : ℝ) + Real.sqrt matrix_linear_le_lem_2040 := by
      have := Real.sqrt_nonneg ϖ
      linarith
    have h_le_hyp_1948 : ε + 9 * ϖ ≤ 9 * (ε + Real.sqrt ϖ + η ^ (1 / 4 : ℝ) + Real.sqrt matrix_linear_le_lem_2040) := by linarith
    have h_sqrt_hyp_46 : Real.sqrt (k * (k * t) * h * ϖ) = k * Real.sqrt (t * h * ϖ) := by
      rw [show (k : ℝ) * (k * t) * h * ϖ = k ^ 2 * (t * h * ϖ) by ring, Real.sqrt_mul (sq_nonneg _),
        Real.sqrt_sq (Nat.cast_nonneg _)]
    have h_eq_hyp_1022 : ((k : ℝ) * t + h) / u ^ 10 = (k * t + h) * T ^ (-(1 / 300 : ℝ)) := by
      rw [h_lt_hyp_26, div_eq_mul_inv]
    have h_le_hyp_4234 : (k : ℝ) * Real.sqrt M * w ≤ Real.sqrt (Θ ^ mvpoly_poly_coeff_le_lem_92) * M *
        (Real.sqrt (k * (k * t) * h * ϖ) + 2 * ((k * t + h) * T ^ (-(1 / 300 : ℝ)))) := by
      rw [h_sqrt_hyp_46, ← h_eq_hyp_1022]
      exact val_fld_2744
    have h_step_hyp_9322 := sqrt_prop_lem_4 h_le_hyp_12958 matrix_linear_exists_lem_1318 infPlaceFinPlaceDiscrDef h_le_hyp_13224 h_le_hyp_10286 core_arithmetic_eq_lem_17526 hw0 hV0 h_le_hyp_1724 prop_fld_1244 h_mem_hyp_1504 h_val_lt_hyp_40 h_le_hyp_1948 h_step_hyp_4904 h_le_hyp_4234
    have h_le_hyp_9508 : 0 ≤ ((k : ℝ) * t + h) * T ^ (-(1 / 300 : ℝ)) :=
      mul_nonneg (add_nonneg (mul_nonneg (Nat.cast_nonneg _) matrix_linear_exists_lem_1318.le) infPlaceFinPlaceDiscrDef) hV0
    have h_eq_hyp_7568 := core_arithmetic_prop_of_sqrt_lem (c := c) h_le_hyp_12958 matrix_linear_exists_lem_1318 h_le_hyp_6660 prop_fld_1538 (Nat.cast_nonneg R₀) h_le_hyp_4022 h_mem_hyp_2608 hw0 he₁ he₂ h_step_hyp_29220 hτ h_step_hyp_9322 h_step_hyp_4904
      (Real.sqrt_nonneg _) h_le_hyp_9508 (h_eq_hyp_6070 (mvpoly_poly_coeff_le_lem_92 + 3) (by omega))
    have h_le_hyp_9172 : C ≤ Θ ^ zmodDef_58 := by
      have e1 := one_add_mul_le_pow (show (-2 : ℝ) ≤ Θ - 1 by linarith) zmodDef_58
      rw [show (1 : ℝ) + (Θ - 1) = Θ by ring] at e1
      have e2 : (0 : ℝ) ≤ zmodDef_58 := Nat.cast_nonneg zmodDef_58
      have matrix_linear_eq_lem_9940 := mul_le_mul_of_nonneg_left (show (1 : ℝ) ≤ Θ - 1 by linarith) e2
      linarith [le_abs_self C]
    have val_fld_1424 : (1 : ℝ) ≤ F := by
      rw [h_step_hyp_26032]
      have := mul_le_mul_of_nonneg_left (show (1 : ℝ) ≤ R + 100 * Real.sqrt (M * z) * ℓ + 5 by linarith) matrix_linear_exists_lem_1318.le
      linarith
    have hs1 : (1 : ℝ) ≤ s := le_trans (one_le_pow₀ hu1) hs
    have matrix_linear_exists_of_surj_lem : (k : ℝ) ≤ s := le_trans (le_trans hku (pow_le_pow_right₀ hu1 (by norm_num))) hs
    have h_step_hyp_39216 : (k : ℝ) * (2 * (207 * Θ ^ 2 * Real.sqrt M)) ≤ t := by
      have a1 : Θ ^ 2 ≤ u ^ 2 := pow_le_pow_left₀ h_le_hyp_6660.le h_le_hyp_8586 2
      have a2 : Real.sqrt M ≤ u ^ 3 := le_trans h_sqrt_hyp_6 h_det_hyp_42
      have a3 : (414 : ℝ) ≤ u ^ 2 := le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) h_le_hyp_13306 2)
      have polynomial_rings_le_lem_1128 : u ^ 10 ≤ T := by rw [h_step_hyp_98]; exact pow_le_pow_right₀ hu1 (by norm_num)
      have hu2 : (0 : ℝ) ≤ u ^ 2 := sq_nonneg u
      have hu3 : (0 : ℝ) ≤ u ^ 3 := pow_nonneg hu0.le 3
      calc (k : ℝ) * (2 * (207 * Θ ^ 2 * Real.sqrt M)) = 414 * (k * Θ ^ 2 * Real.sqrt M) := by ring
        _ ≤ u ^ 2 * (u ^ 3 * u ^ 2 * u ^ 3) :=
          mul_le_mul a3 (mul_le_mul (mul_le_mul hku a1 (sq_nonneg _) hu3) a2 h_sqrt_card_eq_hyp_2
            (mul_nonneg hu3 hu2)) (by positivity) hu2
        _ = u ^ 10 := by ring
        _ ≤ T := polynomial_rings_le_lem_1128
        _ ≤ t := h_le_hyp_12134
    obtain ⟨val_fld_4420, val_fld_1586⟩ := core_arithmetic_prop_of_log_sqrt_lem (c := c) (C := C) (a := (a : ℝ)) (H := (⌈Hn⌉₊ : ℝ)) h_le_hyp_12958 matrix_linear_exists_lem_1318 primeSpectrumIdealPrimeDef hs1 matrix_linear_exists_of_surj_lem
      h_le_hyp_4388 h_le_hyp_13224 h_le_hyp_9172 (h_eq_hyp_6070 (zmodDef_58 + 3) (by omega)) (h_eq_hyp_6070 (zmodDef_58 + 5) (by omega)) (le_trans hku h_le_hyp_7630) hΘ hρ
      (le_trans val_fld_1424 h_step_hyp_46990) h_le_hyp_6916 h_ideal_hyp_156 (by linarith) hL h_step_hyp_39216
    have h_le_hyp_2010 : ((2 * R₀ : ℕ) : ℝ) = 2 * R₀ := by rw [Nat.cast_mul, Nat.cast_ofNat]
    rw [h_le_hyp_2010]
    have h_log_hyp_480 : (D + h_step_hyp_55892 + A * h * h_step_hyp_5024 * Real.log a + M * Θ ^ c * (k * t * (ε + Real.sqrt ϖ +
        η ^ (1 / 4 : ℝ) + Real.sqrt matrix_linear_le_lem_2040) + t + Real.sqrt (k * (k * t) * h * ϖ) +
        (k * t + h) * T ^ (-(1 / 300 : ℝ)))) * (k * t) =
        k * t * (D + h_step_hyp_55892) + k * t * (A * h * h_step_hyp_5024 * Real.log a) +
          k * t * (M * Θ ^ c * (k * t * (ε + Real.sqrt ϖ + η ^ (1 / 4 : ℝ) + Real.sqrt matrix_linear_le_lem_2040))) / 2 +
          k * t * (Θ ^ c * (M * (k * t * (ε + Real.sqrt ϖ + η ^ (1 / 4 : ℝ) + Real.sqrt matrix_linear_le_lem_2040) / 2 + t / 2 +
            Real.sqrt (k * (k * t) * h * ϖ) + (k * t + h) * T ^ (-(1 / 300 : ℝ))))) +
          k * t * (M * Θ ^ c * t) / 4 + k * t * (M * Θ ^ c * t) / 4 := by ring
    rw [h_log_hyp_480]
    linarith only [h_eq_hyp_5872, h_eq_hyp_4444, h_eq_hyp_7568, val_fld_4420, val_fld_1586]

end ArtinDedekindLSeries.CoreArithmeticNs2200.ConvexMeasureNs1734
