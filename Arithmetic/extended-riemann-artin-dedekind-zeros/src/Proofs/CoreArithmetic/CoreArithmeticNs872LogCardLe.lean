module

public import Proofs.CoreArithmetic.CoreArithmeticNs872CoreArithmeticLe
public import Proofs.CoreArithmetic.CoreArithmeticNs872CoreArithmetic1774
public import Proofs.ConvexMeasure.CoreArithmeticNs2200ConvexMeasureEq
public import Proofs.CombinatoricsGraph.CoreArithmeticNs872CombinatoricsGraphEq
public import Proofs.ConvexMeasure.CoreArithmeticNs2200Mono

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.CutOutInWeight.CoreArithmeticNs872

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.PolynomialRingsNs52 ArtinDedekindLSeries.CoreArithmeticNs2200

set_option maxHeartbeats 800000 in
theorem log_card_le_lem_268 (hH : IsExpGaloisExistsPred) : ∃ h_step_hyp_17068 C₀ : ℕ, ∃ C : ℝ, 1 ≤ C ∧ ∀ ce : ℕ, h_step_hyp_17068 ≤ ce → ∃ c : ℕ, ∀ {B x h_step_hyp_47426 Θ : ℝ} {w : AnalyticZeroFree.CombinatoricsGraphNs232} {sc : CoreArithmeticNs3364} {h η : ℝ}
    {σ : Type} [Fintype σ] [DecidableEq σ] [Nonempty σ]
    {P : σ → AbelianHeightsNs136} {m : ℕ} {f : σ → ℕ} {D R o ε : ℝ} (N : ℕ),
    1 ≤ x → MatrixLinearNs1402 ce c C₀ B x h_step_hyp_47426 Θ sc h η (Fintype.card σ) →
    0 ≤ R → R ≤ Θ → 0 ≤ D → D ≤ h * Θ → 0 ≤ o → o ≤ sc.T ^ (-(1 / 2 : ℝ)) → m ≤ sc.n →
    (∀ α, (f α : ℝ) * Real.log 2 ≤ h_step_hyp_47426) → 0 ≤ ε → ε ≤ 1 → (∀ α, (P α).ConvexMeasureSitesNs2 m 0 (TensorLiouvilleNs168.logDef_38 η)) →
    (∀ α, 5 * sc.n ≤ f α) → Θ ^ 2 ≤ N → (N : ℝ) ≤ sc.T ^ (1 / 2000 : ℝ) → (100 * Real.log sc.T) ^ 2 ≤ sc.n →
    AbelianHeightsNs16 w sc h η P (fun α => 2 ^ f α) D R o ε →
    Nonempty (AbelianHeightsNs16 w sc h η (fun p : Fin N × σ => P p.2) (fun p : Fin N × σ => 2 ^ f p.2) (N * D + h)
      (sc.n * Real.sqrt (N * Fintype.card σ)) (Real.sqrt N * o + sc.T ^ (-(9 / 10 : ℝ))) (ε + η)) := by
  obtain ⟨cm, MatrixLinearNs2814⟩ := CoreArithmeticNs2200.log_card_le_lem_4
  obtain ⟨h_step_hyp_53090, C₁, ArtinGaloisNs2926, -, Hn⟩ := sqrt_le_of_log_card_lem hH
  obtain ⟨h_step_hyp_60790, C₂, CoreArithmeticNs1650⟩ := log_le_lem_1588 hH
  obtain ⟨h_step_hyp_46334, IsDiffOnDiffNormMemPred⟩ := core_arithmetic_le_lem_4942 (cm + 200)
  refine ⟨max h_step_hyp_53090 (max h_step_hyp_60790 h_step_hyp_46334), max C₁ (max C₂ (cm + 200)), 1, le_rfl, fun ce hce => ?_⟩
  obtain ⟨c₁, h_step_hyp_32478⟩ := Hn ce (le_trans (le_max_left _ _) hce)
  obtain ⟨c₂, h_step_hyp_940⟩ := CoreArithmeticNs1650 ce (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hce)
  obtain ⟨c₃, h_step_hyp_39720⟩ := IsDiffOnDiffNormMemPred ce (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hce)
  refine ⟨max (max c₁ c₂) (max c₃ (cm + 201)), ?_⟩
  intro B x h_step_hyp_47426 Θ w sc h η σ _ _ _ P m f D R o ε N hx hS h_step_hyp_14068 h_step_hyp_12692 hD0 h_eq_hyp_6942 h_le_hyp_1724 h_le_hyp_14604 hmn hf hε0 prop_fld_734 hP matrix_eq_lem_224 h_le_hyp_13366 h_step_hyp_44056
    h_le_hyp_7124 s
  have hc1 : c₁ ≤ max (max c₁ c₂) (max c₃ (cm + 201)) := (le_max_left c₁ c₂).trans (le_max_left _ _)
  have norm_le_lem_26 : c₂ ≤ max (max c₁ c₂) (max c₃ (cm + 201)) := (le_max_right c₁ c₂).trans (le_max_left _ _)
  have hc3 : c₃ ≤ max (max c₁ c₂) (max c₃ (cm + 201)) := (le_max_left c₃ _).trans (le_max_right _ _)
  have h_eq_hyp_1426 : cm + 201 ≤ max (max c₁ c₂) (max c₃ (cm + 201)) := (le_max_right c₃ _).trans (le_max_right _ _)
  have val_fld_5610 : C₁ ≤ max C₁ (max C₂ (cm + 200)) := le_max_left _ _
  have val_fld_1540 : C₂ ≤ max C₁ (max C₂ (cm + 200)) := (le_max_left _ _).trans (le_max_right _ _)
  have val_fld_1626 : cm + 200 ≤ max C₁ (max C₂ (cm + 200)) := (le_max_right _ _).trans (le_max_right _ _)
  have hSn := MatrixLinearNs1402.mono hx hc1 val_fld_5610 le_rfl hS
  have h_mem_hyp_4196 := MatrixLinearNs1402.mono hx norm_le_lem_26 val_fld_1540 le_rfl hS
  have h_finite_hyp_88 := MatrixLinearNs1402.mono hx hc3 val_fld_1626 le_rfl hS
  obtain ⟨polynomial_rings_exists_lem_300, he, -, -, -, env, rat, h_sum_hyp_8, prop_fld_1586, h_eq_hyp_1070⟩ := h_step_hyp_39720 hx h_finite_hyp_88
  have val_fld_5822 : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) sc.artin_galois_le_lem_1846
  have val_fld_2864 : (0 : ℝ) < sc.T := by linarith
  have h_le_hyp_4022 : 0 ≤ Real.log sc.T := Real.log_nonneg val_fld_5822
  have h_log_le_hyp_318 : Real.log sc.T ≤ h_step_hyp_47426 := env.log_le_lem_1572
  have h_le_hyp_4388 : (100 : ℝ) ≤ Θ := hS.step.ge
  have h_le_hyp_4684 : (100 : ℝ) ≤ h_step_hyp_47426 := hS.prop_fld_1494
  have h_le_hyp_1522 : h_step_hyp_47426 ≤ Θ := hS.prop_fld_430
  have h_card_le_hyp_364 : (Fintype.card σ : ℝ) ≤ Θ := hS.step.names
  have hn2 : 2 ≤ sc.n := hS.step.prop_fld_2204
  have h_le_hyp_10286 : (1 : ℝ) ≤ Θ := by linarith
  have h_step_hyp_58010 : sc.T ^ (1 / 1000 : ℝ) ≤ sc.T := by
    simpa using Real.rpow_le_rpow_of_exponent_le val_fld_5822 (show (1 / 1000 : ℝ) ≤ 1 by norm_num)
  have h_le_hyp_2288 : sc.T ^ (1 / 2000 : ℝ) ≤ sc.T := by
    simpa using Real.rpow_le_rpow_of_exponent_le val_fld_5822 (show (1 / 2000 : ℝ) ≤ 1 by norm_num)
  have hV : Θ ^ (cm + 200) ≤ sc.T ^ (1 / 1000 : ℝ) :=
    prop_fld_1586.trans (Real.rpow_le_rpow_of_exponent_le val_fld_5822 (by norm_num))
  have h_mem_hyp_3372 : Θ ^ (cm + 200) ≤ sc.T := hV.trans h_step_hyp_58010
  have h_le_hyp_13736 : Θ ^ 6 ≤ Θ ^ (cm + 200) := pow_le_pow_right₀ h_le_hyp_10286 (by omega)
  have h_le_hyp_2356 : Θ ^ 2 ≤ Θ ^ (cm + 200) := pow_le_pow_right₀ h_le_hyp_10286 (by omega)
  have h_norm_sum_le_hyp_6 : 2 * Θ ≤ Θ ^ 2 := by
    have := mul_le_mul_of_nonneg_right (by linarith : (2 : ℝ) ≤ Θ) (by linarith : (0 : ℝ) ≤ Θ)
    linarith
  have h_step_hyp_48100 : (10 : ℝ) ^ 10 * Θ ≤ Θ ^ 6 := by
    have h5 : (100 : ℝ) ^ 5 ≤ Θ ^ 5 := pow_le_pow_left₀ (by norm_num) h_le_hyp_4388 5
    have core_arithmetic_eq_lem_23628 := mul_le_mul_of_nonneg_right h5 (by linarith : (0 : ℝ) ≤ Θ)
    linarith
  have h_eq_hyp_6070 : ((cm : ℝ) + 130) * Θ ≤ Θ ^ (cm + 200) := by
    have h1 : ((cm + 130 : ℕ) : ℝ) < (2 : ℝ) ^ (cm + 130) := by exact_mod_cast Nat.lt_two_pow_self
    have h2 : (2 : ℝ) ^ (cm + 130) ≤ Θ ^ (cm + 130) := pow_le_pow_left₀ (by norm_num) (by linarith) _
    have h3 : Θ ^ (cm + 130) * Θ ≤ Θ ^ (cm + 200) := by
      rw [← pow_succ]
      exact pow_le_pow_right₀ h_le_hyp_10286 (by omega)
    push_cast at h1
    have h4 := mul_le_mul_of_nonneg_right (h1.le.trans h2) (by linarith : (0 : ℝ) ≤ Θ)
    linarith
  have hV4 : 4 * Θ ^ (cm + 200) ≤ sc.T := by
    have h1 : Θ ^ (cm + 200 + 1) ≤ Θ ^ (max (max c₁ c₂) (max c₃ (cm + 201))) := pow_le_pow_right₀ h_le_hyp_10286 h_eq_hyp_1426
    have h2 := hS.step.pow_le
    rw [pow_succ] at h1
    have h3 := mul_le_mul_of_nonneg_left (by linarith : (4 : ℝ) ≤ Θ) (by positivity : (0 : ℝ) ≤ Θ ^ (cm + 200))
    linarith
  have val_fld_4958 : ((cm : ℝ) + 100) * h_step_hyp_47426 + 30 * Real.log sc.T ≤ Θ ^ (cm + 200) := by
    have := mul_le_mul_of_nonneg_left h_le_hyp_1522 (by positivity : (0 : ℝ) ≤ (cm : ℝ) + 130)
    linarith
  obtain ⟨sup, deriv_card_coeff_prop_lem⟩ := h_step_hyp_940 (w := w) (U := ((cm : ℝ) + 100) * h_step_hyp_47426 + 30 * Real.log sc.T) hx h_mem_hyp_4196 hmn (by linarith)
  have hlq : ∀ α, Real.log ((2 ^ f α : ℕ) : ℝ) = f α * Real.log 2 := fun α => by
    rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
  have h_step_hyp_57614 : ∀ α, 5 * (sc.n : ℝ) * Real.log 2 ≤ Real.log ((2 ^ f α : ℕ) : ℝ) := fun α => by
    rw [hlq]
    have : (5 * sc.n : ℝ) ≤ f α := by exact_mod_cast matrix_eq_lem_224 α
    exact mul_le_mul_of_nonneg_right this (Real.log_nonneg (by norm_num))
  have hqz : ∀ α, Real.log ((2 ^ f α : ℕ) : ℝ) ≤ h_step_hyp_47426 := fun α => by rw [hlq]; exact hf α
  have h_le_hyp_11728 : ∀ α, Real.log ((2 ^ f α : ℕ) : ℝ) ≤ Θ := fun α => (hqz α).trans h_le_hyp_1522
  have h_step_hyp_45820 : (Fintype.card σ : ℝ) * h_step_hyp_47426 ≤ Θ ^ 2 := by
    have := mul_le_mul h_card_le_hyp_364 h_le_hyp_1522 (by linarith) (by linarith)
    linarith
  have h_step_hyp_25610 : (Fintype.card σ : ℝ) * h_step_hyp_47426 ≤ sc.T ^ (1 / 1000 : ℝ) := h_step_hyp_45820.trans (h_le_hyp_2356.trans hV)
  have h_step_hyp_26376 : sc.T ≤ sc.T ^ 2 := by
    have := mul_le_mul_of_nonneg_left val_fld_5822 val_fld_2864.le
    linarith
  have core_arithmetic_exists_lem_758 : (10 : ℝ) ^ 10 * Θ ≤ sc.T := h_step_hyp_48100.trans (h_le_hyp_13736.trans h_mem_hyp_3372)
  have infPlaceFinPlaceDiscrDef : 0 < h := lt_of_lt_of_le (pow_pos val_fld_2864 _) h_eq_hyp_1070
  have h_mem_hyp_3828 : D ≤ h * sc.T ^ 2 / 10 ^ 10 := by
    rw [le_div_iff₀ (by positivity)]
    have := mul_le_mul_of_nonneg_left (core_arithmetic_exists_lem_758.trans h_step_hyp_26376) infPlaceFinPlaceDiscrDef.le
    have := mul_le_mul_of_nonneg_right h_eq_hyp_6942 (by norm_num : (0 : ℝ) ≤ 10 ^ 10)
    linarith
  have log_le_fld_16 : (N : ℝ) ≤ sc.T := h_step_hyp_44056.trans h_le_hyp_2288
  have h_le_hyp_12598 : N * D ≤ h * sc.T ^ 2 / 10 ^ 10 := by
    rw [le_div_iff₀ (by positivity)]
    have h1 := mul_le_mul log_le_fld_16 h_eq_hyp_6942 hD0 val_fld_2864.le
    have h2 := mul_le_mul_of_nonneg_left core_arithmetic_exists_lem_758 (mul_nonneg val_fld_2864.le infPlaceFinPlaceDiscrDef.le)
    have h3 := mul_le_mul_of_nonneg_right h1 (by norm_num : (0 : ℝ) ≤ 10 ^ 10)
    linarith
  have hN1 : (1 : ℝ) ≤ N := by linarith
  have abs_eq_lem_1044 : 0 ≤ (cm : ℝ) * h_step_hyp_47426 := by positivity
  have h_le_hyp_2216 := mul_le_mul_of_nonneg_left h_log_le_hyp_318 (Nat.cast_nonneg cm : (0 : ℝ) ≤ cm)
  have h_le_hyp_15186 : (sc.n : ℝ) * Real.log sc.Y ≤ h_step_hyp_47426 := hS.coreArithmeticDef_1150
  have h_le_hyp_10300 : R ^ 2 ≤ N := (pow_le_pow_left₀ h_step_hyp_14068 h_step_hyp_12692 2).trans h_le_hyp_13366
  have hσ1 : (1 : ℝ) ≤ Fintype.card σ := by exact_mod_cast Fintype.card_pos
  have hb1 : 1 ≤ Real.sqrt (Fintype.card σ) := Real.one_le_sqrt.mpr hσ1
  have h_le_hyp_8874 : 1 ≤ (Real.sqrt sc.n + ε + 1) * Real.sqrt (Fintype.card σ) + o := by
    have := one_le_mul_of_one_le_of_one_le (by linarith [Real.sqrt_nonneg (sc.n : ℝ)] :
      (1 : ℝ) ≤ Real.sqrt sc.n + ε + 1) hb1
    linarith
  have h_step_hyp_16176 := h_step_hyp_32478 (q := fun α => 2 ^ f α) hx hSn hmn hP h_le_hyp_11728 h_le_hyp_1724 h_le_hyp_14604 hε0 s
  have matrix_linear_eq_zero_lem_1192 : sc.e ≤ (sc.T ^ cm)⁻¹ := he.trans (inv_anti₀ (by positivity) (pow_le_pow_right₀ val_fld_5822 (by omega)))
  obtain ⟨s', -, -⟩ := MatrixLinearNs2814 (w := w) (sc := sc) (h := h) (η := η) (m := m) (k₀ := 0) (k₁ := TensorLiouvilleNs168.logDef_38 η)
    (lo := 3 * sc.n * Real.log sc.Y) (U := ((cm : ℝ) + 100) * h_step_hyp_47426) (zc := 5 * sc.n * Real.log 2) (z := h_step_hyp_47426)
    (σ := σ) (P := P) (q := fun α => 2 ^ f α) (D := D) (R := R) (o := o) (ε := ε) (S := h * sc.T ^ 2)
    (S₁ := sc.T) (h_step_hyp_30626 := sc.T⁻¹) N (ν := (Real.sqrt sc.n + ε + 1) * Real.sqrt (Fintype.card σ)) polynomial_rings_exists_lem_300 matrix_linear_eq_zero_lem_1192 sup hP h_step_hyp_57614
    hqz (by linarith) h_step_hyp_25610 rat (by linarith) (h_step_hyp_25610.trans h_step_hyp_58010) h_mem_hyp_3828
    (fun α => by have := hqz α; linarith) (by linarith) deriv_card_coeff_prop_lem (by linarith) (by exact_mod_cast hN1) log_le_fld_16
    h_le_hyp_12598 h_le_hyp_10300 h_le_hyp_8874 (by exact_mod_cast hσ1) s h_step_hyp_16176
  have h_log_hyp_372 : Real.log (h * sc.T ^ 2) ≤ 2 * Θ := by
    rw [show h * sc.T ^ 2 = (h * sc.T) * sc.T by ring, Real.log_mul (by positivity) val_fld_2864.ne']
    linarith [hS.hT]
  have hD' : N * D + sc.T ^ 5 * Real.log (h * sc.T ^ 2) ≤ N * D + h := by
    have core_arithmetic_eq_lem_23628 : sc.T ^ 6 ≤ sc.T ^ (cm + 200) := pow_le_pow_right₀ val_fld_5822 (by omega)
    have h7 : sc.T ^ 5 * Real.log (h * sc.T ^ 2) ≤ sc.T ^ 5 * sc.T :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have h_dvd_hyp_98 : sc.T ^ 5 * sc.T = sc.T ^ 6 := by ring
    linarith
  have h_le_hyp_11530 : o ≤ 1 := h_le_hyp_14604.trans (Real.rpow_le_one_of_one_le_of_nonpos val_fld_5822 (by norm_num))
  have hR' : 10 * Real.sqrt N * ((Real.sqrt sc.n + ε + 1) * Real.sqrt (Fintype.card σ) + o + 1) *
      Real.log sc.T ≤ sc.n * Real.sqrt (N * Fintype.card σ) := by
    rw [Real.sqrt_mul (Nat.cast_nonneg N)]
    have h_le_hyp_4912 : (2 : ℝ) ≤ sc.n := by exact_mod_cast hn2
    have matrix_linear_eq_lem_2406 : Real.sqrt sc.n ^ 2 = sc.n := Real.sq_sqrt (by positivity)
    have ha0 : 0 ≤ Real.sqrt sc.n := Real.sqrt_nonneg _
    have polynomial_rings_lt_lem_106 : 1 ≤ Real.sqrt sc.n := Real.one_le_sqrt.mpr (by linarith)
    have h_lt_hyp_154 : 100 * Real.log sc.T ≤ Real.sqrt sc.n := (le_abs_self _).trans (Real.abs_le_sqrt h_le_hyp_7124)
    have polynomial_rings_eq_lem_496 : 0 ≤ Real.sqrt (Fintype.card σ) := Real.sqrt_nonneg _
    have val_fld_4070 : 0 ≤ Real.sqrt N := Real.sqrt_nonneg _
    have h_norm_hyp_96 := mul_le_mul_of_nonneg_right prop_fld_734 polynomial_rings_eq_lem_496
    have h_step_hyp_42862 : (Real.sqrt sc.n + ε + 1) * Real.sqrt (Fintype.card σ) + o + 1 ≤
        (Real.sqrt sc.n + 4) * Real.sqrt (Fintype.card σ) := by linarith
    have schemes_curves_mem_lem_272 := mul_le_mul_of_nonneg_left h_lt_hyp_154 ha0
    have core_arithmetic_eq_lem_1694 := mul_le_mul_of_nonneg_left polynomial_rings_lt_lem_106 ha0
    have h_eq_hyp_322 : 10 * (Real.sqrt sc.n + 4) * Real.log sc.T ≤ sc.n := by linarith
    have h1 := mul_le_mul_of_nonneg_right h_step_hyp_42862 h_le_hyp_4022
    have h2 := mul_le_mul_of_nonneg_left h_eq_hyp_322 polynomial_rings_eq_lem_496
    have h3 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 (by norm_num : (0 : ℝ) ≤ 10)) val_fld_4070
    have h4 := mul_le_mul_of_nonneg_left h2 val_fld_4070
    linarith
  have ho' : Real.sqrt N * o + 1 / sc.T ≤ Real.sqrt N * o + sc.T ^ (-(9 / 10 : ℝ)) := by
    have : 1 / sc.T ≤ sc.T ^ (-(9 / 10 : ℝ)) := by
      rw [one_div, ← Real.rpow_neg_one]
      exact Real.rpow_le_rpow_of_exponent_le val_fld_5822 (by norm_num)
    linarith
  have hε' : ε + CoreArithmeticNs2200.o₁ sc ≤ ε + η := by
    have h_lt_hyp_1430 : ConvexMeasureNs1482.tendstoDef sc 5 ≤ ConvexMeasureNs1482.tendstoDef sc 9 := by
      unfold ConvexMeasureNs1482.tendstoDef
      exact Real.rpow_le_rpow_of_exponent_le val_fld_5822 (by norm_num)
    have h0 : 0 ≤ ConvexMeasureNs1482.tendstoDef sc 9 := by unfold ConvexMeasureNs1482.tendstoDef; positivity
    have h1 : (1 : ℝ) ≤ Θ ^ (cm + 200) := one_le_pow₀ h_le_hyp_10286
    have h2 := mul_le_mul_of_nonneg_right h1 h0
    unfold CoreArithmeticNs2200.o₁
    linarith
  obtain ⟨s'', -⟩ := AbelianHeightsNs16.mono hD' hR' ho' hε' s'
  exact ⟨s''⟩

end ArtinDedekindLSeries.CutOutInWeight.CoreArithmeticNs872
