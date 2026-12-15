module

public import Proofs.ConvexMeasure.ArtinDedekindLSeriesSumProdEq
public import Proofs.ConvexMeasure.ArtinDedekindLSeriesIntegralEq6
public import Proofs.ConvexMeasure.ArtinDedekindLSeriesAbsExistsCompactPart2
public import Proofs.ConvexMeasure.ArtinDedekindLSeriesCardNormSum
public import Proofs.ConvexMeasure.ArtinDedekindLSeriesAbsExistsCompact
public import Proofs.ConvexMeasure.ArtinDedekindLSeriesAbelianHeightsEq
public import Proofs.ConvexMeasure.ArtinDedekindLSeriesDerivIntegral
public import Proofs.ConvexMeasure.ArtinDedekindLSeriesIntegrableExistsNorm
public import Proofs.ConvexMeasure.ArtinDedekindLSeriesIntegralLeNorm
public import Proofs.CoreArithmetic.ArtinDedekindLSeriesExpLeAbs

@[expose] public section

namespace ArtinDedekindLSeries

open Complex MeasureTheory

variable {G : Type*} [Group G] [Fintype G] {sh : G → ℕ → ℝ}

theorem ConvexMeasureNs50.convex_measure_prop_of_sum_lem_12 (D : ConvexMeasureNs50 sh) (hq : IsConvexMeasureExistsPred46 sh) (h_coeff_eq_hyp_48 : AnalyticZeroFree.ConvexMeasureNs2038 sh)
    (h0 : ∑ σ : G, D.matrixLinearDef_20 0 σ = 0) (γ : ℝ) : IsSumLePred104 (D.matrixLinearDef_20 γ) := by
  by_contra hγ
  obtain ⟨ψ, hψ, κ, hκ, CoreArithmeticNs3552, T1, hT⟩ := D.integrable_exists_of_norm_sum_lem h0 hγ
  obtain ⟨C0, val_fld_5594, h_step_hyp_42370⟩ := integral_le_of_norm_sum_lem hq h_coeff_eq_hyp_48 γ ψ hψ
  obtain ⟨CoreArithmeticNs782, prop_fld_2190⟩ := card_norm_prop_of_sum_lem (G := G)
  have hA : 0 ≤ D.normSumDef_6 :=
    Finset.sum_nonneg fun k _ => Finset.sum_nonneg fun σ _ => norm_nonneg _
  obtain ⟨IsCoreArithmeticExistsPred468, h_lt_hyp_894, h_step_hyp_61920⟩ := core_arithmetic_le_lem_6110 hκ D.normSumDef_6 CoreArithmeticNs3552 hA
  have h_coeff_hyp_50 : 0 < 1 + |γ| := by positivity
  obtain ⟨e2, matrix_linear_eq_lem_6442, h_step_hyp_56388⟩ :=
    D.norm_abs_ne_zero_lem_8 (IsCoreArithmeticExistsPred468 / (4 * (C0 * (1 + |γ|)) ^ 2)) (by positivity)
  obtain ⟨m, hm⟩ := exists_nat_gt (max 4 (1 / e2))
  have h_lt_hyp_1950 : (4 : ℝ) < m := lt_of_le_of_lt (le_max_left _ _) hm
  have h_lt_hyp_344 : (0 : ℝ) < m := by linarith
  have h_le_hyp_3382 : 4 ≤ m := by exact_mod_cast h_lt_hyp_1950.le
  have h_step_hyp_40646 : 1 / (m : ℝ) ≤ e2 := by
    have h1 : 1 / e2 < m := lt_of_le_of_lt (le_max_right _ _) hm
    rw [div_lt_iff₀ matrix_linear_eq_lem_6442] at h1
    rw [div_le_iff₀ h_lt_hyp_344]
    linarith
  obtain ⟨e1, he1, h_step_hyp_28974⟩ := D.norm_abs_ne_zero_lem_8 (IsCoreArithmeticExistsPred468 / (4 * (C0 * m) ^ 2)) (by positivity)
  have h_lt_hyp_2036 : 0 < min e1 (1 / (4 * (m : ℝ))) := lt_min he1 (by positivity)
  obtain ⟨K0, A', C1, hK⟩ := h_step_hyp_42370 m (min e1 (1 / (4 * (m : ℝ)))) h_le_hyp_3382 h_lt_hyp_2036 (min_le_right _ _)
  obtain ⟨LinearRecurrenceNatNs8, h_mvpoly_poly_ne_zero_hyp_6⟩ := integral_prop_of_sum_lem_4 h_coeff_eq_hyp_48 K0
  obtain ⟨ε, hε, h_step_hyp_14102, δ, hδ, MatrixLinearNs2180, h_step_hyp_29582, hfin⟩ :=
    log_abs_le_lem_164 hκ CoreArithmeticNs3552 A' C1 ((|LinearRecurrenceNatNs8| + 1 / (2 * Real.pi) * |CoreArithmeticNs782|) * C0)
  obtain ⟨T, h_step_hyp_26376, F, PolynomialRingsNs244, BinaryPolynomial, h_has_deriv_hyp_4, hF0, val_fld_2760, h_exists_hyp_268, hPi, hP1, hP2, h_step_hyp_34564⟩ :=
    hK ε δ (max MatrixLinearNs2180 T1) hε h_step_hyp_14102 hδ
  have val_fld_2864 : MatrixLinearNs2180 ≤ T := le_trans (le_max_left _ _) h_step_hyp_26376
  have val_fld_5822 : T1 ≤ T := le_trans (le_max_right _ _) h_step_hyp_26376
  obtain ⟨h_step_hyp_8426, h_eq_hyp_6070⟩ := hfin T val_fld_2864
  have h_lt_hyp_1728 : 0 < T := by linarith
  have h_le_hyp_3742 : 2 * ε * T ≤ T := by
    have h2 : 2 * ε ≤ 1 := by linarith
    calc 2 * ε * T ≤ 1 * T := mul_le_mul_of_nonneg_right h2 h_lt_hyp_1728.le
      _ = T := one_mul T
  obtain ⟨hint, ⟨δ0, prop_fld_1244, h_diff_hyp⟩, h_le_hyp_12500⟩ := hT T (2 * ε * T) val_fld_5822 h_step_hyp_8426 h_le_hyp_3742
  set u0 := 2 * ε * T with hu0
  set MatrixLinearNs540 := logDef_12 u0 T with val_fld_3706
  have h_le_hyp_5542 : 0 ≤ MatrixLinearNs540 := by
    rw [val_fld_3706]
    unfold logDef_12
    have : 0 ≤ T / u0 := div_nonneg h_lt_hyp_1728.le (by linarith)
    exact mul_nonneg (by linarith) (Real.log_nonneg (by linarith))
  set val_lt_of_mvpoly_poly_lem_10 := sumIntegralDef_10 T (expDef_22 F) * mass_2 T (expDef_22 F) / Fintype.card G with h_step_hyp_22588
  have h_lt_hyp_370 : 0 < min (min δ0 (1 / 4)) (1 / (T * (|val_lt_of_mvpoly_poly_lem_10| + 1))) :=
    lt_min (lt_min prop_fld_1244 (by norm_num)) (by positivity)
  set δ' := min (min δ0 (1 / 4)) (1 / (T * (|val_lt_of_mvpoly_poly_lem_10| + 1))) with h_step_hyp_61952
  have val_fld_4130 : δ' ≤ δ0 := le_trans (min_le_left _ _) (min_le_left _ _)
  have h_le_hyp_6794 : δ' ≤ 1 / 4 := le_trans (min_le_left _ _) (min_le_right _ _)
  have h_le_hyp_926 : δ' ≤ 1 := by linarith
  have h_abs_le_hyp_4 : δ' * T * |val_lt_of_mvpoly_poly_lem_10| ≤ 1 := by
    have h1 : δ' ≤ 1 / (T * (|val_lt_of_mvpoly_poly_lem_10| + 1)) := min_le_right _ _
    have h2 : δ' * (T * (|val_lt_of_mvpoly_poly_lem_10| + 1)) ≤ 1 := by rwa [le_div_iff₀ (by positivity)] at h1
    have h3 : 0 ≤ δ' * T := by positivity
    nlinarith [abs_nonneg val_lt_of_mvpoly_poly_lem_10]
  have hE := D.exp_card_norm_eq_lem h_coeff_eq_hyp_48 h_lt_hyp_1728 h_lt_hyp_370 h_le_hyp_6794 h_has_deriv_hyp_4
  have h_prod_le_hyp_18 := h_mvpoly_poly_ne_zero_hyp_6 T δ' F h_lt_hyp_1728 h_lt_hyp_370.le h_has_deriv_hyp_4 hF0
  have h_step_hyp_10188 := prop_fld_2190 T δ' F h_lt_hyp_1728 h_lt_hyp_370 h_le_hyp_6794 h_has_deriv_hyp_4
  have h_step_hyp_13192 := exp_sum_integral_le_lem_6 h_lt_hyp_1728.le h_lt_hyp_370.le h_has_deriv_hyp_4 hF0
  have hG : (0 : ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos
  have h_exp_hyp : Real.exp (-(δ' * T)) * val_lt_of_mvpoly_poly_lem_10 ≤
      (∑ τ : G, ∫ u in (0 : ℝ)..T, F τ u * Real.exp (-((1 / 2 - δ') * u))) *
        (∑ τ : G, ∫ u in (0 : ℝ)..T, F τ u * Real.exp ((1 / 2 - δ') * u)) / Fintype.card G := by
    rw [h_step_hyp_22588, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right h_step_hyp_13192 hG.le
  have matrix_linear_eq_lem_5150 := exp_le_of_abs_lem (x := δ' * T) (r := val_lt_of_mvpoly_poly_lem_10) (by positivity) h_abs_le_hyp_4
  have h_sum_le_hyp_54 : 0 ≤ ∑ τ : G, ∫ u in (0 : ℝ)..T, F τ u ^ 2 :=
    Finset.sum_nonneg fun τ _ =>
      intervalIntegral.integral_nonneg h_lt_hyp_1728.le fun u _ => sq_nonneg _
  have hM1 : 0 ≤ C0 * m * MatrixLinearNs540 := by positivity
  have h_eq_hyp_9480 := h_step_hyp_28974 (min e1 (1 / (4 * (m : ℝ)))) (C0 * m * MatrixLinearNs540) T δ' PolynomialRingsNs244 h_lt_hyp_2036 (min_le_left _ _)
    hM1 h_lt_hyp_370 h_le_hyp_926 (fun τ t => hP1 τ t)
  have hM2 : 0 ≤ C0 * (1 + |γ|) * MatrixLinearNs540 := by positivity
  have h_abs_eq_hyp_14 := h_step_hyp_56388 (1 / (m : ℝ)) (C0 * (1 + |γ|) * MatrixLinearNs540) T δ' BinaryPolynomial (by positivity) h_step_hyp_40646 hM2
    h_lt_hyp_370 h_le_hyp_926 (fun τ t => ⟨by rw [mul_one_div]; exact (hP2 τ t).1, (hP2 τ t).2⟩)
  have polynomial_rings_eq_lem_774 : IsCoreArithmeticExistsPred468 / (4 * (C0 * m) ^ 2) * (C0 * m * MatrixLinearNs540) ^ 2 = IsCoreArithmeticExistsPred468 / 4 * MatrixLinearNs540 ^ 2 := by
    field_simp
  have norm_le_lem_540 : IsCoreArithmeticExistsPred468 / (4 * (C0 * (1 + |γ|)) ^ 2) * (C0 * (1 + |γ|) * MatrixLinearNs540) ^ 2 = IsCoreArithmeticExistsPred468 / 4 * MatrixLinearNs540 ^ 2 := by
    field_simp
  rw [polynomial_rings_eq_lem_774] at h_eq_hyp_9480
  rw [norm_le_lem_540] at h_abs_eq_hyp_14
  have h_eq_hyp_3170 : D.normAbsSumDef T δ' (PolynomialRingsNs244 + BinaryPolynomial) ≤
      2 * ENNReal.ofReal (IsCoreArithmeticExistsPred468 / 4 * MatrixLinearNs540 ^ 2) + 2 * ENNReal.ofReal (IsCoreArithmeticExistsPred468 / 4 * MatrixLinearNs540 ^ 2) :=
    le_trans (D.convex_measure_le_of_integrable_lem (fun τ => (hPi τ).1) (fun τ => (hPi τ).2)) (by gcongr)
  have h_ne_hyp_228 := h_le_hyp_12500 δ' h_lt_hyp_370 h_le_hyp_926
  have matrix_linear_exists_lem_288 := h_step_hyp_61920 MatrixLinearNs540 _ _ h_ne_hyp_228 h_eq_hyp_3170
  have hne1 : D.normAbsSumDef T δ' (target γ ψ u0 T) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top h_ne_hyp_228
  have hne2 : D.normAbsSumDef T δ' (PolynomialRingsNs244 + BinaryPolynomial) ≠ ⊤ :=
    ne_top_of_le_ne_top (by simp [ENNReal.mul_eq_top]) h_eq_hyp_3170
  have h_norm_lt_hyp_86 : F = target γ ψ u0 T + (PolynomialRingsNs244 + BinaryPolynomial) := by
    funext τ u
    simp only [Pi.add_apply]
    rw [h_exists_hyp_268 τ u]
    ring
  have h_eq_hyp_3148 := D.abs_le_of_integrable_lem_2 (P := PolynomialRingsNs244 + BinaryPolynomial) h_lt_hyp_370 hint (fun τ => (hPi τ).1.add (hPi τ).2) hne1 hne2
  rw [← h_norm_lt_hyp_86] at h_eq_hyp_3148
  have h_le_hyp_9636 : D.sumIntegralDef_8 T δ' F ≤ -(κ * MatrixLinearNs540 ^ 2) + CoreArithmeticNs3552 * (MatrixLinearNs540 + u0) + κ / 4 * MatrixLinearNs540 ^ 2 := by
    have h1 := (abs_le.mp h_eq_hyp_3148).2
    have h2 := h_diff_hyp δ' h_lt_hyp_370 val_fld_4130
    linarith
  have h_ne_zero_hyp_818 : 0 < 1 / (2 * Real.pi) := by positivity
  have hA1 := mul_le_mul_of_nonneg_left h_step_hyp_10188 h_ne_zero_hyp_818.le
  have hA2 := mul_le_mul_of_nonneg_left h_le_hyp_9636 h_ne_zero_hyp_818.le
  have hS : LinearRecurrenceNatNs8 * (∑ τ : G, ∫ u in (0 : ℝ)..T, F τ u ^ 2) +
      1 / (2 * Real.pi) * (CoreArithmeticNs782 * ∑ τ : G, ∫ u in (0 : ℝ)..T, F τ u ^ 2) ≤
      (|LinearRecurrenceNatNs8| + 1 / (2 * Real.pi) * |CoreArithmeticNs782|) * C0 * u0 := by
    have e1 : LinearRecurrenceNatNs8 * (∑ τ : G, ∫ u in (0 : ℝ)..T, F τ u ^ 2) ≤ |LinearRecurrenceNatNs8| * (C0 * u0) :=
      le_trans (mul_le_mul_of_nonneg_right (le_abs_self _) h_sum_le_hyp_54)
        (mul_le_mul_of_nonneg_left val_fld_2760 (abs_nonneg _))
    have e2 : CoreArithmeticNs782 * (∑ τ : G, ∫ u in (0 : ℝ)..T, F τ u ^ 2) ≤ |CoreArithmeticNs782| * (C0 * u0) :=
      le_trans (mul_le_mul_of_nonneg_right (le_abs_self _) h_sum_le_hyp_54)
        (mul_le_mul_of_nonneg_left val_fld_2760 (abs_nonneg _))
    have matrix_linear_eq_lem_9940 := mul_le_mul_of_nonneg_left e2 h_ne_zero_hyp_818.le
    linarith
  have s1 : val_lt_of_mvpoly_poly_lem_10 - 1 + 1 / (2 * Real.pi) * -(CoreArithmeticNs782 * ∑ τ : G, ∫ u in (0 : ℝ)..T, F τ u ^ 2) -
      1 / (2 * Real.pi) * (-(κ * MatrixLinearNs540 ^ 2) + CoreArithmeticNs3552 * (MatrixLinearNs540 + u0) + κ / 4 * MatrixLinearNs540 ^ 2) ≤
      IsLogExpPrimeLtPred sh 0 T δ' (expDef_22 F) := by
    rw [hE]
    linarith [h_exp_hyp, matrix_linear_eq_lem_5150, hA1, hA2]
  have s2 : 1 / (2 * Real.pi) * (3 / 4 * κ) * MatrixLinearNs540 ^ 2 ≤ 1 + 1 / (2 * Real.pi) * CoreArithmeticNs3552 * (MatrixLinearNs540 + u0) +
      (IsLogPrimeSumLtPred2 sh K0 T (expDef_22 F) - val_lt_of_mvpoly_poly_lem_10) +
      (LinearRecurrenceNatNs8 * (∑ τ : G, ∫ u in (0 : ℝ)..T, F τ u ^ 2) +
        1 / (2 * Real.pi) * (CoreArithmeticNs782 * ∑ τ : G, ∫ u in (0 : ℝ)..T, F τ u ^ 2)) := by
    linarith [s1, h_prod_le_hyp_18]
  linarith [s2, h_step_hyp_34564, hS, h_eq_hyp_6070]

end ArtinDedekindLSeries
