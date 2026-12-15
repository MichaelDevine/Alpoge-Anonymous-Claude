module

public import Proofs.ArtinGalois.ArtinDedekindLSeriesCoreArithmeticNs2796
public import Proofs.ArtinGalois.ArtinDedekindLSeriesCoreArithmeticEq
public import Proofs.ArtinGalois.ArtinGaloisNs1136ArtinGaloisEq
public import Proofs.ArtinGalois.ArtinGaloisNs1858Matrix10
public import Proofs.ArtinGalois.SchemesCurvesNs564ArtinGaloisLePart12
public import Proofs.ConvexMeasure.ArtinGaloisNs1624ConvexMeasureLt

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace ArtinDedekindLSeries.ArtinGaloisNs414

open AnalyticZeroFree AnalyticZeroFree.Field PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem IsWittSubspaceLtPred2 (hH : AnalyticZeroFree.Field.Quantitative.IsExpGaloisExistsPred L) :
    ∀ (β₀ A a : ℝ) (K₀ Q cH : ℕ), ∃ c₀ : ℕ, ∀ h_le_hyp_6298 : ℕ, c₀ ≤ h_le_hyp_6298 → ∀ (convexMeasureDef_830 primitiveElementConstant c : ℕ) (B : ℝ), ∃ x₀ : ℝ,
    ∀ (ArtinGaloisNs846 : ArtinGaloisNs692 L β₀ A a c B) (R : ArtinGaloisNs1672 ArtinGaloisNs846 K₀ Q cH convexMeasureDef_830 h_le_hyp_6298 primitiveElementConstant), x₀ ≤ ArtinGaloisNs846.x →
    ∀ p ∈ R.artinGaloisDef_78, ∀ (X : R.ArtinGaloisNs1844 → towerBound → convexMeasureDef_696 ArtinGaloisNs846.w.D ArtinGaloisNs846.q) (artinGaloisDef_1172 : Fin ArtinGaloisNs846.I → towerBound → convexMeasureDef_696 ArtinGaloisNs846.w.D R.q'), R.IsArtinGaloisEqPred2044 X artinGaloisDef_1172 → ∀ bi : Fin ArtinGaloisNs846.I × Fin R.poly_coeff_mem_of_mvpoly_lem,
      haveI := ArtinGaloisNs846.val_fld_724;
      -(ArtinGaloisNs846.I * ArtinGaloisNs846.a₀ * ArtinGaloisNs846.x ^ (-8 : ℝ) / (2 * (Fintype.card R.ArtinGaloisNs1844 : ℝ))) ≤
        (R.prop_fld_288 p.1).b (R.ℛ.matrix_linear_exists_lem_470 ((R.L' p).IsSubmoduleIffPred ((R.L' p).flat ArtinGaloisNs846.a₀ (R.S (.inr bi)))) ArtinGaloisNs846.q (X (.inr bi)))
          ((R.prop_fld_288 p.1).nu_2 (R.artinGaloisDef_656 X artinGaloisDef_1172)) := by
  intro β₀ A a K₀ Q cH
  obtain ⟨cF, hF⟩ := ArtinGaloisNs1672.core_arithmetic_eq_lem_24 (L := L) β₀ A a K₀ Q cH
  obtain ⟨h_step_hyp_38840, h_step_hyp_39358⟩ := ArtinGaloisNs1858.matrixDef_10 (L := L) β₀ A a K₀ Q cH
  obtain ⟨artinGaloisDef_1328, hL⟩ := SchemesCurvesNs564.artin_galois_le_lem_2744 hH 3 3
  refine ⟨max (max cF h_step_hyp_38840) artinGaloisDef_1328, fun h_le_hyp_6298 hc convexMeasureDef_830 primitiveElementConstant c B => ?_⟩
  obtain ⟨polynomial_rings_eq_lem_7034, diffOnDiffProdDef⟩ := hF h_le_hyp_6298 (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hc) convexMeasureDef_830 primitiveElementConstant c B
  obtain ⟨h_step_hyp_28312, h_step_hyp_18268⟩ := h_step_hyp_39358 h_le_hyp_6298 (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hc) convexMeasureDef_830 primitiveElementConstant c B
  refine ⟨max (max polynomial_rings_eq_lem_7034 h_step_hyp_28312) 1, fun ArtinGaloisNs846 R hx p hp X artinGaloisDef_1172 h_ideal_le_hyp_2 bi => ?_⟩
  haveI := ArtinGaloisNs846.val_fld_724
  have hx1 : (1 : ℝ) ≤ ArtinGaloisNs846.x := le_trans (le_max_right _ _) hx
  have hx0 : max polynomial_rings_eq_lem_7034 h_step_hyp_28312 ≤ ArtinGaloisNs846.x := le_trans (le_max_left _ _) hx
  obtain ⟨h_step_hyp_21108, h_step_hyp_30600, -, -, -, -, -, h_step_hyp_5440, -, -, -, -⟩ := diffOnDiffProdDef ArtinGaloisNs846 R (le_trans (le_max_left _ _) hx0)
  obtain ⟨h_step_hyp_48474, -, -, -, -, -, h_card_le_hyp_32, -⟩ := h_step_hyp_18268 ArtinGaloisNs846 R (le_trans (le_max_right _ _) hx0) p
  have h_step_hyp_39358 := h_step_hyp_48474 X artinGaloisDef_1172 h_ideal_le_hyp_2
  set E : SchemesCurvesNs564 L := R.L' p with hE
  have h_step_hyp_2238 : E.ConvexMeasureSitesNs2 h_le_hyp_6298 := R.prop_fld_1178 p.1 p.2
  have hP : E.P = Q := (Finset.mem_filter.mp hp).2
  have h_step_hyp_9322 : (1 : ℝ) ≤ Q := by exact_mod_cast R.prime_fld.one_lt.le
  have val_fld_588 : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) R.prop_fld_1142
  have hh : 0 ≤ ArtinGaloisNs846.h := le_trans (pow_nonneg (by linarith [R.prop_fld_1142]) _) R.prop_fld_1728
  have ha₀ : 0 ≤ ArtinGaloisNs846.a₀ := by unfold ArtinGaloisNs692.a₀; exact mul_nonneg hh (by linarith)
  have h_step_hyp_8398 : ∀ (b : Fin ArtinGaloisNs846.I) τ u, ∑ i ∈ Finset.range (E.CoreArithmeticNs2718 + 1), ∑ k : {k : R.ArtinGaloisNs1844 // R.absDef_362 k = b},
      R.S k.1 (E.MatrixLinearNs718 ^ i * τ) (u + i * Real.log E.P) ≤ (ArtinGaloisNs846.mvpolyPolyMvpolyDef_106 : ℝ) / 2 := by
    intro b τ u
    have := h_step_hyp_30600 p b τ u
    simpa only [ArtinGaloisNs1136.artin_galois_eq_of_sum_lem_10 R.absDef_362 b] using this
  have h_le_hyp_9482 : (0 : ℝ) ≤ ArtinGaloisNs846.mvpolyPolyMvpolyDef_106 / 2 := by positivity
  have h_val_hyp_300 : ∀ τ j, E.flat ArtinGaloisNs846.a₀ (R.S (.inr bi)) τ j ≤ ArtinGaloisNs846.mvpolyPolyMvpolyDef_106 := fun τ j => by
    have h1 : (E.flat ArtinGaloisNs846.a₀ (R.S (.inr bi)) τ j : ℝ) ≤ ArtinGaloisNs846.mvpolyPolyMvpolyDef_106 / 2 :=
      ArtinGaloisNs1136.artin_galois_le_of_log_sum_lem (h_step_hyp_21108 p (R.absDef_362 (.inr bi))) h_le_hyp_9482 (h_step_hyp_8398 (R.absDef_362 (.inr bi))) ⟨.inr bi, rfl⟩ τ j
    have h2 : (E.flat ArtinGaloisNs846.a₀ (R.S (.inr bi)) τ j : ℝ) ≤ ArtinGaloisNs846.mvpolyPolyMvpolyDef_106 := by
      linarith [show (0 : ℝ) ≤ ArtinGaloisNs846.mvpolyPolyMvpolyDef_106 from Nat.cast_nonneg _]
    exact_mod_cast h2
  obtain ⟨hm1, h_mem_hyp_2948, -, -, -, -, -, h_step_hyp_14174, -⟩ := id h_step_hyp_39358
  have h_step_hyp_23190 : E.ArtinGaloisNs1154 ArtinGaloisNs846.mvpolyPolyMvpolyDef_106 (E.IsSubmoduleIffPred (E.flat ArtinGaloisNs846.a₀ (R.S (.inr bi)))) ArtinGaloisNs846.q :=
    ⟨hm1, by exact_mod_cast le_trans h_mem_hyp_2948 R.prop_fld_2272, h_mem_hyp_2948, SchemesCurvesNs564.ArtinGaloisNs1624.convex_measure_le_lem_3034 E h_val_hyp_300, h_step_hyp_14174⟩
  have h_le_hyp_9354 : (2 : ℝ) ≤ R.q₀ := by exact_mod_cast R.prime_fld_4.two_le
  have hG : 1 ≤ Fintype.card (L ≃ₐ[ℚ] L) := Fintype.card_pos
  have h_le_hyp_8852 : 2 * (R.q₀ : ℝ) ^ 3 * ArtinGaloisNs846.x ^ 2 ≤ E.Z := by
    have h1 : 2 * (R.q₀ : ℝ) ^ 3 ≤ (R.q₀ : ℝ) ^ (10 * Fintype.card (L ≃ₐ[ℚ] L)) := by
      calc 2 * (R.q₀ : ℝ) ^ 3 ≤ (R.q₀ : ℝ) * (R.q₀ : ℝ) ^ 3 := by gcongr
        _ = (R.q₀ : ℝ) ^ (3 + 1) := by ring
        _ ≤ (R.q₀ : ℝ) ^ (10 * Fintype.card (L ≃ₐ[ℚ] L)) :=
          pow_le_pow_right₀ (by linarith) (by omega)
    have h2 : ArtinGaloisNs846.x ^ 2 ≤ ArtinGaloisNs846.x ^ (4 * (a + 30)) := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le hx1 (by push_cast; linarith [R.prop_fld_306])
    have h3 := R.card_le_fld_14
    calc 2 * (R.q₀ : ℝ) ^ 3 * ArtinGaloisNs846.x ^ 2
        ≤ (R.q₀ : ℝ) ^ (10 * Fintype.card (L ≃ₐ[ℚ] L)) * ArtinGaloisNs846.x ^ (4 * (a + 30)) := by
          gcongr
      _ ≤ E.Z := h3
  have hβ : E.g.β = ArtinGaloisNs846.h * ArtinGaloisNs846.x / (R.q₀ : ℝ) ^ 3 := by rw [← R.β_eq]; exact R.prop_fld_414 p.1 p.2
  have h_le_hyp_7944 : 0 ≤ ArtinGaloisNs846.matrix_linear_mem_lem_514 := by unfold ArtinGaloisNs692.matrix_linear_mem_lem_514; positivity
  have h_le_hyp_4016 : ArtinGaloisNs846.matrix_linear_mem_lem_514 ≤ (E.A : ℝ) := by
    unfold SchemesCurvesNs564.A
    rw [Real.coe_toNNReal _ (by rw [hβ]; positivity)]
    unfold ArtinGaloisNs692.matrix_linear_mem_lem_514 ArtinGaloisNs692.a₀
    rw [hβ]
    have hq3 : (0 : ℝ) < (R.q₀ : ℝ) ^ 3 := by positivity
    rw [div_mul_eq_mul_div, le_div_iff₀ hq3]
    have := mul_le_mul_of_nonneg_left h_le_hyp_8852 (mul_nonneg hh (by linarith : (0 : ℝ) ≤ ArtinGaloisNs846.x))
    nlinarith [this]
  have hdvd : E.P ^ R.r' ∣ R.q' := by
    rw [hP]; unfold ArtinGaloisNs1672.q'; exact Dvd.intro _ rfl
  have h_lin_indep_hyp_70 : (R.r' : ℝ) ≤ E.Z ^ 3 := by
    have hS := (h_step_hyp_5440 p hp).2.1
    rw [hP] at hS
    have h_le_hyp_814 : 1 ≤ E.Υ ^ 4 := Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ (NeZero.ne _))
    have hQq : (Q : ℝ) ^ R.r' ≤ ArtinGaloisNs846.q := by
      have : Q ^ R.r' ≤ ArtinGaloisNs846.q := le_trans (Nat.le_mul_of_pos_right _ h_le_hyp_814) hS
      exact_mod_cast this
    have h_log_hyp_64 : 1 ≤ Real.log Q := by
      rw [Real.le_log_iff_exp_le (by linarith)]
      have := Real.exp_one_lt_d9
      have : (5 : ℝ) ≤ Q := by exact_mod_cast R.prop_fld_470
      linarith
    have hr : (R.r' : ℝ) ≤ 2 * ArtinGaloisNs846.x ^ 2 := by
      have h1 : (R.r' : ℝ) * Real.log Q ≤ Real.log ArtinGaloisNs846.q := by
        rw [← Real.log_pow]; exact Real.log_le_log (by positivity) hQq
      have h2 := ArtinGaloisNs846.log_eventually_lem_2
      nlinarith [Nat.cast_nonneg (α := ℝ) R.r']
    have h4 : 2 * ArtinGaloisNs846.x ^ 2 ≤ E.Z := by
      have h := one_le_pow₀ (n := 3) (by linarith : (1 : ℝ) ≤ R.q₀)
      nlinarith [mul_le_mul_of_nonneg_right h (sq_nonneg ArtinGaloisNs846.x)]
    calc (R.r' : ℝ) ≤ E.Z := le_trans hr h4
      _ ≤ E.Z ^ 3 := le_self_pow₀ val_fld_588 (by norm_num)
  have h_eq_hyp_5380 := (hL E (h_step_hyp_2238.mono (le_trans (le_max_right _ _) hc)) R.absDef_362 ArtinGaloisNs846.mvpolyPolyMvpolyDef_106 ArtinGaloisNs846.q R.q' X artinGaloisDef_1172 (h_step_hyp_48474 X artinGaloisDef_1172 h_ideal_le_hyp_2)
    R.r' ArtinGaloisNs846.matrix_linear_mem_lem_514 h_le_hyp_7944 h_le_hyp_4016 hdvd h_lin_indep_hyp_70 (E.IsSubmoduleIffPred (E.flat ArtinGaloisNs846.a₀ (R.S (.inr bi)))) (.inr bi) h_step_hyp_23190).2
  have val_fld_2760 : E.artinGaloisDef_602 R.absDef_362 (E.P ^ R.r') X artinGaloisDef_1172 = R.MatrixLinearNs1124 X artinGaloisDef_1172 := by rw [hP]; rfl
  rw [val_fld_2760] at h_eq_hyp_5380
  have coeff_ne_zero_of_val_lem : (0 : ℝ) < (Fintype.card R.ArtinGaloisNs1844 : ℝ) := Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨.inr bi⟩)
  have h_diff_hyp : (0 : ℝ) < E.Z := by linarith
  have h_le_hyp_6198 : (ArtinGaloisNs846.mvpolyPolyMvpolyDef_106 : ℝ) ≤ E.Z := (id h_step_hyp_39358).2.1
  have h_eq_hyp_4822 : ArtinGaloisNs846.card_le_lem_296 p.1 ≤ E.Z * ArtinGaloisNs846.a₀ := by
    unfold ArtinGaloisNs692.card_le_lem_296
    have hPQ : ((p.1.1.P : ℕ) : ℝ) = Q := by exact_mod_cast hP
    rw [hPQ, div_le_iff₀ (by linarith)]
    calc (ArtinGaloisNs846.mvpolyPolyMvpolyDef_106 : ℝ) * ArtinGaloisNs846.a₀ ≤ E.Z * ArtinGaloisNs846.a₀ := mul_le_mul_of_nonneg_right h_le_hyp_6198 ha₀
      _ ≤ E.Z * ArtinGaloisNs846.a₀ * Q := le_mul_of_one_le_right (mul_nonneg h_diff_hyp.le ha₀) h_step_hyp_9322
  have h_le_hyp_6580 : 0 ≤ ArtinGaloisNs846.x ^ (-8 : ℝ) := Real.rpow_nonneg (by linarith) _
  have hI : (1 : ℝ) ≤ ArtinGaloisNs846.I := by exact_mod_cast R.I_pos
  have h_sum_hyp_8 : E.g.β * (E.Z ^ 3)⁻¹ ≤ ArtinGaloisNs846.I * ArtinGaloisNs846.a₀ * ArtinGaloisNs846.x ^ (-8 : ℝ) / (2 * (Fintype.card R.ArtinGaloisNs1844 : ℝ)) := by
    have linear_recurrence_eq_lem_486 : E.g.β * (E.Z ^ 2)⁻¹ ≤ ArtinGaloisNs846.card_le_lem_296 p.1 * ArtinGaloisNs846.x ^ (-8 : ℝ) / 2 / (Fintype.card R.ArtinGaloisNs1844 : ℝ) := by
      rw [le_div_iff₀ coeff_ne_zero_of_val_lem]; linarith [h_card_le_hyp_32]
    have linear_recurrence_eq_lem_500 : E.g.β * (E.Z ^ 3)⁻¹ = E.g.β * (E.Z ^ 2)⁻¹ / E.Z := by ring
    have linear_recurrence_eq_lem_844 : ArtinGaloisNs846.card_le_lem_296 p.1 / E.Z ≤ ArtinGaloisNs846.I * ArtinGaloisNs846.a₀ := by
      rw [div_le_iff₀ h_diff_hyp]
      nlinarith [le_mul_of_one_le_left ha₀ hI, mul_le_mul_of_nonneg_right (le_mul_of_one_le_left ha₀ hI) h_diff_hyp.le]
    have linear_recurrence_eq_lem_372 : 0 ≤ ArtinGaloisNs846.x ^ (-8 : ℝ) / (2 * (Fintype.card R.ArtinGaloisNs1844 : ℝ)) := by positivity
    calc E.g.β * (E.Z ^ 3)⁻¹ = E.g.β * (E.Z ^ 2)⁻¹ / E.Z := linear_recurrence_eq_lem_500
      _ ≤ ArtinGaloisNs846.card_le_lem_296 p.1 * ArtinGaloisNs846.x ^ (-8 : ℝ) / 2 / (Fintype.card R.ArtinGaloisNs1844 : ℝ) / E.Z := div_le_div_of_nonneg_right linear_recurrence_eq_lem_486 h_diff_hyp.le
      _ = ArtinGaloisNs846.card_le_lem_296 p.1 / E.Z * (ArtinGaloisNs846.x ^ (-8 : ℝ) / (2 * (Fintype.card R.ArtinGaloisNs1844 : ℝ))) := by ring
      _ ≤ ArtinGaloisNs846.I * ArtinGaloisNs846.a₀ * (ArtinGaloisNs846.x ^ (-8 : ℝ) / (2 * (Fintype.card R.ArtinGaloisNs1844 : ℝ))) := mul_le_mul_of_nonneg_right linear_recurrence_eq_lem_844 linear_recurrence_eq_lem_372
      _ = ArtinGaloisNs846.I * ArtinGaloisNs846.a₀ * ArtinGaloisNs846.x ^ (-8 : ℝ) / (2 * (Fintype.card R.ArtinGaloisNs1844 : ℝ)) := by ring
  have hR : E.S = R.prop_fld_288 p.1 := rfl
  have hℛ : E.ℛ = R.ℛ := rfl
  rw [hR, hℛ] at h_eq_hyp_5380
  exact le_trans (neg_le_neg h_sum_hyp_8) h_eq_hyp_5380

end ArtinDedekindLSeries.ArtinGaloisNs414

end
