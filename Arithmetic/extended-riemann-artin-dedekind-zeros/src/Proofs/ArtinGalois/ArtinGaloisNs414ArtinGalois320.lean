module

public import Proofs.ArtinGalois.ArtinDedekindLSeriesCoreArithmeticNs2796
public import Proofs.ArtinGalois.ArtinDedekindLSeriesCoreArithmeticEq
public import Proofs.ArtinGalois.ArtinDedekindLSeriesBlockLogLt
public import Proofs.ArtinGalois.ArtinGaloisNs1858Matrix10
public import Proofs.ArtinGalois.ArtinGaloisNs150ArtinGalois244
public import Proofs.ArtinGalois.SchemesCurvesNs564ArtinGaloisLtPart3
public import Proofs.ArtinGalois.SchemesCurvesNs564ArtinGaloisLePart12
public import Proofs.ConvexMeasure.ArtinGaloisNs1624ConvexMeasureLt
public import Proofs.ArtinGalois.ArtinGaloisNs1672ArtinGaloisEq
public import Proofs.ArtinGalois.ArtinGaloisNs1456ArtinGaloisLe
public import Proofs.ArtinGalois.ArtinGaloisNs162MatrixEq1402

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace ArtinDedekindLSeries.ArtinGaloisNs414

open AnalyticZeroFree AnalyticZeroFree.Field PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem artin_galois_prop_lem_320 (hH : AnalyticZeroFree.Field.Quantitative.IsExpGaloisExistsPred L) :
    ∀ (β₀ A a : ℝ) (K₀ Q cH : ℕ), ∃ c₀ : ℕ, ∀ h_le_hyp_6298 : ℕ, c₀ ≤ h_le_hyp_6298 → ∀ (convexMeasureDef_830 primitiveElementConstant c : ℕ) (B : ℝ), ∃ x₀ : ℝ,
    ∀ (ArtinGaloisNs846 : ArtinGaloisNs692 L β₀ A a c B) (R : ArtinGaloisNs1672 ArtinGaloisNs846 K₀ Q cH convexMeasureDef_830 h_le_hyp_6298 primitiveElementConstant), x₀ ≤ ArtinGaloisNs846.x →
    ∀ p ∈ R.artinGaloisDef_78, ∀ (X : R.ArtinGaloisNs1844 → towerBound → convexMeasureDef_696 ArtinGaloisNs846.w.D ArtinGaloisNs846.q) (artinGaloisDef_1172 : Fin ArtinGaloisNs846.I → towerBound → convexMeasureDef_696 ArtinGaloisNs846.w.D R.q'), R.IsArtinGaloisEqPred2044 X artinGaloisDef_1172 → ∀ ν : Fin ArtinGaloisNs846.N,
      haveI := ArtinGaloisNs846.val_fld_724
      ∑ τ, ∑ j ∈ Finset.range (R.L' p).CoreArithmeticNs2718, (R.L' p).artinGaloisDef_610 * (R.L' p).expDef_24 j *
          ((R.r' : ℝ) * ((R.L' p).flat ArtinGaloisNs846.a₀ (R.S (.inl ν)) τ j : ℝ) - ((R.L' p).flat ArtinGaloisNs846.a₀ (R.S (.inl ν)) τ j : ℝ) * (((R.L' p).flat ArtinGaloisNs846.a₀ (R.S (.inl ν)) τ j : ℝ) - 1) / 2) - ArtinGaloisNs846.I * ArtinGaloisNs846.a₀ * ArtinGaloisNs846.x ^ (-8 : ℝ) / (4 * (Fintype.card R.ArtinGaloisNs1844 : ℝ)) ≤
        (R.prop_fld_288 p.1).b (R.ℛ.matrix_linear_exists_lem_470 ((R.L' p).IsSubmoduleIffPred ((R.L' p).flat ArtinGaloisNs846.a₀ (R.S (.inl ν)))) ArtinGaloisNs846.q (X (.inl ν)))
          ((R.prop_fld_288 p.1).nu_2 (R.artinGaloisDef_656 X artinGaloisDef_1172)) := by
  intro β₀ A a K₀ Q cH
  obtain ⟨cF, h_eq_hyp_1298⟩ := SchemesCurvesNs564.artin_galois_ne_zero_lem_844 hH 2
  obtain ⟨cG, h_le_hyp_3070⟩ := SchemesCurvesNs564.artin_galois_le_lem_2744 hH 3 2
  obtain ⟨coreArithmeticDef_2748, hA⟩ := ArtinGaloisNs1672.core_arithmetic_eq_lem_24 (L := L) β₀ A a K₀ Q cH
  obtain ⟨artinGaloisDef_92, hB⟩ := ArtinGaloisNs1858.matrixDef_10 (L := L) β₀ A a K₀ Q cH
  obtain ⟨mvpoly_poly_coeff_le_lem_92, hC⟩ := ArtinGaloisNs1858.matrixLinearDef_20 hH 2 β₀ A a K₀ Q cH
  obtain ⟨cS, hS⟩ := ArtinGaloisNs162.matrix_eq_lem_1402 (L := L) β₀ A a K₀ Q cH
  refine ⟨max (max (max cF cG) (max coreArithmeticDef_2748 artinGaloisDef_92)) (max mvpoly_poly_coeff_le_lem_92 cS), fun h_le_hyp_6298 hc convexMeasureDef_830 primitiveElementConstant c B => ?_⟩
  have hcF : cF ≤ h_le_hyp_6298 := le_trans (by simp) hc
  have polyCoeffSumDef_2 : cG ≤ h_le_hyp_6298 := le_trans (by simp) hc
  obtain ⟨x₁, g₁⟩ := hA h_le_hyp_6298 (le_trans (by simp) hc) convexMeasureDef_830 primitiveElementConstant c B
  obtain ⟨x₂, g₂⟩ := hB h_le_hyp_6298 (le_trans (by simp) hc) convexMeasureDef_830 primitiveElementConstant c B
  obtain ⟨x₃, g₃⟩ := hC h_le_hyp_6298 (le_trans (by simp) hc) convexMeasureDef_830 primitiveElementConstant c B
  obtain ⟨x₄, g₄⟩ := hS h_le_hyp_6298 (le_trans (by simp) hc) convexMeasureDef_830 primitiveElementConstant c B
  refine ⟨max (max x₁ x₂) (max x₃ x₄), fun ArtinGaloisNs846 R hx p hp X artinGaloisDef_1172 h_ideal_le_hyp_2 ν => ?_⟩
  haveI := ArtinGaloisNs846.val_fld_724
  obtain ⟨h_step_hyp_21108, -, -, -, -, -, h_step_hyp_59102, h_step_hyp_34470, -, -, -, -⟩ := g₁ ArtinGaloisNs846 R (le_trans (by simp) hx)
  obtain ⟨h_step_hyp_39358, -, -, -, -, -, -, -⟩ := g₂ ArtinGaloisNs846 R (le_trans (by simp) hx) p
  obtain ⟨h_step_hyp_23190, -⟩ := g₃ ArtinGaloisNs846 R (le_trans (by simp) hx) p
  obtain ⟨hnr, h_lin_indep_hyp_70, h_step_hyp_15810, h_step_hyp_14174, h_le_hyp_7944, h_step_hyp_60990, hra, h_sum_hyp_8⟩ := g₄ ArtinGaloisNs846 R (le_trans (by simp) hx)
  have h_step_hyp_12922 : (R.L' p).P = Q := (Finset.mem_filter.1 hp).2
  have h_eq_hyp_9056 : (R.L' p).ConvexMeasureSitesNs2 cF := SchemesCurvesNs564.ConvexMeasureSitesNs2.mono hcF (R.prop_fld_1178 p.1 p.2)
  have h_eq_hyp_5268 : (R.L' p).ConvexMeasureSitesNs2 cG := SchemesCurvesNs564.ConvexMeasureSitesNs2.mono polyCoeffSumDef_2 (R.prop_fld_1178 p.1 p.2)
  have hβ : (R.L' p).g.β = R.β := R.prop_fld_414 p.1 p.2
  have val_fld_588 : (1 : ℝ) ≤ R.Z := le_trans (by norm_num) R.prop_fld_1142
  have h_val_hyp_300 : ∀ τ j, (R.L' p).flat ArtinGaloisNs846.a₀ (R.S (.inl ν)) τ j ≤ ArtinGaloisNs846.sc.n := fun τ j =>
    SchemesCurvesNs564.convex_measure_eq_lem_1926 (h_step_hyp_21108 p (R.absDef_362 (.inl ν))) ⟨.inl ν, rfl⟩ τ j
  have h_eq_hyp_7156 : ∀ x y : (L ≃ₐ[ℚ] L) × ℕ, x.2 < (R.L' p).CoreArithmeticNs2718 → y.2 < (R.L' p).CoreArithmeticNs2718 →
      (R.L' p).flat ArtinGaloisNs846.a₀ (R.S (.inl ν)) x.1 x.2 ≠ 0 → (R.L' p).flat ArtinGaloisNs846.a₀ (R.S (.inl ν)) y.1 y.2 ≠ 0 →
      (R.L' p).IsLogExpLePred8 x = (R.L' p).IsLogExpLePred8 y → x = y := fun x y _ _ hx hy ht =>
    SchemesCurvesNs564.artin_galois_eq_lem_3044 (h_step_hyp_21108 p (R.absDef_362 (.inl ν))) ⟨.inl ν, rfl⟩ hx hy ht
  have polynomial_rings_le_of_mvpoly_poly_lem_152 : ∀ τ j, j < (R.L' p).CoreArithmeticNs2718 → (R.L' p).flat ArtinGaloisNs846.a₀ (R.S (.inl ν)) τ j ≠ 0 →
      (R.r' : ℝ) * (R.L' p).expDef_24 j ≤ ArtinGaloisNs846.matrix_linear_mem_lem_514 := fun τ j _ hf =>
    (mul_le_mul_of_nonneg_left
      (ArtinGaloisNs1456.artin_galois_le_lem_1014 R p (h_step_hyp_21108 p (R.absDef_362 (.inl ν))) ⟨.inl ν, rfl⟩ τ j hf)
      (Nat.cast_nonneg _)).trans hra
  have h_le_hyp_2866 : ArtinGaloisNs846.matrix_linear_mem_lem_514 ≤ (R.L' p).g.β * (R.L' p).Z := by rw [hβ]; exact h_step_hyp_60990
  have hnn : ArtinGaloisNs846.sc.n ≤ (R.L' p).sc.n := by
    show ArtinGaloisNs846.sc.n ≤ R.sc'.n
    rw [R.n'_eq]; exact_mod_cast h_step_hyp_15810.trans (Nat.le_ceil _)
  have h_step_hyp_36824 : (R.L' p).ArtinGaloisNs1154 ArtinGaloisNs846.sc.n ((R.L' p).IsSubmoduleIffPred ((R.L' p).flat ArtinGaloisNs846.a₀ (R.S (.inl ν)))) ArtinGaloisNs846.q :=
    ⟨ArtinGaloisNs846.sc.core_arithmetic_le_lem_838, hnn, h_step_hyp_15810, SchemesCurvesNs564.ArtinGaloisNs1624.convex_measure_le_lem_3034 (R.L' p) h_val_hyp_300, h_step_hyp_14174⟩
  have h_le_hyp_1200 : (ArtinGaloisNs846.q : ℝ) * (R.L' p).Υ ≤ Real.exp ((R.L' p).Z ^ 2) := (h_step_hyp_59102 p).2.2.2
  have hX : MatrixLinearNs1134 (X (.inl ν)) := R.artin_galois_prop_lem_736 h_ideal_le_hyp_2 _
  have hF := h_eq_hyp_1298 (R.L' p) h_eq_hyp_9056 ArtinGaloisNs846.sc.n R.r' ArtinGaloisNs846.q ((R.L' p).flat ArtinGaloisNs846.a₀ (R.S (.inl ν))) ArtinGaloisNs846.matrix_linear_mem_lem_514 (X (.inl ν))
    ArtinGaloisNs846.sc.core_arithmetic_le_lem_838 hnr h_lin_indep_hyp_70 h_val_hyp_300 h_eq_hyp_7156 polynomial_rings_le_of_mvpoly_poly_lem_152 h_le_hyp_2866 h_step_hyp_36824 (h_step_hyp_34470 p hp) h_le_hyp_1200 hX
  have htA : ArtinGaloisNs846.matrix_linear_mem_lem_514 ≤ ((R.L' p).A : ℝ) := h_le_hyp_2866.trans (Real.le_coe_toNNReal _)
  have hdvd : (R.L' p).P ^ R.r' ∣ R.q' := by rw [h_step_hyp_12922]; exact dvd_mul_right _ _
  have h_le_hyp_12142 : (R.r' : ℝ) ≤ (R.L' p).Z ^ 3 := h_lin_indep_hyp_70.trans (le_self_pow₀ val_fld_588 (by norm_num))
  have hG := (h_le_hyp_3070 (R.L' p) h_eq_hyp_5268 R.absDef_362 ArtinGaloisNs846.mvpolyPolyMvpolyDef_106 ArtinGaloisNs846.q R.q' X artinGaloisDef_1172 (h_step_hyp_39358 X artinGaloisDef_1172 h_ideal_le_hyp_2) R.r' ArtinGaloisNs846.matrix_linear_mem_lem_514 h_le_hyp_7944 htA hdvd h_le_hyp_12142
    ((R.L' p).IsSubmoduleIffPred ((R.L' p).flat ArtinGaloisNs846.a₀ (R.S (.inl ν)))) (.inl ν) (h_step_hyp_23190 (.inl ν))).1
  have h_eq_hyp_7876 : (R.L' p).artinGaloisDef_602 R.absDef_362 ((R.L' p).P ^ R.r') X artinGaloisDef_1172 = R.MatrixLinearNs1124 X artinGaloisDef_1172 := by rw [h_step_hyp_12922]; rfl
  have key : (R.prop_fld_288 p.1).b (R.ℛ.matrix_linear_exists_lem_470 ((R.L' p).IsSubmoduleIffPred ((R.L' p).flat ArtinGaloisNs846.a₀ (R.S (.inl ν)))) ArtinGaloisNs846.q (X (.inl ν)))
        ((R.prop_fld_288 p.1).nu_2 (R.artinGaloisDef_656 X artinGaloisDef_1172)) =
      (R.L' p).S.b ((R.L' p).ℛ.matrix_linear_exists_lem_470 ((R.L' p).IsSubmoduleIffPred ((R.L' p).flat ArtinGaloisNs846.a₀ (R.S (.inl ν)))) ArtinGaloisNs846.q (X (.inl ν)))
        ((R.L' p).S.nu_2 (ArtinGaloisNs846.matrix_linear_mem_lem_514.toNNReal • (R.L' p).artinGaloisDef_602 R.absDef_362 ((R.L' p).P ^ R.r') X artinGaloisDef_1172)) := by
    rw [h_eq_hyp_7876]; rfl
  have h_step_hyp_30420 : (R.L' p).g.β * ((R.L' p).Z ^ 2)⁻¹ + (R.L' p).g.β * ((R.L' p).Z ^ 2)⁻¹ ≤
      ArtinGaloisNs846.I * ArtinGaloisNs846.a₀ * ArtinGaloisNs846.x ^ (-8 : ℝ) / (4 * (Fintype.card R.ArtinGaloisNs1844 : ℝ)) := by
    rw [hβ]; show R.β * (R.Z ^ 2)⁻¹ + R.β * (R.Z ^ 2)⁻¹ ≤ _; linarith
  rw [key]
  linarith

end ArtinDedekindLSeries.ArtinGaloisNs414

end
