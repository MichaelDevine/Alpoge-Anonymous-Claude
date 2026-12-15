module

public import Proofs.ConvexMeasure.FilterConvexMeasureNs1330
public import Proofs.ConvexMeasure.ConvexMeasureNs1132ConvexMeasureEq
public import Proofs.ConvexMeasure.ConvexMeasureNs1132ConvexMeasure452
public import Proofs.ConvexMeasure.ConvexMeasureNs1132SqrtLe76

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.Filter

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.ConvexMeasureNs188

theorem log_abs_le_of_inj_lem_4 (hH : IsExpGaloisExistsPred) : ∃ C c : ℕ, ∀ (w : AnalyticZeroFree.CombinatoricsGraphNs232) (sc : CoreArithmeticNs3364) (g : CoreArithmeticNs2422), ConvexMeasureNs1330 c sc g →
    ∀ (ε Θ : ℝ) (r κ m N : ℕ) [NeZero N] (ϖ : ℝ≥0) (i₀ kl val_fld_1420 : ℕ),
      ConvexMeasureNs2232 C c sc g ε Θ r κ m N ϖ i₀ kl val_fld_1420 →
    ∀ 𝓔 : Finset (MatrixLinearNs1586 κ m → ℤ), Function.Injective (convexMeasureDef_790 𝓔 N) →
    ∀ IsMatrixLinearNePred4 : ℝ, (∀ x α, |(convexMeasureDef_790 𝓔 N x α : ℝ)| ≤ IsMatrixLinearNePred4) → Real.log IsMatrixLinearNePred4 ≤ Θ ^ 2 →
    ∀ (Q : Fin (m + 1) → ℕ) [∀ i, NeZero (Q i)], (∀ i, IsMatrixLinearNePred4 * sc.T ^ c ≤ Q i) →
      (∀ i, Real.log (Q i) ≤ sc.T ^ (1 / 1000 : ℝ) / 2) →
    ∀ J : ∀ α : MatrixLinearNs1586 κ m, w.ConvexMeasureNs1206 sc (Q α.2) (IsSumZmodLePred g i₀ kl val_fld_1420 α),
    ∀ (Q' : Fin (m + 1) → ℕ) [∀ i, NeZero (Q' i)], (∀ i, IsMatrixLinearNePred4 * sc.T ^ c ≤ Q' i) →
      (∀ i, Real.log (Q' i) ≤ sc.T ^ (1 / 1000 : ℝ) / 2) →
      ConvexMeasureNs1216 ((g.β * sc.T) ^ c) Q' →
    ∀ J' : ∀ α : MatrixLinearNs1586 κ m, w.ConvexMeasureNs1206 sc (Q' α.2) (IsSumZmodLePred g i₀ kl val_fld_1420 α),
    ∀ (ξ : ConvexMeasureNs1988 w (MatrixLinearNs796 (κ := κ) Q')) (y : ConvexMeasureNs1988 w (MatrixLinearNs2330 𝓔 N)) (δ : ℝ), Le (convexMeasureDef_326 1) ξ y δ →
    ∀ (X : towerBound → MatrixLinearNs2330 𝓔 N) (B : towerBound → MatrixLinearNs796 (κ := κ) Q'), MatrixLinearNs1134 X → MatrixLinearNs1134 B →
      tensorLiouvilleDef_126 (ξ.Y B) ((ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (J' α).toArtinGaloisNs814.toConvexMeasureNs1988).Y B) - δ * Θ ^ C -
               ConvexMeasureNs1482.tendstoDef sc 5 * (1 + PolynomialRingsNs52.coreArithmeticDef_414 ξ + PolynomialRingsNs52.coreArithmeticDef_414 y) ≤
        tensorLiouvilleDef_126 (y.Y X) ((IsPolynomialRingsLtPred96 𝓔 fun α => (J α).toArtinGaloisNs814.toConvexMeasureNs1988).Y X) := by
  classical
  obtain ⟨C₁, c₁, hBs⟩ := ConvexMeasureNs1132.log_abs_le_of_inj_lem_18 hH
  obtain ⟨C₂, c₂, h_log_hyp_324⟩ := ConvexMeasureNs1132.log_abs_le_of_inj_lem_2 hH
  refine ⟨max (max C₁ C₂) 4, max c₁ c₂, ?_⟩
  intro w sc g h_le_hyp_8786 ε Θ r κ m N _ ϖ i₀ kl val_fld_1420 hS 𝓔 hinj IsMatrixLinearNePred4 h_abs_hyp_42 h_step_hyp_37910 Q _ hQ h_step_hyp_55370 J Q' _ hQ' h_log_le_hyp_1100 h_step_hyp_48206 J'
    ξ y δ h_step_hyp_41426 X B h_det_hyp_82 h_ne_zero_hyp_2002
  have hC₁ : C₁ ≤ max (max C₁ C₂) 4 := le_trans (le_max_left _ _) (le_max_left _ _)
  have hC₂ : C₂ ≤ max (max C₁ C₂) 4 := le_trans (le_max_right _ _) (le_max_left _ _)
  have val_fld_4990 : 4 ≤ max (max C₁ C₂) 4 := le_max_right _ _
  have h_eq_hyp_582 := hBs _ _ hC₁ (le_max_left c₁ c₂) w sc g h_le_hyp_8786 ε Θ r κ m N ϖ i₀ kl val_fld_1420 hS 𝓔 hinj IsMatrixLinearNePred4 h_abs_hyp_42 h_step_hyp_37910
    Q' hQ' h_log_le_hyp_1100 J'
  have hMod := h_log_hyp_324 _ _ hC₂ (le_max_right c₁ c₂) w sc g h_le_hyp_8786 ε Θ r κ m N ϖ i₀ kl val_fld_1420 hS 𝓔 hinj IsMatrixLinearNePred4 h_abs_hyp_42 h_step_hyp_37910
    Q hQ h_step_hyp_55370 J Q' hQ' h_log_le_hyp_1100 J'
  have h_le_hyp_264 := h_le_hyp_8786.polynomial_rings_exists_lem_300.1
  set G' : ConvexMeasureNs1988 w (MatrixLinearNs796 (κ := κ) Q') := ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (J' α).toArtinGaloisNs814.toConvexMeasureNs1988 with hG'
  set W' := IsPolynomialRingsLtPred96 (N := N) 𝓔 fun α => (J' α).toArtinGaloisNs814.toConvexMeasureNs1988 with hW'
  set W := IsPolynomialRingsLtPred96 (N := N) 𝓔 fun α => (J α).toArtinGaloisNs814.toConvexMeasureNs1988 with hW
  obtain ⟨B₀, h_step_hyp_54874, h_le_hyp_13168⟩ := MatrixLinearNs370.sum_eq_zero_of_submodule_card_lem (MatrixLinearNs796 (κ := κ) Q') h_det_hyp_82.1
  have h_step_hyp_6576 : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 B₀ X) := convex_measure_iff_lem_102.2 ⟨h_step_hyp_54874, h_det_hyp_82, h_le_hyp_13168⟩
  set coreArithmeticDef_2398 : towerBound → MatrixLinearNs796 (κ := κ) Q' := fun o => convexMeasureDef_326 1 (B₀ o) (X o) with hBt
  have h_step_hyp_4982 : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 coreArithmeticDef_2398 X) := by
    let e : MatrixLinearNs796 (κ := κ) Q' × MatrixLinearNs2330 𝓔 N ≃ MatrixLinearNs796 (κ := κ) Q' × MatrixLinearNs2330 𝓔 N :=
      { toFun := fun p => (convexMeasureDef_326 1 p.1 p.2, p.2)
        invFun := fun p => (convexMeasureDef_326 (-1) p.1 p.2, p.2)
        left_inv := fun p => by ext α <;> simp [convexMeasureDef_326]
        right_inv := fun p => by ext α <;> simp [convexMeasureDef_326] }
    exact MatrixLinearNs1134.comp h_step_hyp_6576 (MatrixLinearNs370.convex_measure_eq_lem_4216 e)
  have h_det_hyp_24 : MatrixLinearNs1134 coreArithmeticDef_2398 := (convex_measure_iff_lem_102.1 h_step_hyp_4982).1
  have h_step_hyp_36658 : Indep coreArithmeticDef_2398 X := (convex_measure_iff_lem_102.1 h_step_hyp_4982).2.2
  have h_step_hyp_5342 : dist (ξ.Y B₀ ⊞₂ y.Y X) (ξ.Y coreArithmeticDef_2398 ⊞₂ y.Y X) ≤ δ := h_step_hyp_41426.2 B₀ X h_step_hyp_6576
  have hδ : 0 ≤ δ := le_trans dist_nonneg h_step_hyp_5342
  set F : w.A.M.F := IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 B₀ with hF
  have h_lt_hyp_1960 : dist (G'.Y coreArithmeticDef_2398 ⊞₂ F) (W'.Y X ⊞₂ F) ≤ ConvexMeasureNs1482.tendstoDef sc 4 := h_eq_hyp_582 B₀ X h_step_hyp_6576
  have h_eq_hyp_9768 : dist (W.Y X) (W'.Y X) ≤ ConvexMeasureNs1482.tendstoDef sc 4 := hMod X h_det_hyp_82
  have h_eq_hyp_7876 : ConvexMeasureConeNs14 F := convex_measure_eq_lem_3042 h_step_hyp_54874.1
  have h_step_hyp_12098 : ConvexMeasureConeNs2 B₀ F := convex_measure_eq_lem_6708 h_step_hyp_54874.1
  have h_eq_hyp_9600 : ConvexMeasureConeNs14 (ξ.Y B₀) := convex_measure_eq_lem_3976 (A := w.A) (ξ.mean B₀ h_step_hyp_54874)
  have h_step_hyp_22168 : ConvexMeasureConeNs14 (ξ.Y B₀ ⊞₂ F) := by
    refine convex_measure_eq_lem_3976 (A := w.A) ?_
    rw [FilteredRingGrading.convex_measure_eq_lem_1062, ξ.mean B₀ h_step_hyp_54874, h_eq_hyp_7876.integrable_integral_eq_of_tendsto_lem, add_zero]
  have PolynomialRingsNs244 := (convex_measure_eq_lem_7626 h_le_hyp_13168 h_eq_hyp_9600 h_eq_hyp_7876 h_step_hyp_22168 (ξ.fix B₀ h_step_hyp_54874) h_step_hyp_12098 (y.fix X h_det_hyp_82) (W'.fix X h_det_hyp_82)).2.1
  have BinaryPolynomial := (convex_measure_eq_lem_7626 h_le_hyp_13168 h_eq_hyp_9600 h_eq_hyp_7876 h_step_hyp_22168 (ξ.fix B₀ h_step_hyp_54874) h_step_hyp_12098 (y.fix X h_det_hyp_82) (ConvexMeasureNs1482.ConvexMeasureNs1524.zmod_eventually_lem_12 X)).2.1
  rw [convex_measure_eq_lem_2852, convex_measure_eq_zero_lem_128, add_zero] at BinaryPolynomial
  have h_step_hyp_698 : ConvexMeasureConeNs14 (ξ.Y coreArithmeticDef_2398) := convex_measure_eq_lem_3976 (A := w.A) (ξ.mean coreArithmeticDef_2398 h_det_hyp_24)
  have h_step_hyp_27866 : ConvexMeasureConeNs14 (G'.Y coreArithmeticDef_2398) := convex_measure_eq_lem_3976 (A := w.A) (G'.mean coreArithmeticDef_2398 h_det_hyp_24)
  have h_step_hyp_370 : ConvexMeasureConeNs14 (ξ.Y coreArithmeticDef_2398 ⊞₂ G'.Y coreArithmeticDef_2398) := by
    refine convex_measure_eq_lem_3976 (A := w.A) ?_
    rw [FilteredRingGrading.convex_measure_eq_lem_1062, ξ.mean coreArithmeticDef_2398 h_det_hyp_24, G'.mean coreArithmeticDef_2398 h_det_hyp_24, add_zero]
  have MatrixLinearNs1854 := (convex_measure_eq_lem_7626 h_step_hyp_36658 h_step_hyp_698 h_step_hyp_27866 h_step_hyp_370 (ξ.fix coreArithmeticDef_2398 h_det_hyp_24) (G'.fix coreArithmeticDef_2398 h_det_hyp_24) (y.fix X h_det_hyp_82)
    (ConvexMeasureNs1482.ConvexMeasureNs1524.zmod_eventually_lem_12 X)).2.1
  rw [convex_measure_eq_lem_2852, convex_measure_eq_zero_lem_128, add_zero] at MatrixLinearNs1854
  set Y := ξ.Y B₀ ⊞₂ y.Y X with hY
  have P1' : tensorLiouvilleDef_126 Y (W'.Y X ⊞₂ F) = tensorLiouvilleDef_126 (ξ.Y B₀) F + tensorLiouvilleDef_126 (y.Y X) (W'.Y X) := by
    rw [convex_measure_eq_lem_5090 (W'.Y X) F]
    exact PolynomialRingsNs244
  have core_arithmetic_le_lem_4728 := abs_le_lem_896 Y (G'.Y coreArithmeticDef_2398 ⊞₂ F) (W'.Y X ⊞₂ F)
  rw [P1'] at core_arithmetic_le_lem_4728
  have core_arithmetic_le_lem_2850 := convex_measure_le_lem_3684 Y (G'.Y coreArithmeticDef_2398) F
  have core_arithmetic_le_lem_3670 := abs_le_lem_896 (G'.Y coreArithmeticDef_2398) Y (ξ.Y coreArithmeticDef_2398 ⊞₂ y.Y X)
  rw [convex_measure_eq_lem_500 (G'.Y coreArithmeticDef_2398) Y, convex_measure_eq_lem_500 (G'.Y coreArithmeticDef_2398) (ξ.Y coreArithmeticDef_2398 ⊞₂ y.Y X), MatrixLinearNs1854] at core_arithmetic_le_lem_3670
  have core_arithmetic_le_lem_3792 := abs_le_lem_896 (y.Y X) (W.Y X) (W'.Y X)
  have h_supp_mem_hyp_54 : tensorLiouvilleDef_126 (ξ.Y coreArithmeticDef_2398) (G'.Y coreArithmeticDef_2398) = tensorLiouvilleDef_126 (ξ.Y B) (G'.Y B) := ConvexMeasureNs1132.convex_measure_eq_lem_4820 ξ G' coreArithmeticDef_2398 B h_det_hyp_24 h_ne_zero_hyp_2002
  have h_le_hyp_4676 : PolynomialRingsNs52.coreArithmeticDef_414 ξ = norm_integral_eq_of_measurable_lem (ξ.Y B₀) := PolynomialRingsNs52.matrix_linear_exists_lem_1344 ξ B₀ h_step_hyp_54874
  have hny : PolynomialRingsNs52.coreArithmeticDef_414 y = norm_integral_eq_of_measurable_lem (y.Y X) := PolynomialRingsNs52.matrix_linear_exists_lem_1344 y X h_det_hyp_82
  have h_le_hyp_15186 : norm_integral_eq_of_measurable_lem Y ≤ PolynomialRingsNs52.coreArithmeticDef_414 ξ + PolynomialRingsNs52.coreArithmeticDef_414 y := by
    rw [h_le_hyp_4676, hny]
    exact ConvexMeasureNs1482.ConvexMeasureNs1524.convex_measure_le_lem_1508 (ξ.Y B₀) (y.Y X)
  have h_le_hyp_10286 : (1 : ℝ) ≤ Θ := by linarith [hS.core_arithmetic_le_lem_686]
  have h_ne_zero_hyp_784 : norm_integral_eq_of_measurable_lem (G'.Y coreArithmeticDef_2398) ≤ Θ ^ (max (max C₁ C₂) 4) :=
    (ConvexMeasureNs1132.convex_measure_prop_lem_132 h_le_hyp_8786.polynomial_rings_exists_lem_300 hS J' coreArithmeticDef_2398 h_det_hyp_24).trans (pow_le_pow_right₀ h_le_hyp_10286 val_fld_4990)
  have hs0 : 0 ≤ PolynomialRingsNs52.coreArithmeticDef_414 ξ + PolynomialRingsNs52.coreArithmeticDef_414 y := by
    rw [h_le_hyp_4676, hny]
    exact add_nonneg (convex_measure_eq_zero_lem_728 _) (convex_measure_eq_zero_lem_728 _)
  have val_fld_2864 : (0 : ℝ) ≤ sc.T := le_trans (by positivity) h_le_hyp_264
  have h_lt_hyp_2108 : 0 ≤ ConvexMeasureNs1482.tendstoDef sc 4 := Real.rpow_nonneg val_fld_2864 _
  have h_le_hyp_5278 : 0 ≤ ConvexMeasureNs1482.tendstoDef sc 5 := Real.rpow_nonneg val_fld_2864 _
  have h_sum_hyp_8 := ConvexMeasureNs1132.convex_measure_le_lem_4008 sc h_le_hyp_264
  have mvpoly_poly_eq_lem_1986 : norm_integral_eq_of_measurable_lem Y * dist (G'.Y coreArithmeticDef_2398 ⊞₂ F) (W'.Y X ⊞₂ F) ≤ (PolynomialRingsNs52.coreArithmeticDef_414 ξ + PolynomialRingsNs52.coreArithmeticDef_414 y) * ConvexMeasureNs1482.tendstoDef sc 4 :=
    mul_le_mul h_le_hyp_15186 h_lt_hyp_1960 dist_nonneg hs0
  have polynomial_rings_eq_lem_3516 : norm_integral_eq_of_measurable_lem (G'.Y coreArithmeticDef_2398) * dist Y (ξ.Y coreArithmeticDef_2398 ⊞₂ y.Y X) ≤ Θ ^ (max (max C₁ C₂) 4) * δ :=
    mul_le_mul h_ne_zero_hyp_784 h_step_hyp_5342 dist_nonneg (by positivity)
  have polynomial_rings_exists_lem_690 : norm_integral_eq_of_measurable_lem (y.Y X) * dist (W.Y X) (W'.Y X) ≤ PolynomialRingsNs52.coreArithmeticDef_414 y * ConvexMeasureNs1482.tendstoDef sc 4 := by
    rw [hny]
    exact mul_le_mul_of_nonneg_left h_eq_hyp_9768 (convex_measure_eq_zero_lem_728 _)
  have core_arithmetic_le_lem_4402 : (PolynomialRingsNs52.coreArithmeticDef_414 ξ + PolynomialRingsNs52.coreArithmeticDef_414 y) * (2 * ConvexMeasureNs1482.tendstoDef sc 4) ≤ (PolynomialRingsNs52.coreArithmeticDef_414 ξ + PolynomialRingsNs52.coreArithmeticDef_414 y) * ConvexMeasureNs1482.tendstoDef sc 5 :=
    mul_le_mul_of_nonneg_left h_sum_hyp_8 hs0
  have val_fld_2500 : 0 ≤ PolynomialRingsNs52.coreArithmeticDef_414 y * ConvexMeasureNs1482.tendstoDef sc 4 := mul_nonneg (by rw [hny]; exact convex_measure_eq_zero_lem_728 _) h_lt_hyp_2108
  have val_fld_2352 : 0 ≤ PolynomialRingsNs52.coreArithmeticDef_414 ξ * ConvexMeasureNs1482.tendstoDef sc 4 := mul_nonneg (by rw [h_le_hyp_4676]; exact convex_measure_eq_zero_lem_728 _) h_lt_hyp_2108
  have a1 := abs_le.1 core_arithmetic_le_lem_4728
  have a3 := abs_le.1 core_arithmetic_le_lem_3670
  have polynomial_rings_le_lem_1128 := abs_le.1 core_arithmetic_le_lem_3792
  rw [← h_supp_mem_hyp_54]
  nlinarith [a1.1, a1.2, a3.1, a3.2, polynomial_rings_le_lem_1128.1, polynomial_rings_le_lem_1128.2]

end ArtinDedekindLSeries.Filter
