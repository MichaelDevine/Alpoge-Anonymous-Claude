module

public import Proofs.ArtinGalois.ArtinDedekindLSeriesCoreArithmeticNs2796
public import Proofs.ConvexMeasure.QuantitativeLogExpGalois
public import Proofs.ArtinGalois.ArtinGaloisNs2096ArtinGaloisLe
public import Proofs.ArtinGalois.ArtinDedekindLSeriesArtinGaloisLePart5
public import Proofs.ArtinGalois.ArtinDedekindLSeriesCoreArithmeticLe

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace ArtinDedekindLSeries.ArtinGaloisNs948.ArtinGaloisNs2716

open AnalyticZeroFree AnalyticZeroFree.Field PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem artin_galois_le_of_sqrt_lem_2 {I s x d D : ℝ} (hI : 0 ≤ I) (hx : 1 ≤ x) (core_arithmetic_exists_lem_828 : 0 ≤ d) (hD0 : 0 ≤ D)
    (hd : d ^ 2 ≤ I * x ^ (-25 : ℝ)) (hD : D ≤ s * Real.sqrt I * x ^ 2) :
    d * D ≤ I * s * x ^ (-8 : ℝ) := by
  have hx0 : 0 < x := lt_of_lt_of_le one_pos hx
  have hsq : Real.sqrt I ^ 2 = I := Real.sq_sqrt hI
  have h_step_hyp_48100 : (x ^ (-10 : ℝ)) ^ 2 = x ^ (-20 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx0.le]; norm_num
  have h_le_hyp_6742 : x ^ (-25 : ℝ) ≤ x ^ (-20 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx (by norm_num)
  have he : 0 ≤ Real.sqrt I * x ^ (-10 : ℝ) :=
    mul_nonneg (Real.sqrt_nonneg _) (Real.rpow_nonneg hx0.le _)
  have h_le_hyp_7622 : d ≤ Real.sqrt I * x ^ (-10 : ℝ) := by
    have h2 : d ^ 2 ≤ (Real.sqrt I * x ^ (-10 : ℝ)) ^ 2 := by
      rw [mul_pow, hsq, h_step_hyp_48100]; exact hd.trans (mul_le_mul_of_nonneg_left h_le_hyp_6742 hI)
    nlinarith
  have h_dvd_hyp_98 : x ^ (-10 : ℝ) * x ^ 2 = x ^ (-8 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_add hx0]; norm_num
  calc d * D ≤ (Real.sqrt I * x ^ (-10 : ℝ)) * (s * Real.sqrt I * x ^ 2) := mul_le_mul h_le_hyp_7622 hD hD0 he
    _ = Real.sqrt I ^ 2 * s * (x ^ (-10 : ℝ) * x ^ 2) := by ring
    _ = I * s * x ^ (-8 : ℝ) := by rw [hsq, h_dvd_hyp_98]

theorem matrixMatrixDef_8 (hH : AnalyticZeroFree.Field.Quantitative.IsExpGaloisExistsPred L) :
    ∀ (β₀ A a : ℝ) (K₀ Q cH : ℕ), ∃ c₀ : ℕ, ∀ h_le_hyp_6298 : ℕ, c₀ ≤ h_le_hyp_6298 → ∀ (convexMeasureDef_830 primitiveElementConstant c : ℕ) (B : ℝ), ∃ x₀ : ℝ,
    ∀ (ArtinGaloisNs846 : ArtinGaloisNs692 L β₀ A a c B) (R : ArtinGaloisNs1672 ArtinGaloisNs846 K₀ Q cH convexMeasureDef_830 h_le_hyp_6298 primitiveElementConstant), x₀ ≤ ArtinGaloisNs846.x →
    ∀ v : R.supp → Fin ArtinGaloisNs846.I → SchemesCurvesNs564.ConvexMeasureNs1294 L, (∀ p b, (R.L' p).IsArtinGaloisExistsPred552 ArtinGaloisNs846.mvpolyPolyMvpolyDef_106 (ArtinGaloisNs846.card_le_lem_296 p.1) (v p b)) →
    ∀ (X : R.ArtinGaloisNs1844 → towerBound → convexMeasureDef_696 ArtinGaloisNs846.w.D ArtinGaloisNs846.q) (artinGaloisDef_1172 : Fin ArtinGaloisNs846.I → towerBound → convexMeasureDef_696 ArtinGaloisNs846.w.D R.q'), R.IsArtinGaloisEqPred2044 X artinGaloisDef_1172 →
      ∀ p ∈ R.card_le_of_mvpoly_poly_lem_20,
        (R.prop_fld_288 p.1).b (R.IsZmodZmodExistsPred8 X ⊞₂ R.CoreArithmeticNs1604 X artinGaloisDef_1172) ((R.prop_fld_288 p.1).nu_2 (R.convexMeasureDef_140 p.1 p.2 (v p) X artinGaloisDef_1172)) ≤
          (R.prop_fld_288 p.1).b
              ((haveI := ArtinGaloisNs846.val_fld_724
                core_arithmetic_prop_lem_1546 Finset.univ fun k => R.ℛ.matrix_linear_exists_lem_470 ((R.L' p).IsSubmoduleIffPred ((R.L' p).flat ArtinGaloisNs846.a₀ (R.S k))) ArtinGaloisNs846.q (X k)) ⊞₂
                R.CoreArithmeticNs1604 X artinGaloisDef_1172)
              ((R.prop_fld_288 p.1).nu_2 (R.convexMeasureDef_140 p.1 p.2 (v p) X artinGaloisDef_1172)) +
            ArtinGaloisNs846.I * ArtinGaloisNs846.card_le_lem_296 p.1 * ArtinGaloisNs846.x ^ (-8 : ℝ) := by
  intro β₀ A a K₀ Q cH
  obtain ⟨c₁, hc₁⟩ := ArtinDedekindLSeries.ArtinGaloisNs2096.artin_galois_prop_lem_2096 (L := L) β₀ A a K₀ Q cH
  obtain ⟨c₂, hc₂⟩ := ArtinDedekindLSeries.ArtinGaloisNs1578.artin_galois_prop_lem_1472 (L := L) β₀ A a K₀ Q cH
  refine ⟨max c₁ c₂, fun h_le_hyp_6298 h_le_hyp_5986 convexMeasureDef_830 primitiveElementConstant c B => ?_⟩
  obtain ⟨x₁, hx₁⟩ := hc₁ h_le_hyp_6298 (le_of_max_le_left h_le_hyp_5986) convexMeasureDef_830 primitiveElementConstant c B
  obtain ⟨x₂, hx₂⟩ := hc₂ h_le_hyp_6298 (le_of_max_le_right h_le_hyp_5986) convexMeasureDef_830 primitiveElementConstant c B
  refine ⟨max 1 (max x₁ x₂), fun ArtinGaloisNs846 R hx v core_arithmetic_eq_lem_15176 X artinGaloisDef_1172 h_ideal_le_hyp_2 p hp => ?_⟩
  have hx1 : 1 ≤ ArtinGaloisNs846.x := (le_max_left _ _).trans hx
  have hd := hx₁ ArtinGaloisNs846 R ((le_max_left _ _).trans ((le_max_right _ _).trans hx)) p X artinGaloisDef_1172 h_ideal_le_hyp_2
  have hN := hx₂ ArtinGaloisNs846 R ((le_max_right _ _).trans ((le_max_right _ _).trans hx)) p hp (v p) (fun b => core_arithmetic_eq_lem_15176 p b)
    X artinGaloisDef_1172 h_ideal_le_hyp_2
  have h_sum_hyp_258 : PlacedTensorLiouville.mass_2 (ArtinGaloisNs846.w.W.M.Sub Unit) = 1 := by rw [ConvexMeasureNs826.sum_mem_lem_2074]; exact ArtinGaloisNs846.w.W.mass
  have hvol := ((R.prop_fld_288 p.1).norm_iff_lem.abs_eq_zero_lem_218 (R.convexMeasureDef_140 p.1 p.2 (v p) X artinGaloisDef_1172) (R.convexMeasureDef_140 p.1 p.2 (v p) X artinGaloisDef_1172)).2.1
  have hdn : dist ((R.prop_fld_288 p.1).nu_2 (R.convexMeasureDef_140 p.1 p.2 (v p) X artinGaloisDef_1172)) Chain2.o ≤ norm_integral_eq_of_measurable_lem (R.convexMeasureDef_140 p.1 p.2 (v p) X artinGaloisDef_1172) := by
    have h0 := (R.prop_fld_288 p.1).norm_iff_lem.abs_eq_zero_lem_38 (R.convexMeasureDef_140 p.1 p.2 (v p) X artinGaloisDef_1172)
    have h2 := FilteredRingGrading.convex_measure_eq_lem_4926 h_sum_hyp_258 (R.convexMeasureDef_140 p.1 p.2 (v p) X artinGaloisDef_1172)
    have h3 := convex_measure_eq_zero_lem_728 (R.convexMeasureDef_140 p.1 p.2 (v p) X artinGaloisDef_1172).matrix_linear_eq_lem_3254
    have h4 := convex_measure_eq_zero_lem_728 (R.convexMeasureDef_140 p.1 p.2 (v p) X artinGaloisDef_1172)
    have h5 : norm_integral_eq_of_measurable_lem (R.convexMeasureDef_140 p.1 p.2 (v p) X artinGaloisDef_1172).matrix_linear_eq_lem_3254 ≤ norm_integral_eq_of_measurable_lem (R.convexMeasureDef_140 p.1 p.2 (v p) X artinGaloisDef_1172) := by
      nlinarith [sq_nonneg (R.convexMeasureDef_140 p.1 p.2 (v p) X artinGaloisDef_1172).integrable_integral_eq_of_tendsto_lem]
    exact h0.le.trans h5
  haveI := ArtinGaloisNs846.val_fld_724
  have hl := ArtinDedekindLSeries.ArtinGaloisNs2806.core_arithmetic_le_lem_1526 (R.prop_fld_288 p.1) (R.IsZmodZmodExistsPred8 X ⊞₂ R.CoreArithmeticNs1604 X artinGaloisDef_1172)
    ((core_arithmetic_prop_lem_1546 Finset.univ fun k => R.ℛ.matrix_linear_exists_lem_470 ((R.L' p).IsSubmoduleIffPred ((R.L' p).flat ArtinGaloisNs846.a₀ (R.S k))) ArtinGaloisNs846.q (X k)) ⊞₂ R.CoreArithmeticNs1604 X artinGaloisDef_1172)
    hvol
  have prod_prop_lem : dist (R.IsZmodZmodExistsPred8 X ⊞₂ R.CoreArithmeticNs1604 X artinGaloisDef_1172)
      ((core_arithmetic_prop_lem_1546 Finset.univ fun k => R.ℛ.matrix_linear_exists_lem_470 ((R.L' p).IsSubmoduleIffPred ((R.L' p).flat ArtinGaloisNs846.a₀ (R.S k))) ArtinGaloisNs846.q (X k)) ⊞₂
        R.CoreArithmeticNs1604 X artinGaloisDef_1172) ≤
      dist (R.IsZmodZmodExistsPred8 X) (core_arithmetic_prop_lem_1546 Finset.univ fun k => R.ℛ.matrix_linear_exists_lem_470 ((R.L' p).IsSubmoduleIffPred ((R.L' p).flat ArtinGaloisNs846.a₀ (R.S k))) ArtinGaloisNs846.q (X k)) := by
    simpa using convex_measure_eq_lem_7224 (R.IsZmodZmodExistsPred8 X) (R.CoreArithmeticNs1604 X artinGaloisDef_1172)
      (core_arithmetic_prop_lem_1546 Finset.univ fun k => R.ℛ.matrix_linear_exists_lem_470 ((R.L' p).IsSubmoduleIffPred ((R.L' p).flat ArtinGaloisNs846.a₀ (R.S k))) ArtinGaloisNs846.q (X k)) (R.CoreArithmeticNs1604 X artinGaloisDef_1172)
  have hI : (0 : ℝ) ≤ ArtinGaloisNs846.I := Nat.cast_nonneg _
  have key := artin_galois_le_of_sqrt_lem_2 hI hx1 dist_nonneg dist_nonneg hd (hdn.trans hN)
  have hm := mul_le_mul_of_nonneg_right prod_prop_lem (dist_nonneg (x := (R.prop_fld_288 p.1).nu_2 (R.convexMeasureDef_140 p.1 p.2 (v p) X artinGaloisDef_1172))
    (y := Chain2.o))
  rw [abs_le] at hl
  linarith [hl.2, hm, key]

end ArtinDedekindLSeries.ArtinGaloisNs948.ArtinGaloisNs2716

end
