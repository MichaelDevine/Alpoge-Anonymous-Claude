module

public import Proofs.ArtinGalois.ArtinDedekindLSeriesCoreArithmeticNs2796
public import Proofs.ConvexMeasure.QuantitativeLogExpGalois
public import Proofs.ArtinGalois.ArtinGaloisNs948ArtinGaloisLe
public import Proofs.ArtinGalois.ArtinGaloisNs948ArtinGalois246

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace ArtinDedekindLSeries

open AnalyticZeroFree AnalyticZeroFree.Field PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem ArtinGaloisNs1672.artin_galois_prop_lem_828 (hH : AnalyticZeroFree.Field.Quantitative.IsExpGaloisExistsPred L) :
    ∀ (β₀ A a : ℝ) (K₀ Q cH : ℕ), ∃ c₀ : ℕ, ∀ h_le_hyp_6298 : ℕ, c₀ ≤ h_le_hyp_6298 → ∀ (convexMeasureDef_830 primitiveElementConstant c : ℕ) (B : ℝ), ∃ x₀ : ℝ,
    ∀ (ArtinGaloisNs846 : ArtinGaloisNs692 L β₀ A a c B) (R : ArtinGaloisNs1672 ArtinGaloisNs846 K₀ Q cH convexMeasureDef_830 h_le_hyp_6298 primitiveElementConstant), x₀ ≤ ArtinGaloisNs846.x →
    ∀ v : R.supp → Fin ArtinGaloisNs846.I → SchemesCurvesNs564.ConvexMeasureNs1294 L, (∀ p b, (R.L' p).IsArtinGaloisExistsPred552 ArtinGaloisNs846.mvpolyPolyMvpolyDef_106 (ArtinGaloisNs846.card_le_lem_296 p.1) (v p b)) →
    ∀ (X : R.ArtinGaloisNs1844 → towerBound → convexMeasureDef_696 ArtinGaloisNs846.w.D ArtinGaloisNs846.q) (artinGaloisDef_1172 : Fin ArtinGaloisNs846.I → towerBound → convexMeasureDef_696 ArtinGaloisNs846.w.D R.q'), R.IsArtinGaloisEqPred2044 X artinGaloisDef_1172 →
      (∀ p ∈ R.card_le_of_mvpoly_poly_lem_20,
        (R.prop_fld_288 p.1).b (R.IsZmodZmodExistsPred8 X ⊞₂ R.CoreArithmeticNs1604 X artinGaloisDef_1172) ((R.prop_fld_288 p.1).nu_2 (R.convexMeasureDef_140 p.1 p.2 (v p) X artinGaloisDef_1172)) ≤
            ∑ b, ((R.L' p).A : ℝ) * sumDef_566 ArtinGaloisNs846.mvpolyPolyMvpolyDef_106 ((R.L' p).convex_measure_ne_zero_lem_166 (v p b)) + ArtinGaloisNs846.card_le_lem_296 p.1 * R.logCardDef +
              (ArtinGaloisNs846.I + 1) * ArtinGaloisNs846.card_le_lem_296 p.1 * ArtinGaloisNs846.x ^ (-8 : ℝ) ∧
          ArtinGaloisNs846.card_le_lem_296 p.1 * R.logCardDef - (ArtinGaloisNs846.I + 1) * ArtinGaloisNs846.card_le_lem_296 p.1 * ArtinGaloisNs846.x ^ (-8 : ℝ) ≤
            (R.prop_fld_288 p.1).b (R.CoreArithmeticNs1604 X artinGaloisDef_1172) ((R.prop_fld_288 p.1).nu_2 (R.convexMeasureDef_140 p.1 p.2 (v p) X artinGaloisDef_1172))) ∧
      ∀ p ∈ R.artinGaloisDef_78, ArtinGaloisNs846.matrix_linear_mem_lem_514 * R.logCardDef - ArtinGaloisNs846.matrix_linear_mem_lem_514 * ArtinGaloisNs846.x ^ (-8 : ℝ) ≤
        (R.prop_fld_288 p.1).b (R.CoreArithmeticNs1604 X artinGaloisDef_1172) ((R.prop_fld_288 p.1).nu_2 (R.artinGaloisDef_656 X artinGaloisDef_1172)) := by
  intro β₀ A a K₀ Q cH
  obtain ⟨c₁, h₁⟩ := ArtinGaloisNs948.artin_galois_prop_lem_662 hH β₀ A a K₀ Q cH
  obtain ⟨c₂, h₂⟩ := ArtinGaloisNs948.artin_galois_prop_lem_246 hH β₀ A a K₀ Q cH
  refine ⟨max c₁ c₂, fun h_le_hyp_6298 hc convexMeasureDef_830 primitiveElementConstant c B => ?_⟩
  obtain ⟨x₁, hx₁⟩ := h₁ h_le_hyp_6298 (le_trans (le_max_left _ _) hc) convexMeasureDef_830 primitiveElementConstant c B
  obtain ⟨x₂, hx₂⟩ := h₂ h_le_hyp_6298 (le_trans (le_max_right _ _) hc) convexMeasureDef_830 primitiveElementConstant c B
  refine ⟨max x₁ x₂, fun ArtinGaloisNs846 R hx v core_arithmetic_eq_lem_15176 X artinGaloisDef_1172 hU => ⟨?_, ?_⟩⟩
  · exact hx₁ ArtinGaloisNs846 R (le_trans (le_max_left _ _) hx) v core_arithmetic_eq_lem_15176 X artinGaloisDef_1172 hU
  · exact hx₂ ArtinGaloisNs846 R (le_trans (le_max_right _ _) hx) v core_arithmetic_eq_lem_15176 X artinGaloisDef_1172 hU

end ArtinDedekindLSeries
