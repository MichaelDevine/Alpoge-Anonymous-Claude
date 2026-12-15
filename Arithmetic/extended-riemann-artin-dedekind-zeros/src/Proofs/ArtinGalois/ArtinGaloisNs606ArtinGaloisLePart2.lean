module

public import Proofs.ArtinGalois.ArtinDedekindLSeriesCoreArithmeticNs2796
public import Proofs.ArtinGalois.ArtinDedekindLSeriesArtinGaloisLePart5
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureEqPart91

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace ArtinDedekindLSeries.ArtinGaloisNs414.ArtinGaloisNs606

open AnalyticZeroFree AnalyticZeroFree.Field PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem artin_galois_le_lem_2870 :
    ∀ (β₀ A a : ℝ) (K₀ Q cH : ℕ), ∃ c₀ : ℕ, ∀ h_le_hyp_6298 : ℕ, c₀ ≤ h_le_hyp_6298 → ∀ (convexMeasureDef_830 primitiveElementConstant c : ℕ) (B : ℝ), ∃ x₀ : ℝ,
    ∀ (ArtinGaloisNs846 : ArtinGaloisNs692 L β₀ A a c B) (R : ArtinGaloisNs1672 ArtinGaloisNs846 K₀ Q cH convexMeasureDef_830 h_le_hyp_6298 primitiveElementConstant), x₀ ≤ ArtinGaloisNs846.x →
    ∀ p ∈ R.artinGaloisDef_78, ∀ (X : R.ArtinGaloisNs1844 → towerBound → convexMeasureDef_696 ArtinGaloisNs846.w.D ArtinGaloisNs846.q) (artinGaloisDef_1172 : Fin ArtinGaloisNs846.I → towerBound → convexMeasureDef_696 ArtinGaloisNs846.w.D R.q'), R.IsArtinGaloisEqPred2044 X artinGaloisDef_1172 →
      (R.prop_fld_288 p.1).convex_measure_eq_lem_7024 ((R.prop_fld_288 p.1).nu_2 (R.artinGaloisDef_656 X artinGaloisDef_1172)) = 0 ∧
        dist ((R.prop_fld_288 p.1).nu_2 (R.artinGaloisDef_656 X artinGaloisDef_1172)) Chain2.o ≤ ArtinGaloisNs846.a₀ * Real.sqrt ArtinGaloisNs846.I * ArtinGaloisNs846.x ^ 4 := by
  intro β₀ A a K₀ Q cH
  obtain ⟨c₀, hc₀⟩ := ArtinDedekindLSeries.ArtinGaloisNs1578.artin_galois_le_lem_2752 (L := L) β₀ A a K₀ Q cH
  refine ⟨c₀, fun h_le_hyp_6298 h_le_hyp_5986 convexMeasureDef_830 primitiveElementConstant c B => ?_⟩
  obtain ⟨x₀, hx₀⟩ := hc₀ h_le_hyp_6298 h_le_hyp_5986 convexMeasureDef_830 primitiveElementConstant c B
  refine ⟨x₀, fun ArtinGaloisNs846 R hx p _ X artinGaloisDef_1172 h_ideal_le_hyp_2 => ⟨?_, ?_⟩⟩
  · exact ((R.prop_fld_288 p.1).norm_iff_lem.abs_eq_zero_lem_218 (R.artinGaloisDef_656 X artinGaloisDef_1172) (R.artinGaloisDef_656 X artinGaloisDef_1172)).2.1
  · calc dist ((R.prop_fld_288 p.1).nu_2 (R.artinGaloisDef_656 X artinGaloisDef_1172)) Chain2.o
          = dist ((R.prop_fld_288 p.1).norm_iff_lem.nu_2 (R.artinGaloisDef_656 X artinGaloisDef_1172)) ((R.prop_fld_288 p.1).norm_iff_lem.nu_2 0) :=
            congrArg (dist ((R.prop_fld_288 p.1).norm_iff_lem.nu_2 (R.artinGaloisDef_656 X artinGaloisDef_1172))) (R.prop_fld_288 p.1).norm_iff_lem.convex_measure_mem_lem_26.symm
      _ ≤ dist (R.artinGaloisDef_656 X artinGaloisDef_1172) 0 :=
          ((R.prop_fld_288 p.1).norm_iff_lem.abs_eq_zero_lem_218 _ _).1.trans
            (FilteredRingGrading.abs_le_lem_1176 (R.prop_fld_288 p.1).norm_iff_lem.convex_measure_eq_lem_1214 _ _)
      _ = norm_integral_eq_of_measurable_lem (R.artinGaloisDef_656 X artinGaloisDef_1172) := rfl
      _ ≤ ArtinGaloisNs846.a₀ * Real.sqrt ArtinGaloisNs846.I * ArtinGaloisNs846.x ^ 4 := hx₀ ArtinGaloisNs846 R hx X artinGaloisDef_1172 h_ideal_le_hyp_2

end ArtinDedekindLSeries.ArtinGaloisNs414.ArtinGaloisNs606
