module

public import Proofs.ArtinGalois.ArtinDedekindLSeriesSubmoduleRepIdeal
public import Proofs.ArtinGalois.ArtinDedekindLSeriesArtinGaloisEq
public import Proofs.ArtinGalois.ArtinDedekindLSeriesStatement2
public import Proofs.ArtinGalois.WittSubspaceNs1140ArtinGaloisLe
public import Proofs.ZetaLSeries.WittSubspaceNs1140DiscrAbsNe
public import Proofs.ArtinGalois.ArtinDedekindLSeriesRep8
public import Proofs.ArtinGalois.ConvexMeasureNs392PolynomialRingsStruct50
public import Proofs.ArtinGalois.ConvexMeasureNs392WittSubspace24
public import Proofs.ArtinGalois.CoreArithmeticNs70IdealNormIdealPart2
public import Proofs.ArtinGalois.CoreArithmeticNs70ArtinGaloisPrimePart2
public import Proofs.ArtinGalois.CoreArithmeticNs70IdealNormIdeal
public import Proofs.ArtinGalois.CoreArithmeticNs70ArtinGaloisPrimePart4
public import Proofs.ConvexMeasure.ArtinDedekindLSeriesConvexMeasureSum
public import Proofs.ArtinGalois.AnalyticZeroFreeIdealNormIdealPart2

@[expose] public section

namespace ArtinDedekindLSeries

open NumberField

noncomputable section

theorem artin_galois_prop_of_galois_lem_24 (hG : IsArtinGaloisEqPred1228) (hH : DiffNormStruct) (IsConvexMeasureExistsPred82 : DedekindZetaDiscrDiffStruct) (hR : InfPlaceGaloisIdealStruct)
    (h_step_hyp_3308 : AnalyticZeroFree.AllNumberFieldsZeroFreeAboveHalf)
    (hQ : ∀ (L : Type) [Field L] [NumberField L] [IsGalois ℚ L],
      Nonempty (ConvexMeasureNs50 (AnalyticZeroFree.idealDiscrPrimeDef L)) → IsConvexMeasureExistsPred46 (AnalyticZeroFree.idealDiscrPrimeDef L)) :
    PrimeSpectrumRepGaloisStruct := by
  obtain ⟨hB, h_step_hyp_56208, val_fld_5022, h_step_hyp_36616, hMI, h_le_hyp_88, -, hI⟩ := hG
  intro K L _ _ _ _ _ _ V _ _ _ ρ P hP
  obtain ⟨M, _, _, _, _, _, _, _⟩ := ConvexMeasureNs392.PolynomialRingsStruct50 K L
  obtain ⟨W, _, _, _, ρ', h_le_hyp_10960, hdim⟩ := ConvexMeasureNs392.RepFinrankRepStruct (M := M) hI ρ
  obtain ⟨ι, _, H, ψ, n, h_exists_hyp_268⟩ := hB Gal(M/ℚ) W ρ'
  have hχ : ∀ g, repDef_8 M ρ g = ∑ i, (n i : ℂ) * artinGaloisDef_1276 (H i) (ψ i) g := fun g => by
    rw [← h_le_hyp_10960 g, h_exists_hyp_268 g]
  have hpos : IsSumLePred22 (repDef_8 M ρ) := fun θ hθ => by
    have h := h_step_hyp_56208 Gal(M/ℚ) W ρ' θ hθ
    simp_rw [h_le_hyp_10960] at h
    exact h
  have hm : (Nat.card Gal(M/ℚ) : ℂ)⁻¹ * ∑ g, repDef_8 M ρ g =
      (Module.finrank ℂ ρ.invariants : ℂ) := by
    rw [← hdim, ← h_le_hyp_88 Gal(M/ℚ) W ρ']
    simp_rw [h_le_hyp_10960]
  have hE : ∀ D : ConvexMeasureNs50 (AnalyticZeroFree.idealDiscrPrimeDef M), ∑ σ, D.matrixLinearDef_20 0 σ = 0 →
      (∀ γ : ℝ, 0 ≤ (∑ σ, D.matrixLinearDef_20 γ σ).re) → ∀ γ : ℝ, IsSumLePred104 (D.matrixLinearDef_20 γ) :=
    fun D h0 _ γ => D.convex_measure_prop_of_sum_lem_12 (hQ M ⟨D⟩) (AnalyticZeroFree.discr_prime_lt_lem M) h0 γ
  obtain ⟨f, hf, hfz, hfe⟩ := WittSubspaceNs1140.convexMeasureDef_908 hH hR IsConvexMeasureExistsPred82 h_step_hyp_3308 h_step_hyp_36616 val_fld_5022 hMI hE H ψ n _ hχ hpos _ hm
  refine ⟨f, hf, hfz, fun s hs => ?_⟩
  have h := CoreArithmeticNs70.ideal_norm_ideal_eq_of_prime_spectrum_rep_lem ρ P hP hs
  rwa [artin_galois_eq_of_rep_galois_lem (M := M) ρ hs, hfe s hs] at h

theorem artin_galois_prop_of_galois_lem_48 (hG : IsArtinGaloisEqPred1228) (hH : DiffNormStruct) (IsConvexMeasureExistsPred82 : DedekindZetaDiscrDiffStruct)
    (hR : InfPlaceGaloisIdealStruct) (h_step_hyp_3308 : AnalyticZeroFree.AllNumberFieldsZeroFreeAboveHalf)
    (hQ : ∀ (L : Type) [Field L] [NumberField L] [IsGalois ℚ L],
      Nonempty (ConvexMeasureNs50 (AnalyticZeroFree.idealDiscrPrimeDef L)) → IsConvexMeasureExistsPred46 (AnalyticZeroFree.idealDiscrPrimeDef L)) :
    RepGaloisStruct := by
  intro K L _ _ _ _ _ _ V _ _ _ ρ
  refine ⟨fun v => CoreArithmeticNs70.artin_galois_prop_of_prime_spectrum_rep_lem ρ v, fun P hP => ?_⟩
  obtain ⟨f, hf, -, hfe⟩ := artin_galois_prop_of_galois_lem_24 hG hH IsConvexMeasureExistsPred82 hR h_step_hyp_3308 hQ K L V ρ P hP
  exact ⟨f, hf, hfe⟩

theorem artin_galois_prop_of_galois_lem_42 (hG : IsArtinGaloisEqPred1228) (hH : DiffNormStruct) (IsConvexMeasureExistsPred82 : DedekindZetaDiscrDiffStruct)
    (hR : InfPlaceGaloisIdealStruct) (h_step_hyp_3308 : AnalyticZeroFree.AllNumberFieldsZeroFreeAboveHalf)
    (hQ : ∀ (L : Type) [Field L] [NumberField L] [IsGalois ℚ L],
      Nonempty (ConvexMeasureNs50 (AnalyticZeroFree.idealDiscrPrimeDef L)) → IsConvexMeasureExistsPred46 (AnalyticZeroFree.idealDiscrPrimeDef L)) :
    ArtinHolomorphyProp := by
  intro K L _ _ _ _ _ _ V _ _ _ ρ _ hirr hnt
  refine ⟨fun v => CoreArithmeticNs70.artin_galois_prop_of_prime_spectrum_rep_lem ρ v, fun P hP => ?_⟩
  obtain ⟨f, hf, -, hfe⟩ := artin_galois_prop_of_galois_lem_24 hG hH IsConvexMeasureExistsPred82 hR h_step_hyp_3308 hQ K L V ρ P hP
  have hinv : ∀ g, ∀ x ∈ ρ.invariants, ρ g x ∈ ρ.invariants := by
    intro g x hx h
    rw [hx g]
    exact hx h
  have h0 : Module.finrank ℂ ρ.invariants = 0 := by
    rcases hirr ρ.invariants hinv with h | h
    · rw [h]
      simp
    · exfalso
      obtain ⟨g, hg⟩ := hnt
      apply hg
      ext x
      have hx : x ∈ ρ.invariants := h ▸ Submodule.mem_top
      exact hx g
  refine ⟨f, hf, fun s hs => ?_⟩
  simpa [h0] using hfe s hs

end

end ArtinDedekindLSeries
