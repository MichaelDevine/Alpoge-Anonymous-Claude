module

public import Proofs.ArtinGalois.ArtinDedekindLSeriesSubmoduleRepIdeal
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

@[expose] public section

namespace ArtinDedekindLSeries

open NumberField

noncomputable section

theorem artin_galois_eq_of_rep_galois_lem {K L M : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Field M]
    [NumberField M] [Algebra K L] [Algebra K M] [Algebra L M] [IsScalarTower K L M]
    [IsGalois K L] [IsGalois K M] [IsGalois ℚ M] {V : Type} [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ Gal(L/K) V) {s : ℂ} (hs : 1 < s.re) :
    repSumDef (zetaLseriesDef_10 ρ) s = repSumDef (K := ℚ) (repDef_8 M ρ) s := by
  unfold repDef_8
  rw [CoreArithmeticNs70.artin_galois_prop_of_galois_lem_28 _ hs]
  unfold repSumDef idealNormIdealPrimeSpectrumDef
  congr 1
  funext vj
  rw [CoreArithmeticNs70.artin_galois_prop_of_prime_spectrum_galois_lem_10 (zetaLseriesDef_10 ρ) vj.1 (vj.2 + 1) (by omega)]

theorem artin_galois_prop_lem_1204 (hG : IsArtinGaloisEqPred1228) (hH : DiffNormStruct) (IsConvexMeasureExistsPred82 : DedekindZetaDiscrDiffStruct)
    (hR : InfPlaceGaloisIdealStruct) (h_step_hyp_3308 : AnalyticZeroFree.AllNumberFieldsZeroFreeAboveHalf) : PrimeSpectrumRepGaloisStruct2 := by
  obtain ⟨hB, -, -, h_step_hyp_36616, hMI, h_le_hyp_88, hInv, hI⟩ := hG
  intro K L _ _ _ _ _ _ V _ _ _ ρ P hP
  obtain ⟨M, _, _, _, _, _, _, _⟩ := ConvexMeasureNs392.PolynomialRingsStruct50 K L
  obtain ⟨W, _, _, _, ρ', h_le_hyp_10960, hdim⟩ := ConvexMeasureNs392.RepFinrankRepStruct (M := M) hI ρ
  have hm : (Nat.card Gal(M/ℚ) : ℂ)⁻¹ * ∑ g, repDef_8 M ρ g =
      (Module.finrank ℂ ρ.invariants : ℂ) := by
    rw [← hdim, ← h_le_hyp_88 Gal(M/ℚ) W ρ']
    simp_rw [h_le_hyp_10960]
  have hN : ∀ τ : Gal(M/ℚ), τ * τ = 1 → ∃ MatrixLinearNs1202 MatrixLinearNs1586 : ℕ,
      (repDef_8 M ρ 1 + repDef_8 M ρ τ) / 2 = MatrixLinearNs1202 ∧
      (repDef_8 M ρ 1 - repDef_8 M ρ τ) / 2 = MatrixLinearNs1586 ∧ Module.finrank ℂ ρ.invariants ≤ MatrixLinearNs1202 := by
    intro τ hτ
    obtain ⟨a, b, h1, h2, h3⟩ := hInv Gal(M/ℚ) W ρ' τ hτ
    refine ⟨a, b, ?_, ?_, hdim ▸ h3⟩
    · rw [← h_le_hyp_10960, ← h_le_hyp_10960, h1, h2]
      ring
    · rw [← h_le_hyp_10960, ← h_le_hyp_10960, h1, h2]
      ring
  by_cases h1 : Module.finrank ℂ V = 1
  · obtain ⟨ψ, hψ⟩ := ConvexMeasureNs392.artin_galois_eq_of_rep_finrank_lem_2 (M := M) ρ h1
    obtain ⟨f, g, hf, hg, hg0, h_ne_zero_hyp_186, hfz, hfe, hg1⟩ :=
      WittSubspaceNs1140.absDef_546 hH hR IsConvexMeasureExistsPred82 h_step_hyp_3308 h_step_hyp_36616 hMI (ι := Unit) (fun _ => artinGaloisDef_436 K M) (fun _ => ψ)
        (fun _ => 1) (repDef_8 M ρ) (fun x => by simp [hψ x]) _ hm hN
    refine ⟨f, g, hf, hg, hg0, h_ne_zero_hyp_186, hfz, fun s hs => ?_, fun _ => hg1 fun _ => zero_le_one⟩
    have h := CoreArithmeticNs70.ideal_norm_ideal_eq_of_prime_spectrum_rep_lem ρ P hP hs
    rwa [artin_galois_eq_of_rep_galois_lem (M := M) ρ hs, hfe s hs] at h
  · obtain ⟨ι, _, H, ψ, n, h_exists_hyp_268⟩ := hB Gal(M/ℚ) W ρ'
    have hχ : ∀ g, repDef_8 M ρ g = ∑ i, (n i : ℂ) * artinGaloisDef_1276 (H i) (ψ i) g := fun g => by
      rw [← h_le_hyp_10960 g, h_exists_hyp_268 g]
    obtain ⟨f, g, hf, hg, hg0, h_ne_zero_hyp_186, hfz, hfe, -⟩ :=
      WittSubspaceNs1140.absDef_546 hH hR IsConvexMeasureExistsPred82 h_step_hyp_3308 h_step_hyp_36616 hMI H ψ n _ hχ _ hm hN
    refine ⟨f, g, hf, hg, hg0, h_ne_zero_hyp_186, hfz, fun s hs => ?_, fun h => absurd h h1⟩
    have h := CoreArithmeticNs70.ideal_norm_ideal_eq_of_prime_spectrum_rep_lem ρ P hP hs
    rwa [artin_galois_eq_of_rep_galois_lem (M := M) ρ hs, hfe s hs] at h

theorem artin_galois_eq_lem_5886 (IsConvexMeasureExistsPred82 : DedekindZetaDiscrDiffStruct) (h_step_hyp_3308 : AnalyticZeroFree.AllNumberFieldsZeroFreeAboveHalf) : Statement2 :=
  WittSubspaceNs1140.zeta_lseries_eq_lem_2 IsConvexMeasureExistsPred82 h_step_hyp_3308

end

end ArtinDedekindLSeries
