import Proofs.PolynomialRings.AbelianHeightsPolynomialRingsDvd
import Proofs.PolynomialRings.CoreArithmeticNs2522PolynomialRings1450
import Proofs.CoreArithmetic.AbelianHeightsCoreArithmetic2332
import Proofs.ArtinGalois.AbelianHeightsRootsMvpolyPolyMvpoly
import Proofs.CoreArithmetic.AbelianHeightsCoreArithmeticLePart5
import Proofs.PolynomialRings.AbelianHeightsModelPolynomialRings446
import Proofs.CoreArithmetic.AbelianHeightsFinrankCardEq
import Proofs.CoreArithmetic.AbelianHeightsSumMem724
import Proofs.ArtinGalois.AbelianHeightsBaseChangeArtinGalois1002
import Proofs.ArtinGalois.AbelianHeightsPrimeSpectrumIdealPart2
import Proofs.CoreArithmetic.AbelianHeightsCoreArithmeticLtPart2
import Proofs.PolynomialRings.AbelianHeightsPolynomialRingsLt

namespace Arithmetic2.AbelianHeights

open CoreArithmeticNs2522

theorem polynomial_rings_eq_lem_6038 (hP : IsPolynomialRingsExistsPred408) : IsAbelianHeightsExistsPred248 := by
  intro g
  obtain ⟨M₁, hM₁, h₁⟩ := polynomial_rings_exists_lem_702 g
  obtain ⟨M₂, hM₂, h₂⟩ := hP g
  refine ⟨M₁ * M₂ * polynomialRingsDef_48 g,
    Nat.mul_pos (Nat.mul_pos hM₁ hM₂) (matrix_exists_lem_288 g), fun M hM hd => ?_⟩
  obtain ⟨δ, b₀, hb₀, polynomial_rings_le_of_mvpoly_poly_lem_152, IsPolyCoeffNatDegLePred6, hsep⟩ :=
    h₁ M hM ((Dvd.intro (M₂ * polynomialRingsDef_48 g) (by ring)).trans hd)
  obtain ⟨N₁, hN₁, hpres⟩ := h₂ M hM ((Dvd.intro_left M₁ (by ring) :
    M₂ ∣ M₁ * M₂) |>.trans ((Dvd.intro (polynomialRingsDef_48 g) rfl).trans hd))
  exact ⟨N₁, δ, b₀, hN₁, hb₀, hpres, polynomial_rings_le_of_mvpoly_poly_lem_152,
    polynomial_rings_prop_lem_82 hM ((Dvd.intro_left _ rfl).trans hd), IsPolyCoeffNatDegLePred6, hsep⟩

theorem polynomial_rings_eq_lem_3444 : IsFinrankExistsPred58 :=
  core_arithmetic_prop_lem_278 coeff_eq_lem_854 polynomial_rings_eq_lem_5558
    core_arithmetic_eq_lem_19936
    (core_arithmetic_prop_lem_2052 coeff_eq_lem_376 prime_spectrum_eq_lem_8)

theorem polynomial_rings_prop_lem_656 (hP : IsPolynomialRingsExistsPred408)
    (hT : IsMatrixPrimeEqPred) : IsMvpolyPolyFinrankExistsPred66 :=
  core_arithmetic_prop_lem_2332 (polynomial_rings_eq_lem_6038 hP) (prime_eq_lem_260 hT)
    polynomial_rings_eq_lem_3444


open MvPolynomial IsDedekindDomain NumberField MeasureTheory Module in
theorem polynomial_rings_prop_lem_832 (hIn : IsAbelianHeightsExistsPred248) (h_step_hyp_28710 : IsMatrixExistsPred62)
    (h_step_hyp_44440 : IsMvpolyPolyMatrixLtPred24) (val_fld_1256 : IsDiffCompactNormExistsPred)
    (h_step_hyp_61004 : IsMvpolyPolyMatrixExistsPred16) (h_step_hyp_30940 : IsAbelianHeightsEqPred928)
    (h_step_hyp_20278 : IsAbelianHeightsEqPred1090) (hGE : IsPrimeSpectrumValIffPred) (h_step_hyp_45946 : IsPrimeSpectrumExistsPred2)
    (h_step_hyp_57816 : IsPrimeSpectrumFinrankPrimeLePred) (h_step_hyp_13192 : IsPrimeSpectrumEqPred)
    (h_step_hyp_10230 : IsAbelianHeightsEqPred334) (h_step_hyp_12754 : IsAbelianHeightsEqPred1116) (h_step_hyp_26470 : IsPrimeSpectrumInjEqPred2)
    (h_step_hyp_18914 : IsMvpolyPolyMatrixLtPred20) (h_step_hyp_58062 : IsMvpolyPolyMatrixEqPred14) (h_step_hyp_6240 : IsMatrixDetNormNeZeroPred2)
    (h_step_hyp_6654 : IsPrimeSpectrumFinPlaceLogNeZeroPred) (h_step_hyp_47220 : IsMvpolyPolyMatrixLtPred8) (h_step_hyp_14410 : IsLogHeightFinrankEqPred2)
    (hAlg : ∀ (g M : ℕ) (hM : 0 < M), polynomialRingsDef_48 g ∣ M → IsMvpolyPolyMatrixExistsPred8 g M hM)
    (hBC : IsFinrankExistsPred58) : IsMvpolyPolyFinrankExistsPred66 := by
  intro g
  obtain ⟨M₁, hM₁, h₁⟩ := witt_subspace_exists_lem_110 hIn h_step_hyp_28710 h_step_hyp_44440 (h_step_hyp_30940 val_fld_1256 h_step_hyp_61004) h_step_hyp_20278 hGE h_step_hyp_45946
    h_step_hyp_57816 h_step_hyp_13192 h_step_hyp_10230 h_step_hyp_12754 h_step_hyp_26470 h_step_hyp_18914 h_step_hyp_58062 h_step_hyp_6240 g
  refine ⟨M₁ * polynomialRingsDef_48 g, Nat.mul_pos hM₁ (matrix_exists_lem_288 g), fun M hM h_prod_dvd_hyp_2 d => ?_⟩
  have hdvd : M₁ ∣ M := (dvd_mul_right _ _).trans h_prod_dvd_hyp_2
  have hrel : polynomialRingsDef_48 g ∣ M := (dvd_mul_left _ _).trans h_prod_dvd_hyp_2
  obtain ⟨N, b, N₁, hN, hb, h_step_hyp_55808, hloc⟩ := h₁ M hM hdvd
  refine ⟨d * (Real.log N - Real.log b), fun τ hτ L _ _ i y hd hy hζ h_step_hyp_50860 F _ _ ρ hρ m hm => ?_⟩
  obtain ⟨L₁, _, _, _, i₁, hi₁, -, core_arithmetic_eq_lem_7230⟩ := h_step_hyp_55808 τ hτ L i y hy hζ h_step_hyp_50860
  have hclosed : ∀ k : mvpolyPolyDef_804 hM ρ, IsAlgebraic L k →
      k ∈ Set.range (algebraMap L (mvpolyPolyDef_804 hM ρ)) :=
    hAlg g M hM hrel τ hτ L i y hy h_step_hyp_50860 hζ F ρ hρ
  obtain ⟨F₁, _, _, ρ₁, φ, h_le_hyp_12318, h_step_hyp_4944, hcomp⟩ := h_step_hyp_47220 g M hM τ L i L₁ i₁ F ρ hτ hi₁ hρ h_step_hyp_50860 hclosed
  obtain ⟨m', hm', hle⟩ := hBC g L L₁ (mvpolyPolyDef_804 hM ρ) (mvpolyPolyDef_804 hM ρ₁) φ hcomp
    (fun x hx => hclosed x hx.isAlgebraic) m hm
  have hy₁ : IsAbelianHeightsExistsPred10 i₁ (matrixDef_668 M τ) (algebraMap L L₁ ∘ y) := by
    obtain ⟨κ, hκ⟩ := hy
    refine ⟨κ, ?_⟩
    rw [hκ, ← hi₁]
    rfl
  have hζ₁ : ∃ ζ : L₁, IsPrimitiveRoot ζ (M ^ 2) := by
    obtain ⟨ζ, hζ⟩ := hζ
    exact ⟨algebraMap L L₁ ζ, hζ.map_of_injective (algebraMap L L₁).injective⟩
  obtain ⟨hy0, a, ha, hfin, h_mem_hyp_368⟩ :=
    hloc τ hτ L₁ i₁ _ hy₁ hζ₁ h_step_hyp_4944 F₁ ρ₁ h_le_hyp_12318 (core_arithmetic_eq_lem_7230 F₁ ρ₁ h_le_hyp_12318) m' hm'
  have key := h_step_hyp_6654 g L₁ _ m' (CoreArithmeticNs3768 g M) _ a N b hy0 ha hN hb hfin h_mem_hyp_368
  rw [h_step_hyp_14410 L L₁ _ y] at key
  have hn : (0 : ℝ) < Module.finrank L L₁ := Nat.cast_pos.mpr Module.finrank_pos
  have h_finrank_hyp_4 : (Module.finrank ℚ L₁ : ℝ) = d * Module.finrank L L₁ := by
    rw [← hd, ← Module.finrank_mul_finrank ℚ L L₁]
    push_cast
    ring
  apply witt_subspace_le_lem_532 hn
  refine hle.trans (key.trans (le_of_eq ?_))
  congr 1
  rw [h_finrank_hyp_4]
  ring

theorem polynomial_rings_prop_lem_1202 (hIn : IsAbelianHeightsExistsPred248)
    (hAlg : ∀ (g M : ℕ) (hM : 0 < M), polynomialRingsDef_48 g ∣ M → IsMvpolyPolyMatrixExistsPred8 g M hM)
    (hBC : IsFinrankExistsPred58) : IsMvpolyPolyFinrankExistsPred66 :=
  polynomial_rings_prop_lem_832 hIn convex_measure_eq_lem_7588 diff_eq_lem_64
    convex_measure_eq_lem_4018 artin_galois_eq_lem_4254
    convex_measure_eq_lem_2368 schemes_curves_eq_lem_3632
    artin_galois_eq_lem_6680 artin_galois_eq_lem_9372
    (witt_subspace_prop_lem_280 artin_galois_eq_lem_864 artin_galois_eq_lem_10044
      core_arithmetic_prop_lem_3686 artin_galois_eq_lem_10132
      matrix_linear_eq_lem_12656 artin_galois_eq_lem_788
      artin_galois_eq_lem_2316 prime_eq_lem_128
      coeff_mem_lem_126 artin_galois_eq_lem_828 artin_galois_eq_lem_9722
      schemes_curves_eq_lem_4040)
    val_iff_lem_360 schemes_curves_eq_lem_2848 witt_subspace_eq_lem_3310
    core_arithmetic_eq_lem_7962 convex_measure_eq_lem_6860 mvpoly_poly_exists_lem_62
    core_arithmetic_eq_lem_11930 witt_subspace_ne_zero_lem_202 artin_galois_eq_lem_6414
    log_height_log_eq_lem_4 hAlg hBC

theorem polynomial_rings_prop_lem_634 (hP : IsPolynomialRingsExistsPred408)
    (hAC : IsCoreArithmeticLtPred54) : IsMvpolyPolyFinrankExistsPred66 :=
  polynomial_rings_prop_lem_1202 (polynomial_rings_eq_lem_6038 hP)
    (fun g M hM hd => hAC g M hM (polynomial_rings_prop_lem_82 hM hd)) polynomial_rings_eq_lem_3444

end Arithmetic2.AbelianHeights
