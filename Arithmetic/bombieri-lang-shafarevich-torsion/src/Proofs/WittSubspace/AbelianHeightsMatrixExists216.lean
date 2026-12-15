module

public import Proofs.ArtinGalois.CoreArithmeticNs3868ArtinGaloisLt
import Proofs.ConvexMeasure.AbelianHeightsSumLeMatrix
import Proofs.MatrixLinear.AbelianHeightsRealisationMatrixLinearAbs
import Proofs.ConvexMeasure.AbelianHeightsConvexMeasureExists
import Proofs.ArtinGalois.AbelianHeightsRealizeMvpolyPolyEq
import Proofs.ConvexMeasure.AbelianHeightsMatrix132
import Proofs.SchemesCurves.AbelianHeightsSchemesCurvesEqPart3
import Proofs.ArtinGalois.AbelianHeightsLePrimeSpectrum
import Proofs.ArtinGalois.AbelianHeightsArtinGaloisEqPart2
import Proofs.ArtinGalois.AbelianHeightsEq428
import Proofs.ArtinGalois.AbelianHeightsArtinGalois2014
import Proofs.CoreArithmetic.AbelianHeightsCoreArithmetic3686
import Proofs.ArtinGalois.AbelianHeightsIff270
import Proofs.MatrixLinear.AbelianHeightsIffPrimeSpectrum
import Proofs.ArtinGalois.AbelianHeightsTraceIff278
import Proofs.ArtinGalois.AbelianHeightsArtinGaloisEqPart8
import Proofs.ArtinGalois.AbelianHeightsArtinGaloisEqPart5
import Proofs.ArtinGalois.AbelianHeightsLt86
import Proofs.ArtinGalois.AbelianHeightsCoreSeparableExistsIdeal
import Proofs.ArtinGalois.AbelianHeightsCoreSumEqZero
import Proofs.SchemesCurves.AbelianHeightsSchemesCurvesEqPart7
import Proofs.AbelianHeights.ValuationIffPrimeSpectrum
import Proofs.SchemesCurves.AbelianHeightsSchemesCurvesEqPart8
import Proofs.WittSubspace.AbelianHeightsWittSubspaceMvpoly
import Proofs.CoreArithmetic.AbelianHeightsCoreArithmeticEqPart65
import Proofs.ConvexMeasure.AbelianHeightsRealizeMvpolyPolyEq
import Proofs.ConvexMeasure.AbelianHeightsRealisationMatrixLinearAbs
import Proofs.CoreArithmetic.AbelianHeightsNormEqMatrix
import Proofs.WittSubspace.AbelianHeightsInfPlaceSum
import Proofs.ArtinGalois.AbelianHeightsDiffEqMvpoly
import Proofs.WittSubspace.AbelianHeightsInfPlaceProd
import Proofs.CoreArithmetic.AbelianHeightsSumMem724
import Proofs.PolynomialRings.AbelianHeightsModelPolynomialRings446
import Proofs.CoreArithmetic.AbelianHeightsFinrankCardEq
import Proofs.ArtinGalois.AbelianHeightsBaseChangeArtinGalois1002
import Proofs.ArtinGalois.AbelianHeightsPrimeSpectrumIdealPart2
import Proofs.WittSubspace.AbelianHeightsWittSubspaceExists
import Proofs.CoreArithmetic.AbelianHeightsCoreArithmeticLePart5

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights

open MvPolynomial IsDedekindDomain NumberField MeasureTheory Module CoreArithmeticNs3868

private theorem matrix_exists_lem_216 {g M : ℕ} (hM : 0 < M) {N₁ δ : ℕ} {b₀ : ℝ}
    (hN₁ : 0 < N₁) (hb₀ : 0 < b₀) (h_le_hyp_4390 : IsMatrixDetNormLePred g M b₀)
    (h_step_hyp_42394 : IsMvpolyPolyMatrixExistsPred18 g M hM) (h_step_hyp_31798 : IsMvpolyPolyMatrixLtPred16 g M hM δ)
    (h_step_hyp_9082 : IsMvpolyPolyMatrixEqPred4 g M hM) :
    ∀ τ : Matrix (Fin g) (Fin g) ℂ, Siegel τ →
      ∀ (L : Type) [Field L] [NumberField L] (i : L →+* ℂ) (y : CoreArithmeticNs3768 g M → L),
        IsAbelianHeightsExistsPred10 i (matrixDef_668 M τ) y → (∃ ζ : L, IsPrimitiveRoot ζ (M ^ 2)) →
        IsMatrixPropPred16 L i τ M →
        ∀ (F : Type) [Field F] [Algebra L F] (ρ : MvPolynomial (CoreArithmeticNs3768 g M) L →ₐ[L] F),
          IsMvpolyPolyPropPred40 L i τ M F ρ → IsMvpolyPolyPropPred62 hM ρ y N₁ →
          ∀ m : AbelianHeightsNs168 L (mvpolyPolyDef_804 hM ρ) g, m.Regular2 →
            y ≠ 0 ∧ ∃ a : L, a ≠ 0 ∧
              (∀ w : HeightOneSpectrum (𝓞 L),
                ((Real.log (FinitePlace.mk w a) - 2 * Real.log (⨆ c, FinitePlace.mk w (y c)) +
                  Real.log (FinitePlace.mk w ((N₁ * δ.factorial ^ (4 * g) : ℕ) : L)) : ℝ) :
                    EReal) ≤ m.PrimeSpectrumInjPrimeSpectrumStruct w) ∧
              ∀ s : L →+* ℂ, ((Real.log ‖s a‖ - 2 * Real.log (⨆ c, ‖s (y c)‖) +
                Real.log ((2 * Real.pi) ^ g * Real.sqrt b₀) : ℝ) : EReal) ≤
                  ((1 / 2 : ℝ) : EReal) * ENNReal.log (m.IsCoeffNormSumEqPred s) := by
  have h_step_hyp_28710 := convex_measure_eq_lem_7588
  have h_step_hyp_44440 := diff_eq_lem_64
  have h_step_hyp_30940 := convex_measure_eq_lem_2368 convex_measure_eq_lem_4018
    artin_galois_eq_lem_4254
  have h_step_hyp_20278 := schemes_curves_eq_lem_3632
  have hGE := artin_galois_eq_lem_6680
  have h_step_hyp_45946 := artin_galois_eq_lem_9372
  have h_step_hyp_56386 := witt_subspace_prop_lem_280 artin_galois_eq_lem_864
    artin_galois_eq_lem_10044 core_arithmetic_prop_lem_3686
    artin_galois_eq_lem_10132 matrix_linear_eq_lem_12656
    artin_galois_eq_lem_788 artin_galois_eq_lem_2316
    prime_eq_lem_128 coeff_mem_lem_126
    artin_galois_eq_lem_828 artin_galois_eq_lem_9722 schemes_curves_eq_lem_4040
  have h_step_hyp_13192 := val_iff_lem_360
  have h_step_hyp_10230 := schemes_curves_eq_lem_2848
  have h_step_hyp_12754 := witt_subspace_eq_lem_3310
  have h_step_hyp_26470 := core_arithmetic_eq_lem_7962
  have h_step_hyp_18914 := convex_measure_eq_lem_6860
  have h_step_hyp_58062 := mvpoly_poly_exists_lem_62
  have h_step_hyp_6240 := core_arithmetic_eq_lem_11930
  intro τ hτ L _ _ i y hy hζ h_step_hyp_50860 F _ _ ρ hρ hnorm m hm
  have hy0 : y ≠ 0 := by
    rintro rfl
    obtain ⟨inf_place_fld_8, h_le_hyp_8596⟩ := hy
    have h0 : ∀ c, matrixDef_668 M τ c = 0 := fun c => by
      have := congrFun h_le_hyp_8596 c
      simpa using this
    have h := h_le_hyp_4390 τ hτ
    simp only [h0, norm_zero, Real.iSup_const_zero] at h
    norm_num at h
    linarith
  obtain ⟨m₀, hBI, hs⟩ := hnorm
  have h_step_hyp_61424 : ρ (X (IsMatrixLinearLtPred38 hM)) ≠ 0 := by
    intro h0
    have hmem : X (IsMatrixLinearLtPred38 hM) ∈ RingHom.ker ρ := RingHom.mem_ker.mpr h0
    rw [show RingHom.ker ρ = mvpolyPolyIdealDef_176 L i τ M from hρ] at hmem
    obtain ⟨z, hz⟩ := h_step_hyp_28710 g M τ hτ (IsMatrixLinearLtPred38 hM)
    apply hz
    have := congrFun (RingHom.mem_ker.mp hmem) z
    simpa [MvPolynomial.eval₂Hom_X'] using this
  have h_step_hyp_18804 : ∀ {τ' : Matrix (Fin g) (Fin g) ℂ} {σ : CoreArithmeticNs3768 g M ≃ CoreArithmeticNs3768 g M}
      {ε : CoreArithmeticNs3768 g M → ℂ} {κ : ℂ} {s : L →+* ℂ}, Siegel τ' → (∀ c, ‖ε c‖ = 1) →
      (fun c => ε c * matrixDef_668 M τ' (σ c)) = κ • (s ∘ y) → κ ≠ 0 := by
    intro τ' σ ε κ s hτ' hε hκ h_le_hyp_5262
    have h0 : ∀ c, matrixDef_668 M τ' c = 0 := fun c => by
      have h := congrFun hκ (σ.symm c)
      simp only [h_le_hyp_5262, zero_smul, Pi.zero_apply, Equiv.apply_symm_apply] at h
      rcases mul_eq_zero.mp h with h' | h'
      · have := hε (σ.symm c)
        rw [h', norm_zero] at this
        exact absurd this zero_ne_one
      · exact h'
    have h := h_le_hyp_4390 τ' hτ'
    simp only [h0, norm_zero, Real.iSup_const_zero] at h
    norm_num at h
    linarith
  have h_ne_zero_hyp_2014 : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  obtain ⟨τ', σ, ε, κ, hτ', hε, det_exists_lem_30, hκ, h_eq_hyp_8974⟩ := hs i
  obtain ⟨a, ha, sumDef_264⟩ := h_step_hyp_20278 h_step_hyp_44440 h_step_hyp_30940 g M hM L F ρ i τ' σ ε m m₀
    (κ ^ 2 * (2 * Real.pi * Complex.I) ^ g) hτ' hε det_exists_lem_30
    (h_step_hyp_9082 τ hτ L i y hy F ρ hρ i τ' σ ε hτ' hε det_exists_lem_30)
    (h_step_hyp_42394 τ hτ L i y hy hζ h_step_hyp_50860 F ρ hρ i τ' σ ε hτ' hε det_exists_lem_30)
    (mul_ne_zero (pow_ne_zero _ (h_step_hyp_18804 hτ' hε hκ)) (pow_ne_zero _ h_ne_zero_hyp_2014)) h_eq_hyp_8974 hm
  refine ⟨hy0, a, ha, fun w => ?_, fun s => ?_⟩
  · have hfp := h_step_hyp_12754 hGE h_step_hyp_45946 h_step_hyp_56386 h_step_hyp_13192 h_step_hyp_10230 g M hM L y F ρ m m₀ a N₁ δ h_step_hyp_61424 hy0 ha hN₁ hBI
      (h_step_hyp_31798 τ hτ L i y hy F ρ hρ) sumDef_264 w
    apply h_step_hyp_26470 g L _ m w
    intro L' _ _ _ K' _ _ _ _ _ _ w' hinj hadj h_step_hyp_28640
    obtain ⟨O, h1, h2, -, h4⟩ := hfp L' K' w' hinj hadj h_step_hyp_28640
    exact ⟨O, h1, h2, h4⟩
  · obtain ⟨τ', σ, ε, κ, hτ', hε, det_exists_lem_30, hκ, h_eq_hyp_8974⟩ := hs s
    have h1 := h_step_hyp_44440 g M hM L F ρ s τ' σ ε m m₀ (algebraMap L _ a) hτ' hε det_exists_lem_30 sumDef_264
    have h2 := h_step_hyp_58062 g M L F ρ s τ' σ ε hτ' hε det_exists_lem_30 a
    have hc : ∀ᵐ z, mvpolyPolyDef_400 hM m s τ' σ ε z =
        s a * κ ^ 2 * (2 * Real.pi * Complex.I) ^ g := by
      filter_upwards [h1, h2, h_eq_hyp_8974] with z e1 e2 matrix_linear_eq_lem_9940
      rw [e1, matrix_linear_eq_lem_9940]
      change mvpolyPolyDef_1036 s τ' σ ε ρ (algebraMap L F a) z * _ = _
      rw [e2]
      ring
    have hle := h_step_hyp_18914 g M hM L F ρ s τ' σ ε m _ hτ' hε det_exists_lem_30
      (h_step_hyp_9082 τ hτ L i y hy F ρ hρ s τ' σ ε hτ' hε det_exists_lem_30) hc
    have hr := h_step_hyp_6240 g M L s τ' σ ε y a κ b₀ _ ha hb₀ hε hκ (h_le_hyp_4390 τ' hτ') (hm s).2.ne hle
    rw [ENNReal.log_pos_real (hm s).1.ne' (hm s).2.ne, ← EReal.coe_mul]
    exact EReal.coe_le_coe_iff.mpr hr

theorem witt_subspace_eq_lem_278 : IsArtinGaloisLtPred62 := by
  intro L R N δ b hIn hR hAlg g
  obtain ⟨hL, h₁⟩ := hIn g
  refine ⟨Nat.mul_pos hL (hR g), fun M hM h_prod_dvd_hyp_2 d => ?_⟩
  have hdvd : L g ∣ M := (dvd_mul_right _ _).trans h_prod_dvd_hyp_2
  have hrel : R g ∣ M := (dvd_mul_left _ _).trans h_prod_dvd_hyp_2
  obtain ⟨hN₁, hb₀, h_step_hyp_55808, h_le_hyp_4390, h_step_hyp_42394, h_step_hyp_31798, h_step_hyp_9082⟩ := h₁ M hM hdvd
  have hloc := matrix_exists_lem_216 hM hN₁ hb₀ h_le_hyp_4390 h_step_hyp_42394 h_step_hyp_31798 h_step_hyp_9082
  have hN : 0 < N g M * (δ g M).factorial ^ (4 * g) :=
    Nat.mul_pos hN₁ (pow_pos (Nat.factorial_pos _) _)
  have hb : 0 < (2 * Real.pi) ^ g * Real.sqrt (b g M) :=
    mul_pos (pow_pos (by positivity) _) (Real.sqrt_pos.mpr hb₀)
  intro τ hτ K _ _ i y hd hy hζ h_step_hyp_50860 F _ _ ρ hρ m hm
  obtain ⟨K₁, _, _, _, i₁, hi₁, -, core_arithmetic_eq_lem_7230⟩ := h_step_hyp_55808 τ hτ K i y hy hζ h_step_hyp_50860
  have hclosed : ∀ k : mvpolyPolyDef_804 hM ρ, IsAlgebraic K k →
      k ∈ Set.range (algebraMap K (mvpolyPolyDef_804 hM ρ)) :=
    hAlg g M hM hrel τ hτ K i y hy h_step_hyp_50860 hζ F ρ hρ
  obtain ⟨F₁, _, _, ρ₁, φ, h_le_hyp_12318, h_step_hyp_4944, hcomp⟩ :=
    artin_galois_eq_lem_6414 g M hM τ K i K₁ i₁ F ρ hτ hi₁ hρ h_step_hyp_50860 hclosed
  obtain ⟨m', hm', hle⟩ := core_arithmetic_prop_lem_278 coeff_eq_lem_854
    polynomial_rings_eq_lem_5558 core_arithmetic_eq_lem_19936
    (core_arithmetic_prop_lem_2052 coeff_eq_lem_376 prime_spectrum_eq_lem_8)
    g K K₁ (mvpolyPolyDef_804 hM ρ) (mvpolyPolyDef_804 hM ρ₁) φ hcomp
    (fun x hx => hclosed x hx.isAlgebraic) m hm
  have hy₁ : IsAbelianHeightsExistsPred10 i₁ (matrixDef_668 M τ) (algebraMap K K₁ ∘ y) := by
    obtain ⟨κ, hκ⟩ := hy
    refine ⟨κ, ?_⟩
    rw [hκ, ← hi₁]
    rfl
  have hζ₁ : ∃ ζ : K₁, IsPrimitiveRoot ζ (M ^ 2) := by
    obtain ⟨ζ, hζ⟩ := hζ
    exact ⟨algebraMap K K₁ ζ, hζ.map_of_injective (algebraMap K K₁).injective⟩
  obtain ⟨hy0, a, ha, hfin, h_mem_hyp_368⟩ :=
    hloc τ hτ K₁ i₁ _ hy₁ hζ₁ h_step_hyp_4944 F₁ ρ₁ h_le_hyp_12318 (core_arithmetic_eq_lem_7230 F₁ ρ₁ h_le_hyp_12318) m' hm'
  have key := witt_subspace_ne_zero_lem_202 g K₁ _ m' (CoreArithmeticNs3768 g M) _ a _ _ hy0 ha hN hb
    hfin h_mem_hyp_368
  rw [log_height_log_eq_lem_4 K K₁ _ y] at key
  have hn : (0 : ℝ) < Module.finrank K K₁ := Nat.cast_pos.mpr Module.finrank_pos
  have h_finrank_hyp_4 : (Module.finrank ℚ K₁ : ℝ) = d * Module.finrank K K₁ := by
    rw [← hd, ← Module.finrank_mul_finrank ℚ K K₁]
    push_cast
    ring
  apply witt_subspace_le_lem_532 hn
  refine hle.trans (key.trans (le_of_eq ?_))
  congr 1
  rw [h_finrank_hyp_4, logSqrtDef_8]
  ring

end Arithmetic2.AbelianHeights
