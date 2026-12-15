module
public import Proofs.AbelianHeights.MatrixAbsMatrix
public import Proofs.ArtinGalois.AbelianHeightsArtinGaloisPred36
public import Proofs.ArtinGalois.AbelianHeightsArtinGaloisEq
public import Proofs.ArtinGalois.AbelianHeightsDerivationLe128
public import Proofs.MatrixLinear.AbelianHeightsSumsFinrankPrimeExists
public import Proofs.ArtinGalois.AbelianHeightsHelpersArtinGalois200
public import Proofs.AbelianHeights.MvpolyPoly1234
public import Proofs.ArtinGalois.AbelianHeightsPrimeSpectrumIdeal
public import Proofs.MatrixLinear.AbelianHeightsMvpolyPolyMatrix

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights

open MvPolynomial IsDedekindDomain NumberField MeasureTheory Module

theorem witt_subspace_exists_lem_110 (hIn : IsAbelianHeightsExistsPred248) (h_step_hyp_28710 : IsMatrixExistsPred62)
    (h_step_hyp_44440 : IsMvpolyPolyMatrixLtPred24) (h_step_hyp_30940 : IsMvpolyPolyMatrixExistsPred88)
    (h_step_hyp_20278 : IsAbelianHeightsEqPred1090) (hGE : IsPrimeSpectrumValIffPred) (h_step_hyp_45946 : IsPrimeSpectrumExistsPred2)
    (h_step_hyp_56386 : IsPrimeSpectrumFinrankPrimeLePred) (h_step_hyp_13192 : IsPrimeSpectrumEqPred) (h_step_hyp_10230 : IsAbelianHeightsEqPred334)
    (h_step_hyp_12754 : IsAbelianHeightsEqPred1116) (h_step_hyp_26470 : IsPrimeSpectrumInjEqPred2) (h_step_hyp_18914 : IsMvpolyPolyMatrixLtPred20)
    (h_step_hyp_58062 : IsMvpolyPolyMatrixEqPred14) (h_step_hyp_6240 : IsMatrixDetNormNeZeroPred2) (g : ℕ) :
    ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, ∀ hM : 0 < M, M₀ ∣ M → ∃ (N : ℕ) (b : ℝ) (N₁ : ℕ), 0 < N ∧ 0 < b ∧
      IsFinrankMatrixExistsPred2 g M hM N₁ ∧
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
                  Real.log (FinitePlace.mk w (N : L)) : ℝ) : EReal) ≤ m.PrimeSpectrumInjPrimeSpectrumStruct w) ∧
              ∀ s : L →+* ℂ, ((Real.log ‖s a‖ - 2 * Real.log (⨆ c, ‖s (y c)‖) + Real.log b : ℝ) : EReal) ≤
                ((1 / 2 : ℝ) : EReal) * ENNReal.log (m.IsCoeffNormSumEqPred s) := by
  obtain ⟨M₁, hM₁, h₁⟩ := hIn g
  refine ⟨M₁, hM₁, fun M hM hdvd => ?_⟩
  obtain ⟨N₁, δ, b₀, hN₁, hb₀, h_step_hyp_55808, h_le_hyp_4390, h_step_hyp_42394, h_step_hyp_31798, h_step_hyp_9082⟩ := h₁ M hM hdvd
  refine ⟨N₁ * δ.factorial ^ (4 * g), (2 * Real.pi) ^ g * Real.sqrt b₀, N₁,
    Nat.mul_pos hN₁ (pow_pos (Nat.factorial_pos δ) _),
    mul_pos (pow_pos (by positivity) _) (Real.sqrt_pos.mpr hb₀), h_step_hyp_55808,
    fun τ hτ L _ _ i y hy hζ h_step_hyp_50860 F _ _ ρ hρ hnorm m hm => ?_⟩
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
    have hc : ∀ᵐ z, mvpolyPolyDef_400 hM m s τ' σ ε z = s a * κ ^ 2 * (2 * Real.pi * Complex.I) ^ g := by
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

theorem witt_subspace_prop_lem_280 (h_step_hyp_16202 : IsArtinGaloisExistsPred336)
    (h_step_hyp_11290 : IsArtinGaloisEqPred546) (h_step_hyp_29386 : IsArtinGaloisEqPred802)
    (h_step_hyp_50864 : PolyCoeffValStruct2) (h_step_hyp_4962 : IsArtinGaloisEqPred1870)
    (h_step_hyp_26690 : IsArtinGaloisLePred62) (h_step_hyp_42854 : IsArtinGaloisEqPred272)
    (h_step_hyp_35014 : IsArtinGaloisEqPred208) (h_step_hyp_6650 : IsArtinGaloisEqPred1842)
    (h_step_hyp_63410 : IsArtinGaloisEqPred94) (h_step_hyp_24022 : IsFinrankPrimeValExistsPred4)
    (h_step_hyp_56386 : IsArtinGaloisEqPred1736) : IsPrimeSpectrumFinrankPrimeLePred :=
  have hU : ArtinGaloisStruct186 := h_step_hyp_4962 h_step_hyp_50864
  h_step_hyp_56386 (artin_galois_eq_lem_8454 (h_step_hyp_29386 (h_step_hyp_11290 h_step_hyp_16202))
    (h_step_hyp_35014 (artin_galois_prop_lem_348 h_step_hyp_26690 (h_step_hyp_42854 hU)))
    (artin_galois_eq_lem_10314 (h_step_hyp_6650 hU)
      (artin_galois_eq_lem_5714 (h_step_hyp_63410 hU h_step_hyp_26690 (h_step_hyp_42854 hU)))) (val_le_lem_140 (matrix_linear_eq_lem_10862 h_step_hyp_24022 hU)))

theorem witt_subspace_prop_lem_700 (hIn : IsAbelianHeightsExistsPred248) (h_step_hyp_28710 : IsMatrixExistsPred62)
    (h_step_hyp_44440 : IsMvpolyPolyMatrixLtPred24) (val_fld_1256 : IsDiffCompactNormExistsPred)
    (h_step_hyp_61004 : IsMvpolyPolyMatrixExistsPred16) (h_step_hyp_30940 : IsAbelianHeightsEqPred928)
    (h_step_hyp_20278 : IsAbelianHeightsEqPred1090) (hGE : IsPrimeSpectrumValIffPred) (h_step_hyp_45946 : IsPrimeSpectrumExistsPred2)
    (h_step_hyp_57816 : IsPrimeSpectrumFinrankPrimeLePred) (h_step_hyp_13192 : IsPrimeSpectrumEqPred)
    (h_step_hyp_10230 : IsAbelianHeightsEqPred334) (h_step_hyp_12754 : IsAbelianHeightsEqPred1116) (h_step_hyp_26470 : IsPrimeSpectrumInjEqPred2)
    (h_step_hyp_18914 : IsMvpolyPolyMatrixLtPred20) (h_step_hyp_58062 : IsMvpolyPolyMatrixEqPred14) (h_step_hyp_6240 : IsMatrixDetNormNeZeroPred2) :
    IsMvpolyPolyMatrixExistsPred130 := by
  intro g
  obtain ⟨M₀, h_step_hyp_8892, h⟩ := witt_subspace_exists_lem_110 hIn h_step_hyp_28710 h_step_hyp_44440 (h_step_hyp_30940 val_fld_1256 h_step_hyp_61004) h_step_hyp_20278 hGE h_step_hyp_45946
    h_step_hyp_57816 h_step_hyp_13192 h_step_hyp_10230 h_step_hyp_12754 h_step_hyp_26470 h_step_hyp_18914 h_step_hyp_58062 h_step_hyp_6240 g
  refine ⟨M₀, h_step_hyp_8892, fun M hM hdvd => ?_⟩
  obtain ⟨N, b, N₁, hN, hb, -, hloc⟩ := h M hM hdvd
  refine ⟨N, b, N₁, hN, hb, fun τ hτ L _ _ i y hy hζ h_step_hyp_50860 F _ _ ρ hρ hnorm m hm => ?_⟩
  obtain ⟨-, a, ha, hfin, h_mem_hyp_368⟩ := hloc τ hτ L i y hy hζ h_step_hyp_50860 F ρ hρ hnorm m hm
  exact ⟨a, ha, hfin, h_mem_hyp_368⟩

theorem witt_subspace_le_lem_532 {c r : ℝ} {x : EReal} (hc : 0 < c)
    (h : (c : EReal) * x ≤ ((c * r : ℝ) : EReal)) : x ≤ (r : EReal) := by
  induction x using EReal.rec with
  | bot => exact bot_le
  | top =>
    rw [EReal.coe_mul_top_of_pos hc] at h
    exact absurd h (not_le.mpr (EReal.coe_lt_top _))
  | coe x =>
    rw [← EReal.coe_mul, EReal.coe_le_coe_iff] at h
    exact EReal.coe_le_coe_iff.mpr (le_of_mul_le_mul_left h hc)

theorem witt_subspace_prop_lem_104 (hIn : IsAbelianHeightsExistsPred248) (h_step_hyp_28710 : IsMatrixExistsPred62)
    (h_step_hyp_44440 : IsMvpolyPolyMatrixLtPred24) (val_fld_1256 : IsDiffCompactNormExistsPred)
    (h_step_hyp_61004 : IsMvpolyPolyMatrixExistsPred16) (h_step_hyp_30940 : IsAbelianHeightsEqPred928)
    (h_step_hyp_20278 : IsAbelianHeightsEqPred1090) (hGE : IsPrimeSpectrumValIffPred) (h_step_hyp_45946 : IsPrimeSpectrumExistsPred2)
    (h_step_hyp_57816 : IsPrimeSpectrumFinrankPrimeLePred) (h_step_hyp_13192 : IsPrimeSpectrumEqPred)
    (h_step_hyp_10230 : IsAbelianHeightsEqPred334) (h_step_hyp_12754 : IsAbelianHeightsEqPred1116) (h_step_hyp_26470 : IsPrimeSpectrumInjEqPred2)
    (h_step_hyp_18914 : IsMvpolyPolyMatrixLtPred20) (h_step_hyp_58062 : IsMvpolyPolyMatrixEqPred14) (h_step_hyp_6240 : IsMatrixDetNormNeZeroPred2)
    (h_step_hyp_6654 : IsPrimeSpectrumFinPlaceLogNeZeroPred) (h_step_hyp_47220 : IsMvpolyPolyMatrixLtPred8) (h_step_hyp_14410 : IsLogHeightFinrankEqPred2)
    (hAlg : ∀ (g M : ℕ) (hM : 0 < M), IsMvpolyPolyMatrixExistsPred8 g M hM)
    (hBC : IsFinrankExistsPred58) : IsMvpolyPolyFinrankExistsPred66 := by
  intro g
  obtain ⟨M₁, hM₁, h₁⟩ := witt_subspace_exists_lem_110 hIn h_step_hyp_28710 h_step_hyp_44440 (h_step_hyp_30940 val_fld_1256 h_step_hyp_61004) h_step_hyp_20278 hGE h_step_hyp_45946
    h_step_hyp_57816 h_step_hyp_13192 h_step_hyp_10230 h_step_hyp_12754 h_step_hyp_26470 h_step_hyp_18914 h_step_hyp_58062 h_step_hyp_6240 g
  refine ⟨M₁, hM₁, fun M hM hdvd d => ?_⟩
  obtain ⟨N, b, N₁, hN, hb, h_step_hyp_55808, hloc⟩ := h₁ M hM hdvd
  refine ⟨d * (Real.log N - Real.log b), fun τ hτ L _ _ i y hd hy hζ h_step_hyp_50860 F _ _ ρ hρ m hm => ?_⟩
  obtain ⟨L₁, _, _, _, i₁, hi₁, -, core_arithmetic_eq_lem_7230⟩ := h_step_hyp_55808 τ hτ L i y hy hζ h_step_hyp_50860
  have hclosed : ∀ k : mvpolyPolyDef_804 hM ρ, IsAlgebraic L k →
      k ∈ Set.range (algebraMap L (mvpolyPolyDef_804 hM ρ)) :=
    hAlg g M hM τ hτ L i y hy h_step_hyp_50860 hζ F ρ hρ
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

end Arithmetic2.AbelianHeights
