module

public import Proofs.SchemesCurves.AbelianHeightsDiffOnDiff
public import Proofs.SchemesCurves.AbelianHeightsDiffOnDiffPart2
public import Proofs.CoreArithmetic.AbelianHeightsDiffExistsPred8
public import Proofs.CoreArithmetic.AbelianHeightsSumMatrix10

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights

open NumberField IsDedekindDomain Module

lemma core_arithmetic_le_lem_3138 {n y : ℝ} (hn : 0 < n) {x : EReal}
    (h : (n : EReal) * x ≤ ((n * y : ℝ) : EReal)) : x ≤ (y : EReal) := by
  induction x using EReal.rec with
  | bot => exact bot_le
  | coe a =>
    rw [← EReal.coe_mul, EReal.coe_le_coe_iff] at h
    exact EReal.coe_le_coe_iff.2 (le_of_mul_le_mul_left h hn)
  | top =>
    rw [EReal.coe_mul_top_of_pos hn] at h
    exact absurd h (not_le.2 (EReal.coe_lt_top _))

theorem core_arithmetic_prop_lem_2248 (h : IsArtinGaloisEqPred926)
    (hT : IsGaloisIdealDiscrExistsPred) : IsPrimeSpectrumGaloisIdealExistsPred :=
  h hT

theorem core_arithmetic_prop_lem_2052 (hA : IsArtinGaloisMemPred20) (hB : PrimeSpectrumIdealSumStruct) :
    IsArtinGaloisMemPred2 := by
  intro g K L E E' _ _ _ _ _ _ _ _ _ φ hφ hE m m' hm hm' hc hf
  exact (hB K L (fun w => m.PrimeSpectrumInjPrimeSpectrumStruct w) (fun w' => m'.PrimeSpectrumInjPrimeSpectrumStruct w')
    fun w w' h => hA g K L E E' φ hφ hE m m' hm hm' hc hf w w' h).le

theorem core_arithmetic_prop_lem_278 (h : IsArtinGaloisEqPred2242) (h₁ : IsCoeffExistsPred)
    (h₂ : FinrankSumStruct6) (h₃ : IsArtinGaloisMemPred2) : IsFinrankExistsPred58 :=
  h h₁ h₂ h₃

theorem core_arithmetic_prop_lem_2652 (hθ : IsMvpolyPolyFinrankExistsPred100) (h₁ : IsPrimeSpectrumFinrankMatrixExistsPred2)
    (h₂ : IsMatrixLtPred50) (h₃ : IsFinrankExistsPred58)
    (h₄ : IsPrimeSpectrumGaloisIdealExistsPred) (h₅ : ArtinGaloisStruct130)
    (h₆ : IsMatrixLtPred12) : IsPrimeSpectrumIdealNormIdealExistsPred6 := by
  intro g ε hε d
  obtain ⟨M₀, h_step_hyp_8892, h_step_hyp_27092⟩ := hθ g ε hε
  have hM : 0 < 8 * M₀ := by positivity
  obtain ⟨D, hD, h_step_hyp_18522⟩ := h₁ (8 * M₀) hM (dvd_mul_right 8 M₀) g d
  obtain ⟨MatrixLinearNs1998, h_eq_hyp_7304⟩ := h₄ D d
  choose h_step_hyp_5712 h_step_hyp_26616 using fun d' => h_step_hyp_27092 (8 * M₀) hM (dvd_mul_left M₀ 8) d'
  refine ⟨(g + ε) * |MatrixLinearNs1998| + ∑ d' ∈ Finset.range (D * d + 1), |h_step_hyp_5712 d'|, ?_⟩
  intro K _ A hd hg mvpoly_poly_log_height_exists_lem_14 S hS m hm
  obtain ⟨σ, Ω, h_step_hyp_61992, h_step_hyp_50694⟩ := mvpoly_poly_log_height_exists_lem_14
  subst hg
  obtain ⟨L, _, _, _, j, i, y, h_eq_hyp_8870, IsPolyCoeffNatDegLePred6, hi, hy, hζ, h_exists_hyp_262, hunr⟩ := h_step_hyp_18522 K A σ Ω S hd rfl h_step_hyp_61992 h_step_hyp_50694 hS
  obtain ⟨F, _, _, ρ, φ, hρ, hφ⟩ :=
    h₂ (8 * M₀) hM (dvd_mul_right 8 M₀) K A σ Ω h_step_hyp_61992 h_step_hyp_50694 L j i y hi hy h_exists_hyp_262
  obtain ⟨m', hm', hle⟩ :=
    h₃ A.dim K L A.SchemesCurvesStruct8 (mvpolyPolyDef_804 hM ρ) φ hφ (h₅ K A) m hm
  obtain ⟨U, t, u, N, h_step_hyp_22250⟩ := id h_step_hyp_50694
  have h_step_hyp_50860 := h₆ (8 * M₀) hM (dvd_mul_right 8 M₀) K A σ Ω U t u N h_step_hyp_61992 h_step_hyp_22250 L j i y hi hy h_exists_hyp_262
  have hL := h_step_hyp_26616 (finrank ℚ L) Ω h_step_hyp_61992 L i y rfl hy hζ h_step_hyp_50860 F ρ hρ m' hm'
  have hdisc := h_eq_hyp_7304 K L hd IsPolyCoeffNatDegLePred6 S hunr
  have h_finrank_le_hyp_120 : finrank ℚ L ≤ D * d := by
    rw [← Module.finrank_mul_finrank ℚ K L, hd, mul_comm]
    exact Nat.mul_le_mul_right d IsPolyCoeffNatDegLePred6
  have h_abs_hyp_166 : |h_step_hyp_5712 (finrank ℚ L)| ≤ ∑ d' ∈ Finset.range (D * d + 1), |h_step_hyp_5712 d'| :=
    Finset.single_le_sum (f := fun d' => |h_step_hyp_5712 d'|) (fun _ _ => abs_nonneg _)
      (Finset.mem_range.2 (Nat.lt_succ_of_le h_finrank_le_hyp_120))
  have hn : (1 : ℝ) ≤ (finrank K L : ℝ) := by exact_mod_cast Module.finrank_pos
  set X := ∑ w ∈ S, Real.log (Ideal.absNorm w.asIdeal) + Real.log |(discr K : ℝ)|
  set T := ∑ d' ∈ Finset.range (D * d + 1), |h_step_hyp_5712 d'|
  set n : ℝ := (finrank K L : ℝ) with h_step_hyp_57984
  set B : ℝ := (A.dim : ℝ) + ε
  have hB : 0 ≤ B := by positivity
  have h_step_hyp_16512 : B * MatrixLinearNs1998 ≤ B * |MatrixLinearNs1998| := mul_le_mul_of_nonneg_left (le_abs_self MatrixLinearNs1998) hB
  have h_step_hyp_34214 : h_step_hyp_5712 (finrank ℚ L) ≤ T := (le_abs_self _).trans h_abs_hyp_166
  have h_prod_mem_hyp_4 : 0 ≤ B * |MatrixLinearNs1998| + T := add_nonneg (mul_nonneg hB (abs_nonneg _))
    ((abs_nonneg _).trans h_abs_hyp_166)
  have h_eq_hyp_6764 : B * Real.log |(discr L : ℝ)| + h_step_hyp_5712 (finrank ℚ L) ≤ n * (B * X + (B * |MatrixLinearNs1998| + T)) := by
    have h1 : B * Real.log |(discr L : ℝ)| ≤ B * (n * X + MatrixLinearNs1998) := mul_le_mul_of_nonneg_left hdisc hB
    nlinarith
  have key : (n : EReal) * m.mvpolyPolyIdealDef_80 ≤ ((n * (B * X + (B * |MatrixLinearNs1998| + T)) : ℝ) : EReal) :=
    hle.trans (hL.trans (EReal.coe_le_coe_iff.2 h_eq_hyp_6764))
  exact core_arithmetic_le_lem_3138 (by linarith) key

theorem core_arithmetic_prop_lem_3580 (hD : MatrixDetStruct26)
    (hE : IsSchemesCurvesEqPred372) (hU : MatrixDetStruct6)
    (matrix_eq_zero_lem_168 : MatrixDetStruct16) : MatrixDetStruct46 := by
  intro F _ A σ U t u N M hM hu hN
  exact ⟨hE hD F A σ U t u N M hM hu hN, hU F A σ U t u N M hM hu hN, matrix_eq_zero_lem_168 F A σ U t u N M hM hu hN⟩

theorem core_arithmetic_prop_lem_254 (hD : MatrixDetStruct26) (hL : IsDiffMatrixEqPred2)
    (h_step_hyp_46016 : IsDiffExistsPred8) (h_step_hyp_56518 : IsCoreArithmeticEqPred96)
    (h_step_hyp_8266 : IsDiffMatrixExistsPred14) (hqa : IsCoreArithmeticEqPred2574)
    (hqb : IsDiffMatrixExistsPred10) (hLP : IsDiffMatrixExistsPred12) (val_fld_5668 : IsDiffMatrixSumExistsPred2)
    (h_step_hyp_36432 : IsDiffMatrixLtPred) (h_finrank_le_hyp_28 : IsDiffMatrixSumExistsPred)
    (h_step_hyp_5862 : IsMatrixSumLtPred) (hKC : IsMatrixSumEqZeroPred)
    (h_step_hyp_29270 : IsCoreArithmeticEqPred842)
    (h_step_hyp_23756 : IsCoreArithmeticEqPred3004) (h_step_hyp_13126 : IsCoreArithmeticEqPred148)
    (hqc : IsPolynomialRingsEqPred34) (hq : IsPolynomialRingsEqPred726)
    (h_step_hyp_19520 : IsSchemesCurvesEqPred60) (h_step_hyp_40820 : IsDiffOnDiffExistsPred2)
    (h_step_hyp_58152 : IsSchemesCurvesEqPred8) (hr : IsSchemesCurvesEqPred108)
    (hc : IsSchemesCurvesEqPred324) : IsMatrixLtPred40 :=
  have hPQ := hq (hqa (h_step_hyp_56518 h_step_hyp_46016) h_step_hyp_8266) hqb (hqc hLP val_fld_5668 (h_step_hyp_13126 h_step_hyp_36432 h_finrank_le_hyp_28 (h_step_hyp_23756 h_step_hyp_5862 (h_step_hyp_29270 hKC))))
  have h_le_hyp_1350 := hr hD (h_step_hyp_58152 hD (h_step_hyp_19520 hD) h_step_hyp_40820)
  hc hL hPQ h_le_hyp_1350

theorem core_arithmetic_prop_lem_1952 (hθ : IsMvpolyPolyFinrankExistsPred100) (h₁ : IsPrimeSpectrumFinrankMatrixExistsPred2)
    (hb : IsMatrixLtPred26) (hgen : IsMatrixLtPred40) (hD : MatrixDetStruct26)
    (hT : IsGaloisIdealDiscrExistsPred)
    (hL : IsDiffMatrixEqPred2) (hP : IsMatrixPrimeEqPred2) (hN : IsMatrixLtPred6)
    (hH : IsMatrixLtPred24)
    (hE : IsSchemesCurvesEqPred372) (hU' : IsSchemesCurvesEqPred16)
    (hCD : SchemesCurvesStruct292) (h_le_hyp_5486 : SchemesCurvesStruct60) (h_step_hyp_37176 : IsSchemesCurvesEqPred44)
    (h_step_hyp_10084 : IsDiffOnDiffDerivMemPred) (h_step_hyp_56438 : MatrixDetStruct44)
    (h_disjoint_hyp_10 : IsSchemesCurvesEqPred336) (h_step_hyp_31970 : IsSchemesCurvesEqPred298)
    (h_step_hyp_840 : IsSchemesCurvesEqPred80) (matrix_eq_zero_lem_168 : IsSchemesCurvesEqPred136)
    (hd : IsArtinGaloisEqPred528)
    (hm : IsCoeffExistsPred) (he : FinrankSumStruct6) (hA : IsArtinGaloisMemPred20)
    (hB : PrimeSpectrumIdealSumStruct) (hO : IsArtinGaloisEqPred2242) (hU : IsArtinGaloisEqPred926)
    (h₅ : ArtinGaloisStruct130) (h_step_hyp_40056 : IsArtinGaloisEqPred1016) : IsPrimeSpectrumIdealNormIdealExistsPred6 :=
  have h_step_hyp_1986 := h_step_hyp_31970 hCD (h_step_hyp_37176 hCD h_le_hyp_5486) (h_disjoint_hyp_10 h_step_hyp_10084 h_step_hyp_56438)
  have core_arithmetic_eq_lem_15176 := core_arithmetic_prop_lem_3580 hD hE (hU' hD) (matrix_eq_zero_lem_168 (h_step_hyp_840 h_step_hyp_1986))
  core_arithmetic_prop_lem_2652 hθ h₁ (hd hL hP hN core_arithmetic_eq_lem_15176 hb hgen h₅)
    (core_arithmetic_prop_lem_278 hO hm he (core_arithmetic_prop_lem_2052 hA hB))
    (core_arithmetic_prop_lem_2248 hU hT) h₅ (h_step_hyp_40056 hL hH core_arithmetic_eq_lem_15176 hb h₅)

end Arithmetic2.AbelianHeights
