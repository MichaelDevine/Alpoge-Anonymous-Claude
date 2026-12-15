module
public import Proofs.ArtinGalois.CoreArithmeticNs3868ArtinGaloisLt
public import Proofs.CoreArithmetic.AbelianHeightsCoreArithmeticEqPart77

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights.CoreArithmeticNs3868

open NumberField IsDedekindDomain Module AlgebraicGeometry Height

def logDef_30 (D : ℕ) : ℝ :=
  2 * Real.log D.factorial

def IsPrimeSpectrumIdealDiscrLePred (C : ℕ → ℕ → ℝ) : Prop :=
  ∀ D d : ℕ, ∀ (K L : IntermediateField ℚ (AlgebraicClosure ℚ)) [NumberField K]
    [NumberField L], K ≤ L → finrank ℚ K ≤ d → finrank ℚ L ≤ D →
    ∀ S : Finset (HeightOneSpectrum (𝓞 K)),
      (∀ w ∉ S, ((D.factorial : ℕ) : 𝓞 K) ∉ w.asIdeal → SchemesCurvesNs426 w L) →
      Real.log |(discr L : ℝ)| / finrank ℚ L ≤ idealNormIdealDiscrDef K S + C D d

def IsPrimeSpectrumFinrankExistsPred4 (D : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (g M : ℕ), 0 < M → 8 ∣ M → ∀ d : ℕ,
    ∀ (K : IntermediateField ℚ (AlgebraicClosure ℚ)) [NumberField K]
      (X : AbelianVariety K) (S : Finset (HeightOneSpectrum (𝓞 K))) (σ : K →+* ℂ)
      (U : X.toOver.left.Opens) (t : Fin X.dim → Γ(X.toOver.left, U))
      (u : (Fin X.dim → ℂ) →+ X.points_2 σ),
      finrank ℚ K ≤ d → X.dim = g → (∀ w ∉ S, X.IsIdealPrimeSpectrumEqZeroPred w) →
        AbelianVariety.SchemesCurvesStruct122 t u →
      ∃ (L : IntermediateField ℚ (AlgebraicClosure ℚ)) (_ : NumberField L) (i : L →+* ℂ)
        (τ : Matrix (Fin (8 * g)) (Fin (8 * g)) ℂ) (y : CoreArithmeticNs3768 (8 * g) M → L)
        (N : Matrix (Fin (8 * g)) (Fin X.dim) ℂ) (R : Matrix (Fin X.dim) (Fin (8 * g)) ℂ),
        K ≤ L ∧ Siegel τ ∧ IsAbelianHeightsExistsPred10 i (matrixDef_668 M τ) y ∧ finrank ℚ L ≤ D g M d ∧
          IsMatrixPropPred22 u τ N R ∧
          ∀ w ∉ S, (((D g M d).factorial : ℕ) : 𝓞 K) ∉ w.asIdeal → SchemesCurvesNs426 w L

def IsPrimeSpectrumFinrankLePred (M₀ : ℕ → ℕ → ℕ) (D : ℕ → ℕ → ℕ → ℕ) (C : ℕ → ℕ → ℕ → ℕ → ℝ) : Prop :=
  ∀ g n : ℕ, 0 < M₀ g n ∧ 8 ∣ M₀ g n ∧ ∀ M : ℕ, 0 < M → M₀ g n ∣ M → ∀ d : ℕ,
    ∀ (K : IntermediateField ℚ (AlgebraicClosure ℚ)) [NumberField K]
      (X : AbelianVariety K) (S : Finset (HeightOneSpectrum (𝓞 K))) (σ : K →+* ℂ)
      (U : X.toOver.left.Opens) (t : Fin X.dim → Γ(X.toOver.left, U))
      (u : (Fin X.dim → ℂ) →+ X.points_2 σ),
      finrank ℚ K ≤ d → X.dim = g → (∀ w ∉ S, X.IsIdealPrimeSpectrumEqZeroPred w) →
        AbelianVariety.SchemesCurvesStruct122 t u →
      ∃ (L : Type) (_ : Field L) (_ : NumberField L) (i : L →+* ℂ)
        (τ : Matrix (Fin (8 * g)) (Fin (8 * g)) ℂ) (y : CoreArithmeticNs3768 (8 * g) M → L)
        (N : Matrix (Fin (8 * g)) (Fin X.dim) ℂ) (R : Matrix (Fin X.dim) (Fin (8 * g)) ℂ),
        Siegel τ ∧ IsAbelianHeightsExistsPred10 i (matrixDef_668 M τ) y ∧ finrank ℚ L ≤ D g M d ∧
          IsMatrixPropPred22 u τ N R ∧
          2 * logHeight y / finrank ℚ L ≤ (8 * g + 1 / (n + 1 : ℝ)) * idealNormIdealDiscrDef K S + C g n M d

def abelianHeightsDef_728 (C₁ : ℕ → ℕ → ℕ → ℕ → ℕ) (D : ℕ → ℕ → ℕ → ℕ) (ArtinGaloisNs842 : ℕ → ℕ → ℝ)
    (g n M d : ℕ) : ℝ :=
  (8 * g + 1 / (n + 1 : ℝ)) * ArtinGaloisNs842 (D g M d) d +
    ∑ k ∈ Finset.range (D g M d + 1), (C₁ (8 * g) n M k : ℝ)

def IsAbelianHeightsEqPred688 : Prop :=
  IsPrimeSpectrumIdealDiscrLePred fun D _ => logDef_30 D

def IsAbelianHeightsEqPred910 : Prop :=
  ∀ (M₁ : ℕ → ℕ → ℕ) (C₁ : ℕ → ℕ → ℕ → ℕ → ℕ) (D : ℕ → ℕ → ℕ → ℕ) (ArtinGaloisNs842 : ℕ → ℕ → ℝ),
    IsLogHeightDiscrFinrankLePred2 M₁ C₁ → IsPrimeSpectrumFinrankExistsPred4 D → IsPrimeSpectrumIdealDiscrLePred ArtinGaloisNs842 →
      IsPrimeSpectrumFinrankLePred (fun g n => 8 * M₁ (8 * g) n) D (abelianHeightsDef_728 C₁ D ArtinGaloisNs842)

theorem abelian_heights_prop_lem_586 {M₀ : ℕ → ℕ → ℕ} {D : ℕ → ℕ → ℕ → ℕ} {C : ℕ → ℕ → ℕ → ℕ → ℝ}
    (h : IsPrimeSpectrumFinrankLePred M₀ D C) : IsPrimeSpectrumFinrankExistsPred2 := by
  intro g ε hε
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
  obtain ⟨hpos, h_dvd_hyp_98, h'⟩ := h g n
  refine ⟨M₀ g n, hpos, h_dvd_hyp_98, fun M hM hdvd d => ⟨D g M d, C g n M d, ?_⟩⟩
  intro K _ X S σ U t u hK hX h_step_hyp_58940 matrix_linear_eq_lem_5150
  obtain ⟨L, _, _, i, τ, y, N, R, hτ, hy, h_le_hyp_1704, hfac, hb⟩ :=
    h' M hM hdvd d K X S σ U t u hK hX h_step_hyp_58940 matrix_linear_eq_lem_5150
  refine ⟨L, inferInstance, inferInstance, i, τ, y, N, R, hτ, hy, h_le_hyp_1704, hfac, hb.trans ?_⟩
  have hw : 0 ≤ idealNormIdealDiscrDef K S := by
    unfold idealNormIdealDiscrDef
    refine div_nonneg (add_nonneg (Finset.sum_nonneg fun _ _ => Real.log_natCast_nonneg _) ?_)
      (Nat.cast_nonneg _)
    exact discr_abs_le_lem_22 K
  have : (8 * g + 1 / (n + 1 : ℝ)) ≤ 8 * g + ε := by linarith
  nlinarith

theorem abelian_heights_prop_lem_14 {C : ℕ → ℕ → ℝ} (h : IsPrimeSpectrumIdealDiscrLePred C) :
    IsPrimeSpectrumIdealDiscrExistsPred2 :=
  fun D d => ⟨C D d, fun K L _ _ hKL hK hL S hS => h D d K L hKL hK hL S hS⟩

theorem abelian_heights_prop_lem_602 {D : ℕ → ℕ → ℕ → ℕ} (h : IsPrimeSpectrumFinrankExistsPred4 D) :
    IsPrimeSpectrumFinrankExistsPred :=
  fun g M hM h_dvd_hyp_98 d => ⟨D g M d, fun K _ X S σ U t u hK hX h_step_hyp_58940 matrix_linear_eq_lem_5150 =>
    h g M hM h_dvd_hyp_98 d K X S σ U t u hK hX h_step_hyp_58940 matrix_linear_eq_lem_5150⟩

theorem abelian_heights_eq_lem_2906 (hS : IsAbelianHeightsEqPred910)
    (hR : IsAbelianHeightsEqPred688) {M₁ : ℕ → ℕ → ℕ} {C₁ : ℕ → ℕ → ℕ → ℕ → ℕ}
    {D : ℕ → ℕ → ℕ → ℕ} (hθ : IsLogHeightDiscrFinrankLePred2 M₁ C₁) (hA : IsPrimeSpectrumFinrankExistsPred4 D) :
    IsPrimeSpectrumFinrankLePred (fun g n => 8 * M₁ (8 * g) n) D
      (abelianHeightsDef_728 C₁ D fun D _ => logDef_30 D) :=
  hS M₁ C₁ D _ hθ hA hR

end Arithmetic2.AbelianHeights.CoreArithmeticNs3868
