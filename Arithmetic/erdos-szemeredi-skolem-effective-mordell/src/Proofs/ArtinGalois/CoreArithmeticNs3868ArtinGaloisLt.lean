module
public import Proofs.WittSubspace.PolynomialRingsNs1904PolynomialRingsNs958
public import Proofs.WittSubspace.AbelianHeightsWittSubspace512
public import Proofs.WittSubspace.AbelianHeightsWittSubspaceExists
public import Proofs.CoreArithmetic.AbelianHeightsCoreArithmeticLePart5
public import Proofs.AbelianHeights.LogHeightDiscrPart2
public import Proofs.MatrixLinear.AbelianHeightsMvpolyPolyMatrix

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights.CoreArithmeticNs3868

open NumberField IsDedekindDomain Height Module

def IsArtinGaloisLtPred34 (L : ℕ → ℕ) (N : ℕ → ℕ → ℕ) : Prop :=
  ∀ g : ℕ, 0 < L g ∧ ∀ M : ℕ, ∀ hM : 0 < M, L g ∣ M →
    0 < N g M ∧ IsFinrankMatrixExistsPred2 g M hM (N g M)

def IsArtinGaloisLtPred40 (L : ℕ → ℕ) (N δ : ℕ → ℕ → ℕ) (b : ℕ → ℕ → ℝ) : Prop :=
  ∀ g : ℕ, 0 < L g ∧ ∀ M : ℕ, ∀ hM : 0 < M, L g ∣ M →
    0 < N g M ∧ 0 < b g M ∧ IsFinrankMatrixExistsPred2 g M hM (N g M) ∧
      IsMatrixDetNormLePred g M (b g M) ∧ IsMvpolyPolyMatrixExistsPred18 g M hM ∧
      IsMvpolyPolyMatrixLtPred16 g M hM (δ g M) ∧ IsMvpolyPolyMatrixEqPred4 g M hM

def logSqrtDef_8 (N δ : ℕ → ℕ → ℕ) (b : ℕ → ℕ → ℝ) (g M d : ℕ) : ℝ :=
  d * (Real.log ((N g M * (δ g M).factorial ^ (4 * g) : ℕ) : ℝ) -
    Real.log ((2 * Real.pi) ^ g * Real.sqrt (b g M)))

def IsMvpolyPolyFinrankExistsPred74 (L : ℕ → ℕ) (C : ℕ → ℕ → ℕ → ℝ) : Prop :=
  ∀ g : ℕ, 0 < L g ∧ ∀ M : ℕ, ∀ hM : 0 < M, L g ∣ M → ∀ d : ℕ,
    ∀ τ : Matrix (Fin g) (Fin g) ℂ, Siegel τ →
    ∀ (K : Type) [Field K] [NumberField K] (i : K →+* ℂ) (y : CoreArithmeticNs3768 g M → K),
      finrank ℚ K = d → IsAbelianHeightsExistsPred10 i (matrixDef_668 M τ) y →
      (∃ ζ : K, IsPrimitiveRoot ζ (M ^ 2)) → IsMatrixPropPred16 K i τ M →
      ∀ (F : Type) [Field F] [Algebra K F] (ρ : MvPolynomial (CoreArithmeticNs3768 g M) K →ₐ[K] F),
        IsMvpolyPolyPropPred40 K i τ M F ρ → ∀ m : AbelianHeightsNs168 K (mvpolyPolyDef_804 hM ρ) g, m.Regular2 →
          m.mvpolyPolyIdealDef_80 ≤ ((2 * logHeight y + C g M d : ℝ) : EReal)

def logDef_76 (D d : ℕ) : ℝ :=
  D * d * (Real.log D + Real.log D.factorial)

def IsPrimeSpectrumGaloisIdealNormLePred2 (C : ℕ → ℕ → ℝ) : Prop :=
  ∀ D d : ℕ, ∀ (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] [IsGalois K L], finrank ℚ K = d → finrank K L ≤ D →
    ∀ S : Finset (HeightOneSpectrum (𝓞 K)),
      (∀ w : HeightOneSpectrum (𝓞 K), w ∉ S → ((D.factorial : ℕ) : 𝓞 K) ∉ w.asIdeal →
        Algebra.IsUnramifiedIn (𝓞 L) w.asIdeal) →
      Real.log |(discr L : ℝ)| ≤
        finrank K L * (∑ w ∈ S, Real.log (Ideal.absNorm w.asIdeal) + Real.log |(discr K : ℝ)|) +
          C D d

def IsPrimeSpectrumFinrankMatrixExistsPred (D : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ M : ℕ, 0 < M → 8 ∣ M → ∀ g d : ℕ, 0 < D M g d ∧
    ∀ (K : IntermediateField ℚ (AlgebraicClosure ℚ)) [NumberField K] (A : AbelianVariety K)
      (σ : K →+* ℂ) (Ω : Matrix (Fin A.dim) (Fin A.dim) ℂ) (S : Finset (HeightOneSpectrum (𝓞 K))),
      finrank ℚ K = d → A.dim = g → Siegel Ω → A.IsMatrixPropPred20 σ Ω →
      (∀ w ∉ S, A.IsIdealPrimeSpectrumEqZeroPred w) →
      ∃ (L : Type) (_ : Field L) (_ : NumberField L) (_ : Algebra K L)
        (j : L →ₐ[K] AlgebraicClosure ℚ) (i : L →+* ℂ) (y : CoreArithmeticNs3768 A.dim M → L),
        IsGalois K L ∧ finrank K L ≤ D M g d ∧ i.comp (algebraMap K L) = σ ∧
        IsAbelianHeightsExistsPred10 i (matrixDef_668 M Ω) y ∧ (∃ ζ : L, IsPrimitiveRoot ζ (M ^ 2)) ∧
        A.IsSchemesCurvesPropPred88 (4 * M ^ 2) j ∧ ∀ w : HeightOneSpectrum (𝓞 K), w ∉ S →
          (((D M g d).factorial : ℕ) : 𝓞 K) ∉ w.asIdeal → Algebra.IsUnramifiedIn (𝓞 L) w.asIdeal

def artinGaloisDef_1314 (M g d : ℕ) : ℕ :=
  ((4 * M ^ 2) ^ (2 * g)).factorial * (d * (4 * M ^ 2)) + 4 * M ^ 2

def IsPrimeSpectrumIdealNormIdealLePred6 (C : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (g n d : ℕ) (K : IntermediateField ℚ (AlgebraicClosure ℚ)) [NumberField K] (A : AbelianVariety K),
    finrank ℚ K = d → A.dim = g → A.IsMatrixExistsPred160 →
    ∀ S : Finset (HeightOneSpectrum (𝓞 K)), (∀ w ∉ S, A.IsIdealPrimeSpectrumEqZeroPred w) →
    ∀ m : AbelianHeightsNs168 K A.SchemesCurvesStruct8 g, m.Regular2 →
      m.mvpolyPolyIdealDef_80 ≤ (((g + 1 / (n + 1 : ℝ)) *
        (∑ w ∈ S, Real.log (Ideal.absNorm w.asIdeal) + Real.log |(discr K : ℝ)|) + C g n d : ℝ) :
          EReal)

def artinGaloisDef_528 (M₀ : ℕ → ℕ → ℕ) (h_step_hyp_5712 : ℕ → ℕ → ℕ → ℕ → ℕ) (D : ℕ → ℕ → ℕ → ℕ)
    (MatrixLinearNs1998 : ℕ → ℕ → ℝ) (g n d : ℕ) : ℕ :=
  ⌈(g + 1 / (n + 1 : ℝ)) * |MatrixLinearNs1998 (D (8 * M₀ g n) g d) d| +
    ∑ d' ∈ Finset.range (D (8 * M₀ g n) g d * d + 1), (h_step_hyp_5712 g n (8 * M₀ g n) d' : ℝ)⌉₊

def IsArtinGaloisLtPred62 : Prop :=
  ∀ (L R : ℕ → ℕ) (N δ : ℕ → ℕ → ℕ) (b : ℕ → ℕ → ℝ), IsArtinGaloisLtPred40 L N δ b →
    (∀ g, 0 < R g) → (∀ (g M : ℕ) (hM : 0 < M), R g ∣ M → IsMvpolyPolyMatrixExistsPred8 g M hM) →
      IsMvpolyPolyFinrankExistsPred74 (fun g => L g * R g) (logSqrtDef_8 N δ b)

def IsArtinGaloisEqPred998 : Prop := IsPrimeSpectrumGaloisIdealNormLePred2 logDef_76

def IsArtinGaloisEqPred686 : Prop := IsPrimeSpectrumFinrankMatrixExistsPred artinGaloisDef_1314

def IsArtinGaloisEqPred188 : Prop :=
  ∀ (M₀ : ℕ → ℕ → ℕ) (h_step_hyp_5712 : ℕ → ℕ → ℕ → ℕ → ℕ) (D : ℕ → ℕ → ℕ → ℕ) (MatrixLinearNs1998 : ℕ → ℕ → ℝ),
    IsMvpolyPolyFinrankExistsPred14 M₀ h_step_hyp_5712 → IsPrimeSpectrumFinrankMatrixExistsPred D → IsMatrixLtPred50 →
      IsFinrankExistsPred58 → IsPrimeSpectrumGaloisIdealNormLePred2 MatrixLinearNs1998 → ArtinGaloisStruct130 →
        IsMatrixLtPred12 → IsPrimeSpectrumIdealNormIdealLePred6 (artinGaloisDef_528 M₀ h_step_hyp_5712 D MatrixLinearNs1998)

end Arithmetic2.AbelianHeights.CoreArithmeticNs3868
