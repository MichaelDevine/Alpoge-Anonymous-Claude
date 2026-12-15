module
public import Proofs.SchemesCurves.AbelianHeightsNumberFieldAbelianVariety
public import Proofs.ArtinGalois.AbelianHeightsGaloisIdealDiscr

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights

open NumberField IsDedekindDomain Module MvPolynomial

def IsPrimeSpectrumIdealNormIdealExistsPred6 : Prop :=
  ∀ (g : ℕ) (ε : ℝ), 0 < ε → ∀ d : ℕ, ∃ C : ℝ,
    ∀ (K : IntermediateField ℚ (AlgebraicClosure ℚ)) [NumberField K] (A : AbelianVariety K),
      finrank ℚ K = d → A.dim = g → A.IsMatrixExistsPred160 →
      ∀ S : Finset (HeightOneSpectrum (𝓞 K)), (∀ w ∉ S, A.IsIdealPrimeSpectrumEqZeroPred w) →
      ∀ m : AbelianHeightsNs168 K A.SchemesCurvesStruct8 g, m.Regular2 →
        m.mvpolyPolyIdealDef_80 ≤ (((g + ε) *
          (∑ w ∈ S, Real.log (Ideal.absNorm w.asIdeal) + Real.log |(discr K : ℝ)|) + C : ℝ) : EReal)

def IsPrimeSpectrumFinrankMatrixExistsPred2 : Prop :=
  ∀ M : ℕ, 0 < M → 8 ∣ M → ∀ g d : ℕ, ∃ D : ℕ, 0 < D ∧
    ∀ (K : IntermediateField ℚ (AlgebraicClosure ℚ)) [NumberField K] (A : AbelianVariety K)
      (σ : K →+* ℂ) (Ω : Matrix (Fin A.dim) (Fin A.dim) ℂ) (S : Finset (HeightOneSpectrum (𝓞 K))),
      finrank ℚ K = d → A.dim = g → Siegel Ω → A.IsMatrixPropPred20 σ Ω →
      (∀ w ∉ S, A.IsIdealPrimeSpectrumEqZeroPred w) →
      ∃ (L : Type) (_ : Field L) (_ : NumberField L) (_ : Algebra K L)
        (j : L →ₐ[K] AlgebraicClosure ℚ) (i : L →+* ℂ) (y : CoreArithmeticNs3768 A.dim M → L),
        IsGalois K L ∧ finrank K L ≤ D ∧ i.comp (algebraMap K L) = σ ∧
        IsAbelianHeightsExistsPred10 i (matrixDef_668 M Ω) y ∧ (∃ ζ : L, IsPrimitiveRoot ζ (M ^ 2)) ∧
        A.IsSchemesCurvesPropPred88 (4 * M ^ 2) j ∧ ∀ w : HeightOneSpectrum (𝓞 K), w ∉ S → ((D.factorial : ℕ) : 𝓞 K) ∉ w.asIdeal →
          Algebra.IsUnramifiedIn (𝓞 L) w.asIdeal

def IsMatrixLtPred50 : Prop :=
  ∀ (M : ℕ) (hM : 0 < M), 8 ∣ M →
    ∀ (K : IntermediateField ℚ (AlgebraicClosure ℚ)) [NumberField K] (A : AbelianVariety K)
      (σ : K →+* ℂ) (Ω : Matrix (Fin A.dim) (Fin A.dim) ℂ), Siegel Ω → A.IsMatrixPropPred20 σ Ω →
    ∀ (L : Type) [Field L] [NumberField L] [Algebra K L] (j : L →ₐ[K] AlgebraicClosure ℚ)
      (i : L →+* ℂ) (y : CoreArithmeticNs3768 A.dim M → L), i.comp (algebraMap K L) = σ →
      IsAbelianHeightsExistsPred10 i (matrixDef_668 M Ω) y → A.IsSchemesCurvesPropPred88 (4 * M ^ 2) j →
    ∃ (F : Type) (_ : Field F) (_ : Algebra L F) (ρ : MvPolynomial (CoreArithmeticNs3768 A.dim M) L →ₐ[L] F)
      (φ : A.SchemesCurvesStruct8 →+* mvpolyPolyDef_804 hM ρ), IsMvpolyPolyPropPred40 L i Ω M F ρ ∧
      IsCompositum (algebraMap K L) (algebraMap K A.SchemesCurvesStruct8)
        (algebraMap L (mvpolyPolyDef_804 hM ρ)) φ

def IsCoeffExistsPred : Prop :=
  ∀ (g : ℕ) (K L E E' : Type) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
    [Field E] [Algebra K E] [Field E'] [Algebra L E'] (φ : E →+* E'),
    IsCompositum (algebraMap K L) (algebraMap K E) (algebraMap L E') φ →
    ∀ m : AbelianHeightsNs168 K E g, ∃ m' : AbelianHeightsNs168 L E' g,
      (∀ j, (m'.coord j : E') = φ (m.coord j)) ∧ (m'.coeff : E') = φ m.coeff ∧
      ∀ s : L →+* ℂ, m'.IsCoeffNormSumEqPred s = m.IsCoeffNormSumEqPred (s.comp (algebraMap K L))

def FinrankSumStruct6 : Prop :=
  ∀ (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
    (f : (K →+* ℂ) → ℝ),
    ∑ s : L →+* ℂ, f (s.comp (algebraMap K L)) = (finrank K L : ℝ) * ∑ s : K →+* ℂ, f s

def IsArtinGaloisMemPred2 : Prop :=
  ∀ (g : ℕ) (K L E E' : Type) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
    [Field E] [Algebra K E] [Field E'] [Algebra L E'] (φ : E →+* E'),
    IsCompositum (algebraMap K L) (algebraMap K E) (algebraMap L E') φ →
    (∀ x : E, IsIntegral K x → x ∈ Set.range (algebraMap K E)) →
    ∀ (m : AbelianHeightsNs168 K E g) (m' : AbelianHeightsNs168 L E' g), m.Regular2 → m'.Regular2 →
      (∀ j, (m'.coord j : E') = φ (m.coord j)) → (m'.coeff : E') = φ m.coeff →
      m'.primeSpectrumSumDef ≤ ((finrank K L : ℝ) : EReal) * m.primeSpectrumSumDef

def IsArtinGaloisMemPred20 : Prop :=
  ∀ (g : ℕ) (K L E E' : Type) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
    [Field E] [Algebra K E] [Field E'] [Algebra L E'] (φ : E →+* E'),
    IsCompositum (algebraMap K L) (algebraMap K E) (algebraMap L E') φ →
    (∀ x : E, IsIntegral K x → x ∈ Set.range (algebraMap K E)) →
    ∀ (m : AbelianHeightsNs168 K E g) (m' : AbelianHeightsNs168 L E' g), m.Regular2 → m'.Regular2 →
      (∀ j, (m'.coord j : E') = φ (m.coord j)) → (m'.coeff : E') = φ m.coeff →
      ∀ (w : HeightOneSpectrum (𝓞 K)) (w' : HeightOneSpectrum (𝓞 L)),
        w'.asIdeal.under (𝓞 K) = w.asIdeal →
        m'.PrimeSpectrumInjPrimeSpectrumStruct w' = (((w'.asIdeal.ramificationIdx (𝓞 K) * w'.asIdeal.inertiaDeg (𝓞 K) : ℕ) : ℝ) :
          EReal) * m.PrimeSpectrumInjPrimeSpectrumStruct w

def PrimeSpectrumIdealSumStruct : Prop :=
  ∀ (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
    (f : HeightOneSpectrum (𝓞 K) → EReal) (f' : HeightOneSpectrum (𝓞 L) → EReal),
    (∀ (w : HeightOneSpectrum (𝓞 K)) (w' : HeightOneSpectrum (𝓞 L)), w'.asIdeal.under (𝓞 K) = w.asIdeal →
      f' w' = (((w'.asIdeal.ramificationIdx (𝓞 K) * w'.asIdeal.inertiaDeg (𝓞 K) : ℕ) : ℝ) : EReal) * f w) →
    ((∑' w', (f' w').toENNReal : ENNReal) : EReal) - ((∑' w', (-f' w').toENNReal : ENNReal) : EReal) =
      ((finrank K L : ℝ) : EReal) *
        (((∑' w, (f w).toENNReal : ENNReal) : EReal) - ((∑' w, (-f w).toENNReal : ENNReal) : EReal))

def IsArtinGaloisEqPred1738 : Prop :=
  IsArtinGaloisMemPred20 → PrimeSpectrumIdealSumStruct → IsArtinGaloisMemPred2

def ArtinGaloisStruct130 : Prop :=
  ∀ (F : Type) [Field F] (A : AbelianVariety F) (x : A.SchemesCurvesStruct8), IsIntegral F x →
    x ∈ Set.range (algebraMap F A.SchemesCurvesStruct8)

def IsFinrankExistsPred58 : Prop :=
  ∀ (g : ℕ) (K L E E' : Type) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
    [Field E] [Algebra K E] [Field E'] [Algebra L E'] (φ : E →+* E'),
    IsCompositum (algebraMap K L) (algebraMap K E) (algebraMap L E') φ →
    (∀ x : E, IsIntegral K x → x ∈ Set.range (algebraMap K E)) →
    ∀ m : AbelianHeightsNs168 K E g, m.Regular2 → ∃ m' : AbelianHeightsNs168 L E' g, m'.Regular2 ∧
      ((finrank K L : ℝ) : EReal) * m.mvpolyPolyIdealDef_80 ≤ m'.mvpolyPolyIdealDef_80

def IsArtinGaloisEqPred2242 : Prop :=
  IsCoeffExistsPred → FinrankSumStruct6 → IsArtinGaloisMemPred2 → IsFinrankExistsPred58

def IsPrimeSpectrumGaloisIdealExistsPred : Prop :=
  ∀ D d : ℕ, ∃ C : ℝ, ∀ (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] [IsGalois K L], finrank ℚ K = d → finrank K L ≤ D →
    ∀ S : Finset (HeightOneSpectrum (𝓞 K)),
      (∀ w : HeightOneSpectrum (𝓞 K), w ∉ S → ((D.factorial : ℕ) : 𝓞 K) ∉ w.asIdeal →
        Algebra.IsUnramifiedIn (𝓞 L) w.asIdeal) →
      Real.log |(discr L : ℝ)| ≤
        finrank K L * (∑ w ∈ S, Real.log (Ideal.absNorm w.asIdeal) + Real.log |(discr K : ℝ)|) + C

def IsArtinGaloisEqPred926 : Prop := IsGaloisIdealDiscrExistsPred → IsPrimeSpectrumGaloisIdealExistsPred

end Arithmetic2.AbelianHeights
