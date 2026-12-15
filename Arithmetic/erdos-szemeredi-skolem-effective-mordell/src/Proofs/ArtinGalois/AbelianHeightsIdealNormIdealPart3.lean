module
public import Proofs.SchemesCurves.AbelianHeightsNumberFieldAbelianVariety
public import Proofs.AbelianHeights.LogHeightDiscr
public import Proofs.ArtinGalois.AbelianHeightsGaloisIdealDiscr

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights

open NumberField IsDedekindDomain Module Matrix AlgebraicGeometry Height

def idealNormIdealDiscrDef (K : Type) [Field K] [NumberField K] (S : Finset (HeightOneSpectrum (𝓞 K))) : ℝ :=
  (∑ w ∈ S, Real.log (Ideal.absNorm w.asIdeal) + Real.log |(discr K : ℝ)|) / finrank ℚ K

def IsMatrixPropPred22 {F : Type} [Field F] {A : AbelianVariety F} {σ : F →+* ℂ} {G : ℕ}
    (u : (Fin A.dim → ℂ) →+ A.points_2 σ) (τ : Matrix (Fin G) (Fin G) ℂ)
    (N : Matrix (Fin G) (Fin A.dim) ℂ) (R : Matrix (Fin A.dim) (Fin G) ℂ) : Prop :=
  (∀ v, u (R *ᵥ N *ᵥ v) = u v) ∧
    (∀ m : Fin G ⊕ Fin G → ℤ, u (R *ᵥ fromCols τ 1 *ᵥ fun j => (m j : ℂ)) = 0) ∧
    ∀ v, u v = 0 ↔ ∃ m : Fin G ⊕ Fin G → ℤ, N *ᵥ v = fromCols τ 1 *ᵥ fun j => (m j : ℂ)

def SchemesCurvesNs426 {K : IntermediateField ℚ (AlgebraicClosure ℚ)} (w : HeightOneSpectrum (𝓞 K))
    (L : IntermediateField ℚ (AlgebraicClosure ℚ)) : Prop :=
  ∀ γ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ, (∀ x : K, γ x = x) →
    AbelianVariety.IsInertiaAt w γ → ∀ x ∈ L, γ x = x

def MatrixLinearNs2562 (K L : IntermediateField ℚ (AlgebraicClosure ℚ)) : Prop :=
  ∀ γ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ, (∀ x : K, γ x = x) → ∀ x ∈ L, γ x ∈ L

def IsPrimeSpectrumFinrankExistsPred2 : Prop :=
  ∀ (g : ℕ) (ε : ℝ), 0 < ε → ∃ M₀ : ℕ, 0 < M₀ ∧ 8 ∣ M₀ ∧ ∀ M : ℕ, 0 < M → M₀ ∣ M → ∀ d : ℕ,
    ∃ (D : ℕ) (C : ℝ), ∀ (K : IntermediateField ℚ (AlgebraicClosure ℚ)) [NumberField K]
      (X : AbelianVariety K) (S : Finset (HeightOneSpectrum (𝓞 K))) (σ : K →+* ℂ)
      (U : X.toOver.left.Opens) (t : Fin X.dim → Γ(X.toOver.left, U))
      (u : (Fin X.dim → ℂ) →+ X.points_2 σ),
      finrank ℚ K ≤ d → X.dim = g → (∀ w ∉ S, X.IsIdealPrimeSpectrumEqZeroPred w) → AbelianVariety.SchemesCurvesStruct122 t u →
      ∃ (L : Type) (_ : Field L) (_ : NumberField L) (i : L →+* ℂ)
        (τ : Matrix (Fin (8 * g)) (Fin (8 * g)) ℂ) (y : CoreArithmeticNs3768 (8 * g) M → L)
        (N : Matrix (Fin (8 * g)) (Fin X.dim) ℂ) (R : Matrix (Fin X.dim) (Fin (8 * g)) ℂ),
        Siegel τ ∧ IsAbelianHeightsExistsPred10 i (matrixDef_668 M τ) y ∧ finrank ℚ L ≤ D ∧
          IsMatrixPropPred22 u τ N R ∧
          2 * logHeight y / finrank ℚ L ≤ (8 * g + ε) * idealNormIdealDiscrDef K S + C

def IsPrimeSpectrumFinrankExistsPred : Prop :=
  ∀ (g M : ℕ), 0 < M → 8 ∣ M → ∀ d : ℕ, ∃ D : ℕ,
    ∀ (K : IntermediateField ℚ (AlgebraicClosure ℚ)) [NumberField K]
      (X : AbelianVariety K) (S : Finset (HeightOneSpectrum (𝓞 K))) (σ : K →+* ℂ)
      (U : X.toOver.left.Opens) (t : Fin X.dim → Γ(X.toOver.left, U))
      (u : (Fin X.dim → ℂ) →+ X.points_2 σ),
      finrank ℚ K ≤ d → X.dim = g → (∀ w ∉ S, X.IsIdealPrimeSpectrumEqZeroPred w) → AbelianVariety.SchemesCurvesStruct122 t u →
      ∃ (L : IntermediateField ℚ (AlgebraicClosure ℚ)) (_ : NumberField L) (i : L →+* ℂ)
        (τ : Matrix (Fin (8 * g)) (Fin (8 * g)) ℂ) (y : CoreArithmeticNs3768 (8 * g) M → L)
        (N : Matrix (Fin (8 * g)) (Fin X.dim) ℂ) (R : Matrix (Fin X.dim) (Fin (8 * g)) ℂ),
        K ≤ L ∧ Siegel τ ∧ IsAbelianHeightsExistsPred10 i (matrixDef_668 M τ) y ∧ finrank ℚ L ≤ D ∧
          IsMatrixPropPred22 u τ N R ∧
          ∀ w ∉ S, ((D.factorial : ℕ) : 𝓞 K) ∉ w.asIdeal → SchemesCurvesNs426 w L

def IsPrimeSpectrumIdealDiscrExistsPred2 : Prop :=
  ∀ D d : ℕ, ∃ C : ℝ, ∀ (K L : IntermediateField ℚ (AlgebraicClosure ℚ)) [NumberField K]
    [NumberField L], K ≤ L → finrank ℚ K ≤ d → finrank ℚ L ≤ D →
    ∀ S : Finset (HeightOneSpectrum (𝓞 K)),
      (∀ w ∉ S, ((D.factorial : ℕ) : 𝓞 K) ∉ w.asIdeal → SchemesCurvesNs426 w L) →
      Real.log |(discr L : ℝ)| / finrank ℚ L ≤ idealNormIdealDiscrDef K S + C

def IsPrimeSpectrumFinrankExistsPred6 : Prop :=
  ∀ (K L : IntermediateField ℚ (AlgebraicClosure ℚ)) [FiniteDimensional ℚ L], K ≤ L →
    ∃ L' : IntermediateField ℚ (AlgebraicClosure ℚ), L ≤ L' ∧ FiniteDimensional ℚ L' ∧
      finrank ℚ L' ≤ (finrank ℚ L).factorial ∧ MatrixLinearNs2562 K L' ∧
      ∀ w : HeightOneSpectrum (𝓞 K), SchemesCurvesNs426 w L → SchemesCurvesNs426 w L'

def IsArtinGaloisLePred162 : Prop :=
  ∀ (K L : IntermediateField ℚ (AlgebraicClosure ℚ)) [FiniteDimensional ℚ L] (h : K ≤ L),
    MatrixLinearNs2562 K L →
      letI : Algebra K L := (IntermediateField.inclusion h).toRingHom.toAlgebra
      IsGalois K L

def IsPrimeSpectrumLePred4 : Prop :=
  ∀ (K L : IntermediateField ℚ (AlgebraicClosure ℚ)) [NumberField K] [NumberField L] (h : K ≤ L),
    MatrixLinearNs2562 K L → ∀ w : HeightOneSpectrum (𝓞 K), SchemesCurvesNs426 w L →
      letI : Algebra K L := (IntermediateField.inclusion h).toRingHom.toAlgebra
      Algebra.IsUnramifiedIn (𝓞 L) w.asIdeal

def PrimeSpectrumIdealNormIdealStruct36 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (n : ℕ), n ≠ 0 →
    ∃ T : Finset (HeightOneSpectrum (𝓞 K)), (∀ w : HeightOneSpectrum (𝓞 K), (n : 𝓞 K) ∈ w.asIdeal → w ∈ T) ∧
      ∑ w ∈ T, Real.log (Ideal.absNorm w.asIdeal) ≤ finrank ℚ K * Real.log n

def DiscrFinrankLogStruct12 : Prop :=
  ∀ (F L : Type) [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L],
    Real.log |(discr F : ℝ)| / finrank ℚ F ≤ Real.log |(discr L : ℝ)| / finrank ℚ L

end Arithmetic2.AbelianHeights
