import Proofs.AbelianHeights.CorollariesAbelianHeightsStruct118
import Proofs.ArtinGalois.DualMatrixLinearNs2650
import Proofs.ArtinGalois.SemiabelianArtinGaloisStruct584

noncomputable section
namespace Arithmetic2.AbelianHeights.Semiabelian
open CategoryTheory AlgebraicGeometry CartesianMonoidalCategory NumberField IsDedekindDomain MeasureTheory Module
open WeierstrassCurve KaehlerDifferential
open scoped ENNReal NNReal

def IsMvpolyPolyFinrankExistsPred92 {F : Type} [CommRing F] (t : ℕ) (x y : F) : Prop := y ^ 2 + x * y = x ^ 3 + 4 * t * x ^ 2 + t * x

def IsSchemesCurvesExistsPred96 (K : Type) {F : Type} [Field K] [Field F] [Algebra K F] {g : ℕ} (t : ℕ) (x y : Fin g → F) : Prop :=
  (∀ i, IsMvpolyPolyFinrankExistsPred92 t (x i) (y i)) ∧ IntermediateField.adjoin K (Set.range x ∪ Set.range y) = ⊤

def measurable_det_deriv_subset_lem (t : ℕ) : ℝ≥0∞ := ∫⁻ z : ℂ, (‖z * (4 * z + 1) * (z + 4 * t)‖₊ : ℝ≥0∞)⁻¹

def IsSchemesCurvesExistsPred98 : Prop := ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ t : ℕ, 0 < t → measurable_det_deriv_subset_lem t ≤ ENNReal.ofReal (C * t ^ (ε - 1))

def SchemesCurvesNormNs : Prop := ∀ (K F : Type) [Field K] [CharZero K] [Field F] [Algebra K F] (g t : ℕ) (x y b : Fin g → F),
  IsSchemesCurvesExistsPred96 K t x y → AlgebraicIndependent K b → ∃ m : AbelianHeightsNs168 K F g, (∀ i, (m.coord i : F) = x i) ∧
    (m.coeff : F) = ∏ i, (2 * y i + x i)⁻¹ ∧ ∀ s, 0 < m.IsCoeffNormSumEqPred s ∧ m.IsCoeffNormSumEqPred s ≤ (2 * measurable_det_deriv_subset_lem t) ^ g

def SchemesCurvesStruct224 : Prop := ∀ (K F : Type) [Field K] [Field F] [Algebra K F] (O : ValuationSubring F) (t : ℕ)
  (x y : F), IsMvpolyPolyFinrankExistsPred92 t x y → ∃ a ∈ O, ∃ u : Fˣ, (2 * y + x)⁻¹ • D K F x = a • (u : F)⁻¹ • D K F u

def FinrankLogStruct12 : Prop := ∀ (K F : Type) [Field K] [NumberField K] [Field F] [Algebra K F] (g : ℕ)
  (m : AbelianHeightsNs168 K F g) (V : ℝ), 0 < V → (∀ s, m.IsCoeffNormSumEqPred s ≤ ENNReal.ofReal V) →
    (∀ O : ValuationSubring F, InLogLattice O 1 (m.primeSpectrumCoeffDef K F)) →
      ((finrank ℚ K * (-Real.log V / 2) : ℝ) : EReal) ≤ m.mvpolyPolyIdealDef_80

def PrimeSpectrumIdealNormIdealStruct32 : Prop := ∀ (K : Type) [Field K] [NumberField K] (n : ℕ), n ≠ 0 →
  ∃ S : Finset (HeightOneSpectrum (𝓞 K)), (∀ w ∉ S, (n : 𝓞 K) ∉ w.asIdeal) ∧
    ∑ w ∈ S, Real.log (Ideal.absNorm w.asIdeal) ≤ finrank ℚ K * Real.log n

def SchemesCurvesStruct58 : Prop := ∀ (F : Type) [Field F] [DecidableEq F] (v : Valuation F ℝ≥0) (W : WeierstrassCurve ℤ)
  (n : ℕ) (x y x' y' : F) (h : (W.baseChange F).toAffine.Nonsingular x y)
  (h' : (W.baseChange F).toAffine.Nonsingular x' y'), v (W.Δ : ℤ) = 1 → v n = 1 → n • Affine.Point.some x y h = 0 →
    (v x ≤ 1 ∧ v y ≤ 1) ∧ (n • Affine.Point.some x' y' h' = 0 → v (x' - x) < 1 → v (y' - y) < 1 → x' = x ∧ y' = y)

def IsSurjSchemeEqPred : Prop := ∀ (X : Scheme.{0}) [IsIntegral X] (E : Type) [Field E] (i : E →+* X.functionField)
  (P : Spec (.of E) ⟶ X), Spec.map (CommRingCat.ofHom i) ≫ P = X.fromSpecStalk (genericPoint X) → Function.Surjective i

def ArtinGaloisNs2906 : Prop := ∀ (K : Type) [Field K] (A B C : AbelianVariety K) (p : C.toOver ⟶ A.toOver)
  (q : C.toOver ⟶ B.toOver), IsIso (lift p q) → ∃ (i : A.SchemesCurvesStruct8 →ₐ[K] C.SchemesCurvesStruct8)
    (j : B.SchemesCurvesStruct8 →ₐ[K] C.SchemesCurvesStruct8), IntermediateField.adjoin K (Set.range i ∪ Set.range j) = ⊤

def IsPrimeSpectrumIdealExistsPred : Prop := ∀ (K : IntermediateField ℚ (AlgebraicClosure ℚ)) [NumberField K] (t g : ℕ), 0 < t →
  ∃ (A : AbelianVariety K) (x y : Fin A.dim → A.SchemesCurvesStruct8), A.dim = g ∧ IsSchemesCurvesExistsPred96 K t x y ∧
    ∀ w : HeightOneSpectrum (𝓞 K), ((t * (16 * t - 1) : ℕ) : 𝓞 K) ∉ w.asIdeal → A.IsIdealPrimeSpectrumEqZeroPred w

def IsSchemesCurvesEqPred200 : Prop := Corollaries.AbelianHeightsStruct104 → SchemesCurvesStruct58
def IsCoreArithmeticEqPred1430 : Prop := IsSurjSchemeEqPred → ArtinGaloisNs2906
def IsSchemesCurvesEqPred20 : Prop := ∀ C, Dual.IsArtinGaloisEqPred754 C → Dual.AllVarietiesOccurInFamilies → Dual.MatrixLinearNs2650 →
  IsSchemesCurvesExistsPred98 → SchemesCurvesNormNs → SchemesCurvesStruct224 → FinrankLogStruct12 → PrimeSpectrumIdealNormIdealStruct32 → IsPrimeSpectrumIdealExistsPred → SlopeSharp

end Arithmetic2.AbelianHeights.Semiabelian
