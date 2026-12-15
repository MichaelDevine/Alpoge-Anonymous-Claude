import Proofs.WittSubspace.MilnorWoodPolarForm
import Proofs.AbelianHeights.SmoothCurveHeightWith
import Proofs.SchemesCurves.SmoothCurveVanishesAt

noncomputable section
namespace Arithmetic2.SmoothCurve
open MilnorWood Module NumberField IsDedekindDomain Polynomial
open scoped LaurentSeries

section
variable {F : Type} [Field F] [NumberField F]

def Pair.IsPolyPrimeSpectrumIdealMemPred (P : Pair F) (S : Finset (HeightOneSpectrum (𝓞 F))) : Prop :=
  ∀ l ∉ S, P.IsMvpolyPolyPropPred52 (l.valuation F).valuationSubring

def bound (S : Finset (HeightOneSpectrum (𝓞 F))) (a b B : ℝ) : ℝ :=
  a * ∑ l ∈ S, Real.log (Ideal.absNorm l.asIdeal) + b * Real.log |(discr F : ℝ)| + B

end

def FinrankStruct28 (g r : ℕ) (ε B : ℝ) : Prop := ∀ (F : Type) [Field F] [NumberField F] (C : SmoothCurve F) (x : C.CoreArithmeticNs62)
  j S, finrank ℚ F ≤ r → C.genus = g → IsArtinGaloisIffPred116 x j → C.IsPolyPrimeSpectrumIdealMemPred S →
    HeightLe g (regularOff j) (bound S (1 + ε) (1 + ε) B)

def FinrankStruct24 (g n r : ℕ) (ε B : ℝ) : Prop := ∀ (F : Type) [Field F] [NumberField F] (P : Pair F) j I S,
  finrank ℚ F ≤ r → P.C.genus = g → P.degree_2 = n → IsArtinGaloisIffPred116 P.x j → P.IsIdealIffPred j I → P.IsPolyPrimeSpectrumIdealMemPred S →
    DivisorHeightLe g I (bound S (1 + ε) (1 + ε) B)

def FinrankInjStruct (g n r : ℕ) (ε B : ℝ) : Prop := ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E]
  [Algebra F E] (P : Pair F) j (y : Fin n → P.C.CoreArithmeticNs62) (χ : Fin n → regularOff j →ₐ[F] F) S, finrank ℚ F ≤ r →
  P.C.genus = g → IsArtinGaloisIffPred116 P.x j → Function.Injective y → (P.Δ : Set P.C.X) = .range (fun i => (y i).polynomial_rings_prop_lem_22) →
  (∀ i, CombinatoricsGraphAnalyticNs j (y i) (χ i)) → P.IsPolyPrimeSpectrumIdealMemPred S → ∃ χ' : Fin n → extend_2 (regularOff j) E →ₐ[E] E, SamePoints χ χ' ∧
    ∀ m : ℕ, 0 < m → PolarFormsLe m χ' (m * finrank F E * bound S (1 + ε) (1 + ε) B)

def LineHeightWith (n r : ℕ) (a b B : ℝ) : Prop := ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E]
  [Algebra F E] (P : Pair F) u f (α : Fin n → E) S, finrank ℚ F ≤ r → P.IsSchemesCurvesIffPred52 u f →
  f.map (algebraMap F E) = ∏ i, (Polynomial.X - C (α i)) → P.IsPolyPrimeSpectrumIdealMemPred S → diffHeight α / finrank F E ≤ bound S a b B

def IsSeparableExistsPred14 : Prop := ∀ n : ℕ, 3 ≤ n → ∀ c < (1 : ℝ), ∀ c' B, ¬ LineHeightWith n 1 c c' B ∧ ¬ LineHeightWith n n c' c B

def AbelianHeightsStruct6 : Prop := ∀ (F : Type) [Field F] [NumberField F],
  (∀ g : ℕ, 0 < g → ∃ P : Pair F, P.C.genus = g ∧ P.degree_2 = 2) ∧ ∀ P : Pair F, 0 < P.C.genus → ∃ S, P.IsPolyPrimeSpectrumIdealMemPred S

end Arithmetic2.SmoothCurve
