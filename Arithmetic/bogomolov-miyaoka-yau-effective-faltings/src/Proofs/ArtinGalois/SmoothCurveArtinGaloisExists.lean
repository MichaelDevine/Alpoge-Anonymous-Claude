import Proofs.WittSubspace.MilnorWoodSubmoduleCoeffWitt
import Proofs.SchemesCurves.Arithmetic2FormsOn

noncomputable section
namespace Arithmetic2.SmoothCurve
open MilnorWood Module IntermediateField NumberField
open scoped LaurentSeries

section
variable (k K : Type) [Field k] [Field K] [Algebra k K]

def IsArtinGaloisExistsPred16 : Prop := ∃ t : K, Transcendental k t ∧ FiniteDimensional k⟮t⟯ K

def IsFunctionField : Prop := IsArtinGaloisExistsPred16 k K ∧ ∀ x : K, IsAlgebraic k x → ∃ c : k, algebraMap k K c = x

def core_arithmetic_eq_lem_2900 : Submodule k Ω[K⁄k] := ⨅ (O : ValuationSubring K) (_ : ∀ c : k, algebraMap k K c ∈ O), formsOn k O

def card_le_lem_860 : Set (ValuationSubring K) :=
  {O | (∀ c : k, algebraMap k K c ∈ O) ∧ ∀ y ∈ O, ∃ c : k, O.valuation (y - algebraMap k K c) < 1}

end

def IsArtinGaloisIffPred116 {F : Type} [Field F] {C : SmoothCurve F} (x : C.CoreArithmeticNs62) (j : C.field →ₐ[F] F⸨X⸩) : Prop :=
  (∃ t, (j t).order = 1) ∧ ∀ f, 0 ≤ (j f).order ↔ f ∈ localRing x.polynomial_rings_prop_lem_22

def CMFieldProperties : Prop := ∀ (F : Type) [Field F] [PerfectField F] (C : SmoothCurve F), IsFunctionField F C.field ∧
  C.forms = core_arithmetic_eq_lem_2900 F C.field ∧ IsFinrankEventuallyPred F C.field C.genus ∧
    ∃ e : C.CoreArithmeticNs62 ≃ card_le_lem_860 F C.field, ∀ x, (e x).1.toSubring = localRing x.polynomial_rings_prop_lem_22

def CoreArithmeticNs1532 : Prop := ∀ (F : Type) [Field F] [PerfectField F] (C : SmoothCurve F),
  (∀ x : C.CoreArithmeticNs62, ∃ j, IsArtinGaloisIffPred116 x j) ∧ (∀ j : C.field →ₐ[F] F⸨X⸩, (∃ t, (j t).order = 1) → ∃ x, IsArtinGaloisIffPred116 x j) ∧
    ∀ x : C.CoreArithmeticNs62, ∃ U : C.X.Opens, (U : Set C.X) = {x.polynomial_rings_prop_lem_22}ᶜ ∧
      ∀ j, IsArtinGaloisIffPred116 x j → (regularOff j : Set F⸨X⸩) = j '' submoduleDef_2 U

def FinPlaceStruct8 : Prop := ∀ (F : Type) [Field F] [NumberField F] (C : SmoothCurve F) (w : FinitePlace F)
  (O : ValuationSubring F), (∀ a, a ∈ O ↔ w a ≤ 1) → (C.IsSchemesCurvesExistsPred4 O ↔ IsFinrankSurjAbsIffPred C.field C.genus w.1)

def MatrixLinearNs2770 : Prop := ∀ (F K : Type) [Field F] [PerfectField F] [Field K] [Algebra F K], IsFunctionField F K →
  ∃ C : SmoothCurve F, Nonempty (C.field ≃ₐ[F] K)

def PrimeSpectrumIdealNormIdealStruct8 (g r : ℕ) (ε B : ℝ) : Prop := ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E]
  [Algebra F E] (C : SmoothCurve F) (x : C.CoreArithmeticNs62) (j : C.field →ₐ[F] F⸨X⸩)
  (S : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 F))), finrank ℚ F ≤ r → C.genus = g → IsArtinGaloisIffPred116 x j →
  C.IsPolyPrimeSpectrumIdealMemPred S → ∀ m : ℕ, 0 < m → IsInfPlaceFinPlaceLogHeightExistsPred6 m (extend_2 (regularOff j) E) (m * finrank F E *
    ((1 + ε) * (∑ l ∈ S, Real.log (Ideal.absNorm l.asIdeal) + Real.log |(discr F : ℝ)|) + B))

end Arithmetic2.SmoothCurve
