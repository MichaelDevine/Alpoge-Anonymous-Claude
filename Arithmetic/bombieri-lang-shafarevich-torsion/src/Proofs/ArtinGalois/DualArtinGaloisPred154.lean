module
public import Proofs.SchemesCurves.NeronRegularOn

@[expose] public section

noncomputable section
namespace Arithmetic2.AbelianHeights.Dual
open AlgebraicGeometry NumberField IsDedekindDomain Module Neron

def IsArtinGaloisPropPred154 (C : ℕ → ℕ → ℕ → ℕ) (P : ∀ (K : Type) [Field K] [NumberField K] (A : AbelianVariety K),
    AbelianHeightsNs168 K A.SchemesCurvesStruct8 A.dim → ℝ → Prop) : Prop :=
  ∀ (n : ℕ) (K : IntermediateField ℚ (AlgebraicClosure ℚ)) [NumberField K] (A : AbelianVariety K)
    (S : Finset (HeightOneSpectrum (𝓞 K))), (∀ w ∉ S, A.IsIdealPrimeSpectrumEqZeroPred w) →
    ∀ m : AbelianHeightsNs168 K A.SchemesCurvesStruct8 A.dim, m.Regular2 → P K A m (((A.dim : ℝ) / 2 + 1 / (n + 1 : ℝ)) *
      ((∑ w ∈ S, Real.log (Ideal.absNorm w.asIdeal) + Real.log |(discr K : ℝ)|) / finrank ℚ K) +
        C A.dim n (finrank ℚ K))

def IsArtinGaloisEqPred754 (C : ℕ → ℕ → ℕ → ℕ) : Prop := IsArtinGaloisPropPred154 C fun K _ _ A m H =>
  Eventually2 K A.SchemesCurvesStruct8 fun L' K' _ _ _ _ _ =>
    IsSchemesCurvesPropPred32 m (smoothMultipliers L' (𝓞 L') (m.primeSpectrumCoeffDef L' K')) H

def StableNeronHeightWith (C : ℕ → ℕ → ℕ → ℕ) : Prop := IsArtinGaloisPropPred154 C fun K _ _ A m H =>
  ∃ (L₁ : Type) (_ : Field L₁) (_ : NumberField L₁) (a : K →+* L₁), ∀ (L' : Type) [Field L'] [NumberField L']
    (b : L₁ →+* L') (A' : AbelianVariety L') [Algebra A.SchemesCurvesStruct8 A'.SchemesCurvesStruct8],
    IsCompositum (b.comp a) (algebraMap K _) (algebraMap L' _) (algebraMap A.SchemesCurvesStruct8 A'.SchemesCurvesStruct8) →
      ∀ 𝒩 : SchemesCurvesNs618 A' (𝓞 L'), 𝒩.IsSchemeExistsPred2 ∨ IsProper 𝒩.hom →
        IsSchemesCurvesPropPred32 m (𝒩.convexMeasureDef_76 (m.primeSpectrumCoeffDef L' A'.SchemesCurvesStruct8)) H

def IsFinrankLePred6 (C : ℕ → ℕ → ℕ → ℕ) : Prop :=
  IsArtinGaloisPropPred154 C fun K _ _ _ m H => m.mvpolyPolyIdealDef_80 ≤ ((finrank ℚ K * H : ℝ) : EReal)

def AllVarietiesOccurInFamilies : Prop :=
  ∀ (K : IntermediateField ℚ (AlgebraicClosure ℚ)) [NumberField K] (A : AbelianVariety K),
    (∃ S : Finset (HeightOneSpectrum (𝓞 K)), ∀ w ∉ S, A.IsIdealPrimeSpectrumEqZeroPred w) ∧
    ∃ m : AbelianHeightsNs168 K A.SchemesCurvesStruct8 A.dim, m.Regular2 ∧ ∀ m' : AbelianHeightsNs168 K A.SchemesCurvesStruct8 A.dim,
      m'.Regular2 ↔ ∃ a : K, m'.primeSpectrumCoeffDef K A.SchemesCurvesStruct8 = algebraMap K A.SchemesCurvesStruct8 a • m.primeSpectrumCoeffDef K A.SchemesCurvesStruct8

end Arithmetic2.AbelianHeights.Dual
