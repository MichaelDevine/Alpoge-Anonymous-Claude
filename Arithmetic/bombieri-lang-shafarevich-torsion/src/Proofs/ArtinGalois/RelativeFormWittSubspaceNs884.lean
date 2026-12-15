module
public import Proofs.ArtinGalois.DualArtinGaloisPred154

@[expose] public section

noncomputable section
namespace Arithmetic2.AbelianHeights.RelativeForm
open NumberField IsDedekindDomain Module Neron

def WittSubspaceNs884 (K : Type) [Field K] [NumberField K] (A : AbelianVariety K) (m : AbelianHeightsNs168 K A.SchemesCurvesStruct8 A.dim)
    (H : ℝ) : Prop := IsSchemesCurvesPropPred32 m (smoothMultipliers K (𝓞 K) (m.primeSpectrumCoeffDef K A.SchemesCurvesStruct8)) H ∧
  ∀ 𝒩 : SchemesCurvesNs618 A (𝓞 K), 𝒩.IsSchemeExistsPred2 → IsSchemesCurvesPropPred32 m (𝒩.convexMeasureDef_76 (m.primeSpectrumCoeffDef K A.SchemesCurvesStruct8)) H

def IsArtinGaloisPropPred60 (C : ℕ → ℕ → ℕ) (P : ∀ (K : Type) [Field K] [NumberField K] (A : AbelianVariety K),
    AbelianHeightsNs168 K A.SchemesCurvesStruct8 A.dim → ℝ → Prop) : Prop :=
  ∀ (K : IntermediateField ℚ (AlgebraicClosure ℚ)) [NumberField K] (A : AbelianVariety K)
    (S : Finset (HeightOneSpectrum (𝓞 K))), (∀ w ∉ S, A.IsIdealPrimeSpectrumEqZeroPred w) →
    ∀ m : AbelianHeightsNs168 K A.SchemesCurvesStruct8 A.dim, m.Regular2 → P K A m (C A.dim (finrank ℚ K) *
      (1 + ∑ w ∈ S, Real.log (Ideal.absNorm w.asIdeal) + Real.log |(discr K : ℝ)|))

def IsArtinGaloisEqPred140 (C : ℕ → ℕ → ℕ) : Prop := IsArtinGaloisPropPred60 C fun K _ _ A m E => ∀ H,
  (Eventually2 K A.SchemesCurvesStruct8 fun L' K' _ _ _ _ _ => IsSchemesCurvesPropPred32 m (smoothMultipliers L' (𝓞 L') (m.primeSpectrumCoeffDef L' K')) H) →
    WittSubspaceNs884 K A m (H + E)

def IsArtinGaloisEqPred1912 (C : ℕ → ℕ → ℕ) : Prop := IsArtinGaloisPropPred60 C WittSubspaceNs884

end Arithmetic2.AbelianHeights.RelativeForm
