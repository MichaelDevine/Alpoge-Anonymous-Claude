module
public import Proofs.ArtinGalois.DualArtinGaloisPred154
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite

@[expose] public section

noncomputable section
namespace Arithmetic2.AbelianHeights.CoreArithmeticNs2408
open CategoryTheory AlgebraicGeometry MonObj NumberField Neron Dual

def IsArtinGaloisPropPred92 {L R : Type} [Field L] [CommRing R] [Algebra R L] {A : AbelianVariety L} (𝒩 : SchemesCurvesNs618 A R) :
    Prop := Surjective 𝒩.hom ∧ ∀ n : ℕ, 0 < n → ∃ f : 𝒩.left ⟶ 𝒩.left, LocallyQuasiFinite f ∧ f ≫ 𝒩.hom = 𝒩.hom ∧
      𝒩.generic ≫ f = (𝟙 A.toOver ^ n).left ≫ 𝒩.generic

def IsArtinGaloisIffPred58 : Prop := ∀ (K : IntermediateField ℚ (AlgebraicClosure ℚ)) [NumberField K] (A : AbelianVariety K)
  (m : AbelianHeightsNs168 K A.SchemesCurvesStruct8 A.dim) (𝒩 : SchemesCurvesNs618 A (𝓞 K)), m.Regular2 →
  IsArtinGaloisPropPred92 𝒩 ∨ IsProper 𝒩.hom → ∀ H, IsSchemesCurvesPropPred32 m (𝒩.convexMeasureDef_76 (m.primeSpectrumCoeffDef K A.SchemesCurvesStruct8)) H ↔
    Eventually2 K A.SchemesCurvesStruct8 fun L' K' _ _ _ _ _ => IsSchemesCurvesPropPred32 m (smoothMultipliers L' (𝓞 L') (m.primeSpectrumCoeffDef L' K')) H

def IsArtinGaloisEqPred1404 (C : ℕ → ℕ → ℕ → ℕ) : Prop := IsArtinGaloisPropPred154 C fun K _ _ A m H =>
  ∀ 𝒩 : SchemesCurvesNs618 A (𝓞 K), IsArtinGaloisPropPred92 𝒩 ∨ IsProper 𝒩.hom →
    IsSchemesCurvesPropPred32 m (𝒩.convexMeasureDef_76 (m.primeSpectrumCoeffDef K A.SchemesCurvesStruct8)) H

end Arithmetic2.AbelianHeights.CoreArithmeticNs2408
