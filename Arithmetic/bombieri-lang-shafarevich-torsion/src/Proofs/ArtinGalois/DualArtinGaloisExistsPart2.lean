module
public import Proofs.SchemesCurves.NeronRegularOn

@[expose] public section

noncomputable section
namespace Arithmetic2.AbelianHeights.Dual
open AlgebraicGeometry NumberField Neron

def IsArtinGaloisExistsPred536 : Prop := ∀ g, ∃ (K : IntermediateField ℚ (AlgebraicClosure ℚ)) (_ : NumberField K)
  (A : AbelianVariety K), A.dim = g ∧ ∀ (L : Type) [Field L] [NumberField L] (a : K →+* L),
    ∃ (A' : AbelianVariety L) (ψ : A.SchemesCurvesStruct8 →+* A'.SchemesCurvesStruct8) (𝒩 : SchemesCurvesNs618 A' (𝓞 L)),
      IsCompositum a (algebraMap K _) (algebraMap L _) ψ ∧ IsProper 𝒩.hom

end Arithmetic2.AbelianHeights.Dual
