import Proofs.SchemesCurves.SemiabelianSpec

noncomputable section
namespace Arithmetic2.AbelianHeights.Semiabelian
open CategoryTheory AlgebraicGeometry NumberField Neron

def IsArtinGaloisEqPred1728 : Prop := ∀ (K : IntermediateField ℚ (AlgebraicClosure ℚ)) (A : AbelianVariety K)
  (O : ValuationSubring K) (G : ArtinGaloisStruct584 O), IsProper G.X.hom → Flat G.X.hom →
    Nonempty (Grp.mk A.toOver ≅ injDef O.subtype G) → GeometricallyConnected G.X.hom

def SchemesCurvesNs730 : Prop := ∀ (K : IntermediateField ℚ (AlgebraicClosure ℚ)) [NumberField K] (A : AbelianVariety K)
  (𝒩 : SchemesCurvesNs618 A (𝓞 K)) (law : GrpObj (Over.mk 𝒩.hom)), IsProper 𝒩.hom → MatrixLinearNs1238 𝒩 law →
    GeometricallyIntegral 𝒩.hom ∧ IsSurjExistsPred8 𝒩

def IsArtinGaloisEqPred2222 : Prop := ArtinGaloisRingNs → CombinatoricsGraphNs176 → CMFieldProperties → IsArtinGaloisEqPred1728 → SchemesCurvesNs730

end Arithmetic2.AbelianHeights.Semiabelian
