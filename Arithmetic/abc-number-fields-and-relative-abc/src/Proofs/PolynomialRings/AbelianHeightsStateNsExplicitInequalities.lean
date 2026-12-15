import Proofs.WittSubspace.AbelianHeightsStateNsStateMvpolyPolyFin
import Proofs.WittSubspace.PolynomialRingsNs106SystemPart3

noncomputable section
namespace Arithmetic2.AbelianHeightsStateNs
open WittSubspaceNs424 AbcStatement NumberField Height MvPolynomial Module V V.PolynomialRingsNs106

def ExplicitInequalities : Prop := ∀ combinatoricsGraphDef_72 𝒟 e B C, IsMvpolyPolyFinrankNeZeroPred2 combinatoricsGraphDef_72 𝒟 e B C →
  IsMvpolyPolyLogHeightExistsPred44 combinatoricsGraphDef_72 𝒟 (MatrixLinearNs108 e) (lift e B) (lift e C) ∧
      IsMvpolyPolyLogHeightNeZeroPred4 combinatoricsGraphDef_72 𝒟 (MatrixLinearNs108 e) (lift e B) (lift e C)

end Arithmetic2.AbelianHeightsStateNs
