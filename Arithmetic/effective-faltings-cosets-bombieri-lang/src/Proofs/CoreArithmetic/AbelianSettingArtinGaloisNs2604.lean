import Proofs.AbelianHeights.AbelianSettingFinrankClosedExists
import Proofs.ArtinGalois.LogCotangentMvpolyPolyEqPart2
import Proofs.ArtinGalois.LogCotangentMatrixLinearNs902
import Proofs.SchemesCurves.AbelianSettingSchemesCurvesNs708
import Proofs.SchemesCurves.SchemesCurvesNs232MvpolyPolyExists

namespace AbelianSetting

open Corollaries.LogCotangent

def ArtinGaloisNs2604 : Prop := SchemesCurvesNs398 → SchemesCurvesNs668 → WittSubspaceNs72 → SchemesCurvesNs708 → PolynomialRingsNs904 →
  ∀ α, IsMvpolyPolyEqPred106 α → IsFinrankClosedExistsPred α

namespace SchemesCurvesNs232

def SchemesCurvesNs748 : Prop := IsSchemesCurvesExistsPred54 → SchemesCurvesNs398 → WittSubspaceNs72 → SchemesCurvesNs708 → ArtinGaloisNs1264 → IsMvpolyPolyClosedIffPred →
  PolynomialRingsNs904 → ∀ α β, CosetListWith α β → IsClosedExistsPred4 α β

end SchemesCurvesNs232
end AbelianSetting
