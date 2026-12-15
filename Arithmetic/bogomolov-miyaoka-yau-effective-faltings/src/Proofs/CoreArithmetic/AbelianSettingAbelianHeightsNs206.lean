import Proofs.AbelianHeights.AbelianSettingMvpolyPolyPred190
import Proofs.PolynomialRings.LogCotangentMvpolyPoly402
import Proofs.SchemesCurves.AbelianSettingSchemesCurvesNs398

namespace AbelianSetting

open Corollaries.LogCotangent Arithmetic2.V.EffectiveForm

def AbelianHeightsNs206 : Prop := SchemesCurvesNs398 → WittSubspaceNs72 → ∀ G G', CoreArithmeticNs78 1 G G' → AbelianHeightsNs116 G →
  IsMvpolyPolyCardLePred26 G → OffCosetsWith G' (wittSubspaceDef_390 G')

def IsCoreArithmeticEqPred514 : Prop := SchemesCurvesNs398 → SchemesCurvesNs668 → WittSubspaceNs72 → AdditionLawsExist

end AbelianSetting
