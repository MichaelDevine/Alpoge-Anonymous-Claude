import Proofs.ArtinGalois.MatrixLinearNs832CoreArithmeticNs2402
import Proofs.ArtinGalois.PolynomialRingsNs1196LtPred8
import Proofs.LinearRecurrence.PolynomialRingsNs606DiscrPrimeExists

set_option autoImplicit false
noncomputable section
namespace PureShimura.MatrixLinearNs832
open PureShimura.ArtinGaloisNs1350 PureShimura.ArtinGaloisNs1350.CombinatoricsGraphNs618 PureShimura.SchemesCurvesNs

def IsCoreArithmeticLePred26 : Prop := IsPolynomialRingsEqPred1216 fun _ m V _ => ∀ A A', ConvexMeasureSitesNs m A' → m.SchemesCurvesNs856 V A' → A' ≤ A → A ≤ m.Γ → m.SchemesCurvesNs856 V A
def IsCoreArithmeticEqPred160 : Prop := ConvexMeasureNs1604.IsMatrixLinearEventuallyPred32 → AbsStruct34 → IsCoreArithmeticLePred26 → IsPrimeLePred38 → IsMvpolyPolyValIffPred2 → CombinatoricsGraphNs520 → matrixMatrixDef_282 → IsPrimeNePred12 → IsCoprimeExistsPred16 → MeasurableAbsStruct → IsCoprimeMemPred6 → IsMatrixLinearEqPred458 → IsCoprimeEqPred → IsAbsMemPred40 →
  ∀ S, CoreArithmeticNs3762.IsPrimeExistsPred136 S → PolynomialRingsNs1196.IsMeasurableExistsPred S
def IsCoreArithmeticEqPred550 : Prop := CoreArithmeticNs3762.IsFinrankExistsPred134 → IsCoprimeMemPred2 → ∀ S, CoreArithmeticNs3762.IsPrimeExistsPred136 S → PolynomialRingsNs606.IsDiscrPrimeValExistsPred S

end PureShimura.MatrixLinearNs832
