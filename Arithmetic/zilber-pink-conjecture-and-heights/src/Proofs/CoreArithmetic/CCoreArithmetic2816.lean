import Proofs.CoreArithmetic.ArtinGaloisNs2270MvpolyPolyCard
import Proofs.CoreArithmetic.ArtinGaloisNs2270MatrixLinearLe
import Proofs.CoreArithmetic.ArtinGaloisNs2270MatrixLinearEq
import Proofs.MatrixLinear.CombinatoricsGraphNs948MvpolyPoly1138
import Proofs.ConvexMeasure.CoreArithmeticNs3740Deriv10

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.PolynomialRingsNs78.C
open PureShimura ArtinGaloisNs2270
open CoreArithmeticNs3740 (ArtinGaloisNs72)
variable (S : WittSubspaceNs1120) (D : PolynomialRingsNs280) (n : ℕ)
def coreArithmeticDef_2816 := IsMvpolyPolyCardExistsPred10 fun h : CombinatoricsGraphNs948.IsMvpolyPolyHasDerivEventuallyPred2 => h n
def coreArithmeticDef_810 := IsMvpolyPolyCardExistsPred10 fun h : CombinatoricsGraphNs948.IsLogCoeffExistsPred => h n
def coreArithmeticDef_2320 := IsMvpolyPolyCardExistsPred10 fun h : CombinatoricsGraphNs948.IsAbsEventuallyPred4 S => h n
def coreArithmeticDef_2216 := IsMvpolyPolyCardExistsPred10 fun h : CombinatoricsGraphNs948.IsPolynomialRingsEqPred76 S => h n
def coreArithmeticDef_878 := IsMvpolyPolyCardExistsPred10 fun h : CombinatoricsGraphNs948.IsMvpolyPolyLogHeightExistsPred6 S => h n
def coreArithmeticDef_1756 := IsMvpolyPolyCardExistsPred10 fun h : MatrixLinearNs1772.IsCardSumExistsPred8 => h n
def coreArithmeticDef_2652 := IsMvpolyPolyCardExistsPred10 fun h : CoreArithmeticNs3740.CoreArithmeticNs938 => h n
def coreArithmeticDef_1670 := IsMvpolyPolyCardExistsPred10 fun h : CoreArithmeticNs3740.IsPolynomialRingsNeZeroPred40 => h n
def coreArithmeticDef_1286 := IsMvpolyPolyCardExistsPred10 fun h : CoreArithmeticNs3740.artinGaloisDef_846 => h n
def coreArithmeticDef_2650 := IsMvpolyPolyCardExistsPred10 fun h : PolynomialRingsNs606.IsLogExistsPred14 S ∧ ArtinGaloisNs72 D => h.1 D h.2
def coreArithmeticDef_2330 := IsMvpolyPolyCardExistsPred10 fun h : MatrixLinearNs1772.IsFinrankExistsPred72 S ∧ ArtinGaloisNs72 D => h.1 D h.2
def coreArithmeticDef_2258 := IsMvpolyPolyCardExistsPred10 fun h : CombinatoricsGraphNs948.CoreArithmeticNs1250 S ∧ ArtinGaloisNs72 D ∧ MatrixLinearNs1772.WittSubspaceNs1056 (S.C D) => h.1 D h.2.1 h.2.2 n
def coreArithmeticDef_670 := IsMvpolyPolyCardExistsPred10 fun h : PolynomialRingsNs606.IsCoprimeAbsExistsPred6 S ∧ ArtinGaloisNs72 D => h.1 D h.2 n
end PureShimuraBounds.PolynomialRingsNs78.C
