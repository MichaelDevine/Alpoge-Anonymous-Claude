import Proofs.CoreArithmetic.CoreArithmeticUnitPart43
import Proofs.PolynomialRings.PolynomialRingsNs410MatrixLinearGen
import Proofs.CoreArithmetic.KCombinatoricsGraphNs470
import Proofs.SchemesCurves.TMatrixLinear666
import Proofs.CoreArithmetic.ArtinGaloisNs790NormEqPred2
import Proofs.CoreArithmetic.CoreArithmeticNs2384PrimeNormExists
import Proofs.PolynomialRings.KPolynomialRingsMem
import Proofs.CombinatoricsGraph.CoreArithmeticNs2794ZmodPrime10
import Proofs.SchemesCurves.TSchemesCurves650
import Proofs.SchemesCurves.SchemesCurvesNs36SuppCoeff
import Proofs.MatrixLinear.KMatrixLinearNs1282

namespace SchemesCurvesNs286.T

open Complex Matrix CoreArithmeticNs1168.K

abbrev MatrixLinearNs1474 := V (Fin 2)

abbrev CoreArithmeticNs180 := Matrix (Fin 2) (Fin 2) ℂ

def IsPolynomialRingsIffPred48 : Fin 6 → MatrixLinearNs1568 (Fin 2) 2 := ![(![1, 0], ![1, 0]), (![1, 0], ![1, 1]), (![0, 1], ![0, 1]),
  (![0, 1], ![1, 1]), (![1, 1], ![1, 0]), (![1, 1], ![0, 1])]

noncomputable def complexAnalyticDef_2 (i : Fin 6) : MatrixLinearNs1474 := IsConvexMeasureExistsPred2 (IsPolynomialRingsIffPred48 i)

noncomputable def cont_measurable_norm_eq_lem (Ω : CoreArithmeticNs180) (i : Fin 6) (a : MatrixLinearNs1474) : ℂ := CoreArithmeticNs1748 Ω (a + complexAnalyticDef_2 i) * CoreArithmeticNs1748 Ω (a - complexAnalyticDef_2 i)

end SchemesCurvesNs286.T
