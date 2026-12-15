module

public import Proofs.ArtinGalois.SchemesCurvesNs564ArtinGalois76

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinDedekindLSeries.SchemesCurvesNs564.ArtinGaloisNs942
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 CoreArithmeticNs176 AnalyticZeroFree AnalyticZeroFree.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

variable {E : SchemesCurvesNs564 L}

def MatrixLinearNs2588 (F : E.ArtinGaloisNs662) (j : Fin F.S.r) : towerBound → convexMeasureDef_696 E.w.D (F.S.N j) :=
  fun ω => F.X.X' j ω - Local2.CoreArithmeticNs3248.zmodDef_106 (F.S.N j) (F.X.U ω j)

def artinGaloisDef_930 (F : E.ArtinGaloisNs662) : E.w.W.M.F :=
  core_arithmetic_prop_lem_1546 Finset.univ fun j : Fin F.S.r => (F.σ j).toNNReal • IsMvpolyPolyIdealEqZeroPred12 E.w.W (MatrixLinearNs2588 F j)

def artinGaloisDef_552 (F : E.ArtinGaloisNs662) : E.w.W.M.F :=
  core_arithmetic_prop_lem_1546 Finset.univ fun j : Fin F.S.r => (F.σ j).toNNReal • IsMvpolyPolyIdealEqZeroPred12 E.w.W (fun ω => F.X.U ω j)

def artinGaloisDef_738 (F : E.ArtinGaloisNs662) : E.w.W.M.F :=
  E.A • E.artinGaloisDef_332 (fun j : Fin F.S.r => F.e j) (fun _ => F.S.IsDetNormEqPred) (fun j ω => F.X.U ω j)

end ArtinDedekindLSeries.SchemesCurvesNs564.ArtinGaloisNs942

end
