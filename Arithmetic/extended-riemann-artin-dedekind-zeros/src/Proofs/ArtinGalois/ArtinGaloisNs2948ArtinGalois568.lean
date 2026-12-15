module

public import Proofs.ArtinGalois.SchemesCurvesNs564ArtinGalois76

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinDedekindLSeries.SchemesCurvesNs564.ArtinGaloisNs2948
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 CoreArithmeticNs176 AnalyticZeroFree AnalyticZeroFree.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

variable {E : SchemesCurvesNs564 L}

def artinGaloisDef_568 (F : E.ArtinGaloisNs662) : E.w.W.M.F :=
  core_arithmetic_prop_lem_1546 Finset.univ fun j : Fin F.S.r => (F.σ j).toNNReal • IsMvpolyPolyIdealEqZeroPred12 E.w.W fun ω => (F.X.δ j ω, F.X.H j ω)

def artinGaloisDef_1460 (F : E.ArtinGaloisNs662) {m : ℕ} (C : towerBound → Fin m) : E.w.W.M.F :=
  (core_arithmetic_prop_lem_1546 Finset.univ fun j : Fin F.S.r => (F.σ 0 - F.σ j).toNNReal • IsMvpolyPolyIdealEqZeroPred12 E.w.W (F.X.H j)) ⊞₂
    (F.σ 0).toNNReal • IsMvpolyPolyIdealEqZeroPred12 E.w.W C

def artinGaloisDef_274 (F : E.ArtinGaloisNs662) : E.w.W.M.F := F.polyMatrixProdDef ⊞₂ (F.σ 0).toNNReal • IsMvpolyPolyIdealEqZeroPred12 E.w.W F.X.A

end ArtinDedekindLSeries.SchemesCurvesNs564.ArtinGaloisNs2948

end
