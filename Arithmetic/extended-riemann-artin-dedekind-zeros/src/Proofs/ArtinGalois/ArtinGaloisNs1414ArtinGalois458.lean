module

public import Proofs.ArtinGalois.SchemesCurvesNs564ArtinGaloisEqPart8

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinDedekindLSeries.SchemesCurvesNs564.ArtinGaloisNs1414
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 CoreArithmeticNs176 AnalyticZeroFree AnalyticZeroFree.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

variable {E : SchemesCurvesNs564 L} (F : E.ArtinGaloisNs3050)

def artinGaloisDef_458 : E.w.W.M.F := core_arithmetic_prop_lem_1546 Finset.univ fun k => E.ℛ.matrix_linear_exists_lem_470 F.s F.q₁ (F.CombinatoricsGraphNs270 k)

def core_arithmetic_eq_lem_22754 (j : Fin F.M) : towerBound → convexMeasureDef_696 E.w.D F.q := E.mvpoly_poly_deriv_exists_lem_52 F.X (F.CombinatoricsGraphNs270 j)

def artinGaloisDef_226 (X₀ : towerBound → convexMeasureDef_696 E.w.D F.q) : E.w.W.M.F := E.ℛ.matrix_linear_exists_lem_470 F.y F.q X₀ ⊞₂ F.artinGaloisDef_1116

def artinGaloisDef_480 (X₀ : towerBound → convexMeasureDef_696 E.w.D F.q) : E.w.W.M.F :=
  (E.ℛ.matrix_linear_exists_lem_470 F.mvpolyPolyDef_720 F.q X₀ ⊞₂ artinGaloisDef_458 F) ⊞₂ E.ℛ.matrix_linear_exists_lem_470 F.c F.q X₀



end ArtinDedekindLSeries.SchemesCurvesNs564.ArtinGaloisNs1414

end
