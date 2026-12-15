module

public import Proofs.ArtinGalois.ArtinGaloisNs1414ArtinGalois458
public import Proofs.MatrixLinear.MatrixLinearNs370ConjPart2

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinDedekindLSeries.SchemesCurvesNs564.ArtinGaloisNs1414
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 CoreArithmeticNs176 AnalyticZeroFree AnalyticZeroFree.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem artin_galois_eq_lem_3320 {E : SchemesCurvesNs564 L} (F : E.ArtinGaloisNs3050) (j : Fin F.M) :
    MatrixLinearNs1134 fun ω => (core_arithmetic_eq_lem_22754 F j ω, fun k => F.CombinatoricsGraphNs270 k ω) := by
  exact MatrixLinearNs1134.matrix_linear_eq_lem_2346 F.deriv_norm_eventually_lem fun xs : Fin F.M → convexMeasureDef_696 E.w.D F.q₁ => fun d => (((xs j d).val : ℕ) : ZMod F.q)

end ArtinDedekindLSeries.SchemesCurvesNs564.ArtinGaloisNs1414

end
