module

public import Proofs.ArtinGalois.CoreArithmeticNs1014ArtinGaloisLt
public import Proofs.ConvexMeasure.ArtinGaloisNs776ConvexMeasureLe
public import Proofs.CoreArithmetic.CoreArithmeticNs292ConvexMeasureZmod

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinDedekindLSeries.SchemesCurvesNs564.ArtinGaloisNs942.CoreArithmeticNs1014
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 CoreArithmeticNs176 AnalyticZeroFree AnalyticZeroFree.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {E : SchemesCurvesNs564 L}

theorem IsCoreArithmeticMemPred22 (E : SchemesCurvesNs564 L) (F : E.ArtinGaloisNs662) (j : ℕ) (hj : j < F.S.r) :
    (IsArtinGaloisLtPred60 F j, IsArtinGaloisLtPred60 F j) ∈ artinGaloisDef_328 E.ℛ E.g := by
  have h := F.X.deriv_norm_eventually_lem
  have h1 := CombinatoricsGraphNs104.convex_measure_eq_lem_7358 h
  have h2 := CombinatoricsGraphNs104.convex_measure_eq_lem_7358 h1
  have hU : MatrixLinearNs1134 fun ω => F.X.U ω := CombinatoricsGraphNs104.convex_measure_eq_lem_7358 h2
  have h_eq_hyp_1366 : MatrixLinearNs1134 fun ω => F.X.U ω ⟨j, hj⟩ := ArtinGaloisNs38.CoreArithmeticNs292.convex_measure_prop_of_zmod_lem_218 hU ⟨j, hj⟩
  refine ⟨F.m', F.S.IsDetNormEqPred, inferInstance, F.e j, F.e j, fun ω => F.X.U ω ⟨j, hj⟩,
    le_trans F.prop_fld_1336 F.combinatorics_graph_le_lem_680, F.prop_fld_2122, ArtinGaloisNs1214.ArtinGaloisNs776.convex_measure_le_lem_2688 F j, ArtinGaloisNs1214.ArtinGaloisNs776.convex_measure_le_lem_2688 F j, F.val_fld_1712, h_eq_hyp_1366, ?_⟩
  rw [IsArtinGaloisLtPred60, dif_pos hj]

end ArtinDedekindLSeries.SchemesCurvesNs564.ArtinGaloisNs942.CoreArithmeticNs1014

end
