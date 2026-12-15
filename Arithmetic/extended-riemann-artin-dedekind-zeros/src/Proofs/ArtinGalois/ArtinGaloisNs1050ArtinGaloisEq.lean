module

public import Proofs.ArtinGalois.ArtinGaloisNs1214CoreArithmetic1216
public import Proofs.ArtinGalois.FieldArtinGaloisEqPart15
public import Proofs.ConvexMeasure.ConvexMeasureBasicNs2BasicConvexMeasureEq
public import Proofs.ArtinGalois.ArtinGaloisNs2682ArtinGaloisEq

@[expose] public section

noncomputable section
open scoped BigOperators NumberField NNReal
namespace ArtinDedekindLSeries.SchemesCurvesNs564.ArtinGaloisNs1214.ArtinGaloisNs2370.ArtinGaloisNs1050
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 AnalyticZeroFree AnalyticZeroFree.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : Ext L)

theorem artin_galois_eq_zero_lem_352 {x : h.W.M.F} (hx : ConvexMeasureConeNs14 x) : x.integrable_integral_eq_of_tendsto_lem = 0 := by
  have hc : ConvexMeasureConeNs18 ((0 : h.W.M.F).convex_measure_eq_lem_126 1) := fun g => by
    rw [ConvexMeasureNs210.convex_measure_eq_lem_14, ConvexMeasureNs210.convex_measure_eq_lem_1200, ← ConvexMeasureNs210.convex_measure_eq_lem_14, convex_measure_eq_zero_lem_972]
  have e := FilteredRingGrading.convex_measure_eq_lem_5708 x 0 1
  have e0 := (h.convex_measure_iff_lem_368 _).1 hx _ hc
  rw [convex_measure_eq_zero_lem_128] at e
  linarith

theorem artin_galois_eq_lem_1116 {x : h.W.M.F} (hx : x.integrable_integral_eq_of_tendsto_lem = 0) (y : h.W.M.F) : tensorLiouvilleDef_126 x.matrix_linear_eq_lem_3254 y.matrix_linear_eq_lem_3254 = tensorLiouvilleDef_126 x y := by
  have hm := AnalyticZeroFree.Field.ConvexMeasureBasicNs2.convex_measure_eq_lem_1214 h
  rw [AnalyticZeroFree.Field.ArtinGaloisNs2682.ArtinGaloisNs920.artin_galois_eq_lem_9890 hm, AnalyticZeroFree.Field.ArtinGaloisNs2682.ArtinGaloisNs920.artin_galois_eq_lem_9170 hm, hx, zero_mul, sub_zero]

end ArtinDedekindLSeries.SchemesCurvesNs564.ArtinGaloisNs1214.ArtinGaloisNs2370.ArtinGaloisNs1050

end
