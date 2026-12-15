import Proofs.MatrixLinear.CoreArithmeticNs12ArtinGaloisStruct86

namespace Arithmetic2.Parshin.CoreArithmeticNs12

theorem polynomial_rings_eq_lem_56
    (ArtinGaloisNs1786 : IsMatrixLinearEqPred824) (ArtinGaloisNs2314 : IsMatrixLinearEqPred108) (ArtinGaloisNs2436 : IsMatrixLinearEqPred416) (ArtinGaloisNs112 : IsArtinGaloisEqPred2088) (ArtinGaloisNs2236 : IsMatrixLinearEqPred2032)
    (ArtinGaloisNs1308 : IsMatrixLinearEqPred1612) (ArtinGaloisNs1124 : IsMatrixLinearEqPred184) (ArtinGaloisNs1614 : IsMatrixLinearEqPred1364) (ArtinGaloisNs1304 : CombinatoricsGraphValNs)
    (ArtinGaloisNs1382 : IsMatrixLinearEqPred1468) (ArtinGaloisNs2748 : IsMatrixLinearEqPred376) (ArtinGaloisNs1572 : IsArtinGaloisEqPred1516) (ArtinGaloisNs554 : IsMatrixLinearEqPred432) (ArtinGaloisNs2670 : IsMatrixLinearEqPred1144)
    (ArtinGaloisNs3018 : IsMatrixLinearEqPred1284) (ArtinGaloisNs1428 : PolynomialRingsNs1002) (ArtinGaloisNs2350 : IsMatrixLinearEqPred1572) (MatrixLinearNs210 : IsMatrixLinearEqPred2026)
    (ArtinGaloisNs252 : IsMatrixLinearEqPred1892) (ArtinGaloisNs742 : IsMatrixLinearEqPred846) (ArtinGaloisNs284 : IsMatrixLinearEqPred168) (matrix_linear_eq_lem_2652 : IsMatrixLinearEqPred1618) (ArtinGaloisNs794 : IsMatrixLinearEqPred1940)
    (ArtinGaloisNs458 : IsMatrixLinearEqPred328) (ArtinGaloisNs2410 : IsMatrixLinearEqPred1062) (ArtinGaloisNs1254 : SchemesCurvesNs148) (artin_galois_eq_lem_7306 : IsMatrixLinearEqPred56) :
    ArtinGaloisNs206 → MatrixLinearStruct228 := fun k =>
  have h_step_hyp_10326 : CoreArithmeticModelNs2 := ArtinGaloisNs1786 k
  have h_step_hyp_45268 : IsMatrixLinearIffPred142 := ArtinGaloisNs2314 k
  have h_eq_hyp_7482 : SchemesCurvesNs112 := ArtinGaloisNs2436 k
  have h_step_hyp_30092 : CoreArithmeticNs2600 := ArtinGaloisNs112 k h_step_hyp_10326 h_step_hyp_45268 h_eq_hyp_7482
  have h_step_hyp_32086 : IsMatrixLinearIffPred58 := ArtinGaloisNs2236 k h_eq_hyp_7482
  have h_step_hyp_10552 : IsAbsSumNeZeroPred4 := ArtinGaloisNs1308 k h_eq_hyp_7482 h_step_hyp_32086
  have h_step_hyp_61174 : IsMatrixLinearNeZeroPred12 := ArtinGaloisNs1124 k h_eq_hyp_7482 h_step_hyp_32086
  have h_step_hyp_58216 : IsMatrixLinearExistsPred236 := ArtinGaloisNs1614 k h_eq_hyp_7482 h_step_hyp_32086
  have h_step_hyp_43388 : IsMatrixLinearEqZeroPred40 := ArtinGaloisNs1304 k h_eq_hyp_7482 h_step_hyp_32086
  have h_step_hyp_7970 : TensorLiouvilleNs4 := ArtinGaloisNs1382
  have h_step_hyp_24860 : IsSumExistsPred64 := ArtinGaloisNs2748 k h_step_hyp_61174 h_step_hyp_43388 h_step_hyp_7970
  have h_step_hyp_7376 : CoreArithmeticEvalNs := ArtinGaloisNs1572 k h_eq_hyp_7482 h_step_hyp_32086 h_step_hyp_10552 h_step_hyp_61174
  have h_step_hyp_34982 : IsAbsExistsPred364 := ArtinGaloisNs554 k h_eq_hyp_7482 h_step_hyp_32086 h_step_hyp_7376
  have h_eq_hyp_6892 : ConvexMeasureNs280 := ArtinGaloisNs2670 k h_eq_hyp_7482 h_step_hyp_32086 h_step_hyp_10552 h_step_hyp_7376
  have h_step_hyp_30446 : IsMvpolyPolyIdealLtPred16 := ArtinGaloisNs3018 k h_eq_hyp_7482 h_step_hyp_32086 h_eq_hyp_6892
  have h_eq_hyp_4030 : MatrixLinearNs24 := ArtinGaloisNs1428 k
  have h_step_hyp_57594 : IsMatrixLinearExistsPred288 := ArtinGaloisNs2350 k
  have h_step_hyp_38812 : IsSubmoduleSumExistsPred6 := MatrixLinearNs210 k h_step_hyp_57594
  have h_step_hyp_32066 : CoreArithmeticNs48 := ArtinGaloisNs252
  have h_step_hyp_15940 : MatrixLinearStruct236 := ArtinGaloisNs742 k
  have h_step_hyp_22578 : IsLinIndepNePred := ArtinGaloisNs284 k
  have h_step_hyp_11002 : CoreArithmeticPointsNs := matrix_linear_eq_lem_2652 k h_step_hyp_22578
  have h_step_hyp_58248 : IsMatrixLinearExistsPred506 := ArtinGaloisNs794 k h_eq_hyp_7482
  have h_step_hyp_8670 : IsMatrixLinearExistsPred250 := ArtinGaloisNs458 k h_step_hyp_58248
  have h_step_hyp_19466 : IsMatrixLinearIffPred4 := ArtinGaloisNs2410 k h_step_hyp_22578 h_step_hyp_58248
  have h_step_hyp_25544 : PolynomialRingsStruct268 := ArtinGaloisNs1254 k h_step_hyp_15940 h_step_hyp_8670 h_step_hyp_19466
  have h_step_hyp_59148 : CombinatoricsGraphNs772 := artin_galois_eq_lem_7306 k h_step_hyp_10326 h_eq_hyp_4030 h_step_hyp_57594
  ⟨h_step_hyp_10326, h_eq_hyp_7482, h_step_hyp_30092, h_step_hyp_32086, h_step_hyp_10552, h_step_hyp_61174, h_step_hyp_58216, h_step_hyp_43388, h_step_hyp_24860, h_step_hyp_7376, h_step_hyp_34982, h_eq_hyp_6892,
  h_step_hyp_30446, h_eq_hyp_4030, h_step_hyp_57594, h_step_hyp_38812, h_step_hyp_32066, h_step_hyp_15940, h_step_hyp_22578, h_step_hyp_11002, h_step_hyp_58248, h_step_hyp_8670, h_step_hyp_19466,
  h_step_hyp_25544, h_step_hyp_59148⟩

end Arithmetic2.Parshin.CoreArithmeticNs12
