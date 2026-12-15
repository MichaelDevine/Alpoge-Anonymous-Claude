import Proofs.ArtinGalois.CArtinGaloisEqPart5
import Proofs.PolynomialRings.CPolynomialRingsEqPart2
import Proofs.PolynomialRings.CPolynomialRingsEqPart9
import Proofs.ArtinGalois.CArtinGaloisEqPart3
import Proofs.PolynomialRings.CMatrixDetEq
import Proofs.PolynomialRings.CPolynomialRingsEqPart4
import Proofs.CoreArithmetic.CAbelianHeightsNs314
import Proofs.CoreArithmetic.CCoreArithmeticEqPart5
import Proofs.PolynomialRings.CPolynomialRingsEqPart8
import Proofs.ArtinGalois.CArtinGaloisEqPart4
import Proofs.CoreArithmetic.CCoreArithmeticIff
import Proofs.CombinatoricsGraph.CMatrixLinearLe
import Proofs.PolynomialRings.CPolynomialRingsEqPart7
import Proofs.PolynomialRings.CPolynomialRingsEqPart6
import Proofs.AbelianHeights.CWittSubspaceEq
import Proofs.PolynomialRings.CPolynomialRings198
import Proofs.PolynomialRings.CArtinGaloisStruct2
import Proofs.AbelianHeights.CAbelianHeightsEqPart3
import Proofs.ArtinGalois.CArtinGaloisIdeal
import Proofs.ArtinGalois.PolynomialRingsNs1640SumEq20
import Proofs.ArtinGalois.CIdealExistsPrime
import Proofs.CoreArithmetic.CComputableEq1116
import Proofs.CoreArithmetic.CCoreArithmeticEqPart11
import Proofs.ArtinGalois.CMatrixLinearEq
import Proofs.PolynomialRings.CPolynomialRingsEqPart5
import Proofs.CoreArithmetic.KCoreArithmetic1044
import Proofs.ArtinGalois.PolynomialRingsChainNs4MatrixLinearNs922
import Proofs.ArtinGalois.GeneralPositionArtinGaloisNs42
import Proofs.CoreArithmetic.FCoreArithmetic2408
import Proofs.CoreArithmetic.EffectiveFormCoreArithmetic1740
import Proofs.CoreArithmetic.TopCoreArithmeticEqPart4
import Proofs.ArtinGalois.UniformPoints2ArtinGaloisExists

open SmoothHypersurfaces.EffectiveForm

namespace ProjectiveVarieties.K

theorem core_arithmetic_prop_lem_944 : C.PolynomialRingsStruct406 where
  gauge := C.artin_galois_eq_lem_6402
  val_fld_2602 := C.polynomial_rings_eq_lem_6136
  coreArithmeticDef_2010 := C.polynomial_rings_eq_lem_1416
  val_fld_24 := C.artin_galois_eq_lem_4968
  val_fld_5734 := C.ideal_eq_lem_480
  val_fld_3466 := C.polynomial_rings_eq_lem_2880
  val_fld_1688 := C.core_arithmetic_eq_lem_6722
  val_fld_1108 := C.core_arithmetic_eq_lem_25324
  val_fld_3518 := C.polynomial_rings_eq_lem_344
  val_fld_292 := C.artin_galois_eq_lem_7964
  val_fld_5806 := C.core_arithmetic_iff_lem_126
  val_fld_2142 := C.combinatorics_graph_eq_lem_5124
  val_fld_6530 := C.polynomial_rings_eq_lem_7352
  val_fld_4020 := C.polynomial_rings_eq_lem_1270
  val_fld_1904 := C.abelian_heights_eq_lem_2140
  val_fld_2716 := C.polynomial_rings_prop_lem_198
  val_fld_4570 := C.computable_eq_lem_68
  val_fld_6196 := C.abelian_heights_eq_lem_808
  val_fld_1464 := C.artin_galois_eq_lem_2596
  val_fld_2320 := C.artin_galois_eq_lem_4506
  val_fld_386 := C.artin_galois_eq_lem_2560
  val_fld_4434 := C.computable_eq_lem_1116
  val_fld_3454 := C.core_arithmetic_eq_lem_12546
  effective := C.artin_galois_eq_lem_1342
  inst := C.polynomial_rings_eq_lem_4348

theorem core_arithmetic_eq_lem_21212 : C.PolynomialRingsStruct340 :=
  have o := core_arithmetic_eq_lem_15082
  have e := E.core_arithmetic_eq_lem_20606
  have l := E.core_arithmetic_prop_lem_1740
  have b := B.core_arithmetic_prop_lem_2436
  have IsNormAbsLtPred := B.core_arithmetic_eq_lem_4522
  have matrixLinearDef_216 := l.val_fld_3912 o e
  have convexMeasureDef_662 := b.val_fld_4734 IsNormAbsLtPred
  have ib := b.val_fld_6150 IsNormAbsLtPred
  have ge := UniformPoints2.Top.core_arithmetic_eq_lem_6754 (UniformPoints2.artin_galois_exists_lem_140 SmoothHypersurfaces.core_arithmetic_eq_lem_19960.val_fld_3556)
  ⟨IsNormAbsLtPred, e, matrixLinearDef_216, l.conductor o e matrixLinearDef_216 (l.val_fld_1852 o e), l.polynomial_rings_iff_of_mvpoly_poly_lem_10 o e, l.val_fld_4548 o e, l.val_fld_5150 o e matrixLinearDef_216,
    l.val_fld_1962 o e (l.val_fld_1016 o e), l.val_fld_1016 o e, l.val_fld_3220 o e, l.val_fld_438 o e, ib, convexMeasureDef_662, b.val_fld_1260 IsNormAbsLtPred, b.ideal_det_eq_lem_2 IsNormAbsLtPred,
    b.val_fld_596 IsNormAbsLtPred convexMeasureDef_662 (b.val_fld_1260 IsNormAbsLtPred) (b.core_arithmetic_eq_lem_17382 IsNormAbsLtPred) (b.val_fld_1650 IsNormAbsLtPred (b.val_fld_5776 IsNormAbsLtPred ib)) (b.val_fld_4222 IsNormAbsLtPred),
    core_arithmetic_prop_lem_140.polynomial_rings_eq_lem_3916 o core_arithmetic_eq_lem_4462 IsNormAbsLtPred.val_fld_5140, core_arithmetic_prop_lem_140.val_fld_4908 o core_arithmetic_eq_lem_4462 (core_arithmetic_prop_lem_140.wittDef_14 o) IsNormAbsLtPred.val_fld_5140,
    SmoothHypersurfaces.core_arithmetic_prop_lem_2436.traceDual o.val_fld_6310, SmoothHypersurfaces.core_arithmetic_prop_lem_890.hull SmoothHypersurfaces.core_arithmetic_prop_lem_890.val_fld_600, ge.1, ge.2.2⟩

theorem core_arithmetic_eq_lem_6682 : C.PolynomialRingsStruct114 :=
  have f := E.core_arithmetic_eq_lem_4562
  have l := E.core_arithmetic_prop_lem_1740
  ⟨f, l.val_fld_2000 f, l.val_fld_536 f, l.val_fld_1594 f (l.val_fld_2000 f) (l.val_fld_536 f)⟩

theorem core_arithmetic_eq_lem_8606 : ValAbsStruct6 :=
  artin_galois_eq_lem_5726 E.core_arithmetic_eq_lem_20606.sized E.core_arithmetic_eq_lem_20606.val_fld_4022 (artin_galois_iff_lem_448 Arithmetic2.WittSubspaceNs904.core_arithmetic_eq_lem_200 SmoothHypersurfaces.core_arithmetic_eq_lem_19960.compactness)

theorem core_arithmetic_eq_lem_2338 : IsLogHeightDiscrFinrankExistsPred8 := abelian_heights_eq_lem_3142 core_arithmetic_eq_lem_21778 tensor_liouville_eq_lem_170 (polynomial_rings_eq_lem_4832 tensor_liouville_eq_lem_170) (witt_subspace_lt_lem_52 E.core_arithmetic_eq_lem_20606.val_fld_3914) Arithmetic2.PointBounds.core_arithmetic_eq_lem_7970

end ProjectiveVarieties.K

namespace ProjectiveVarieties.CoreArithmeticNs2538

theorem polynomialRingsDef_18 : PolynomialRingsNs100 :=
  have z := SmoothHypersurfaces.core_arithmetic_eq_lem_19960
  K.PolynomialRingsChainNs4.abelian_heights_eq_lem_2838 core_arithmetic_eq_lem_15082 E.core_arithmetic_eq_lem_20606 E.core_arithmetic_eq_lem_4562 E.core_arithmetic_prop_lem_1740 (matrix_linear_eq_lem_926 core_arithmetic_eq_lem_15082) (core_arithmetic_prop_lem_3072.matrix_linear_eq_lem_10618 core_arithmetic_eq_lem_15082.matrixSumMatrixDef_20)
    (core_arithmetic_prop_lem_3072.val_fld_3132 core_arithmetic_eq_lem_15082.toCoreArithmeticStruct302 core_arithmetic_eq_lem_15082.val_fld_4590) ⟨core_arithmetic_eq_lem_9254, core_arithmetic_eq_lem_24664 SmoothHypersurfaces.core_arithmetic_prop_lem_2436 (core_arithmetic_prop_lem_590.val_fld_6032 z.val_fld_6496
      (Arithmetic2.Hyperbolic.core_arithmetic_prop_lem_2590.val_fld_2710 z.val_fld_860 z.IsMvpolyPolyAbsEventuallyPred)) core_arithmetic_prop_lem_764 core_arithmetic_prop_lem_2436,
      core_arithmetic_prop_lem_2122 SmoothHypersurfaces.core_arithmetic_prop_lem_2436 ProjectiveVarieties.core_arithmetic_eq_lem_20722.1 (SmoothHypersurfaces.CoreArithmeticNs3214.core_arithmetic_eq_lem_18732 SmoothHypersurfaces.CoreArithmeticNs3214.core_arithmetic_eq_lem_22030) ProjectiveVarieties.core_arithmetic_eq_lem_20722.2 core_arithmetic_prop_lem_764 core_arithmetic_prop_lem_2436, K.core_arithmetic_eq_lem_8606⟩
    core_arithmetic_eq_lem_306.1 K.core_arithmetic_eq_lem_172 K.core_arithmetic_eq_lem_2338 B.core_arithmetic_eq_lem_4522.val_fld_4660 B.core_arithmetic_eq_lem_4522.witt_subspace_eq_of_mvpoly_poly_lem_350 F.core_arithmetic_eq_lem_168

theorem core_arithmetic_eq_lem_6186 : FieldCase.General := (F.matrix_linear_prop_lem_2180 B.core_arithmetic_eq_lem_4522.witt_subspace_eq_of_mvpoly_poly_lem_350 F.core_arithmetic_eq_lem_168).2.2
  (K.GeneralPosition.core_arithmetic_eq_lem_15276 K.core_arithmetic_eq_lem_21212 K.core_arithmetic_eq_lem_6682 K.core_arithmetic_prop_lem_944 (E.core_arithmetic_prop_lem_1740.search E.core_arithmetic_eq_lem_4562) B.core_arithmetic_eq_lem_936 K.core_arithmetic_eq_lem_172 K.core_arithmetic_eq_lem_8606 K.core_arithmetic_eq_lem_2338)

theorem count_2 : GeneralTypeCase.Count2 := (G.matrix_linear_prop_lem_2180 K.core_arithmetic_eq_lem_16656 K.core_arithmetic_prop_lem_2882).1 core_arithmetic_eq_lem_6186

end ProjectiveVarieties.CoreArithmeticNs2538
