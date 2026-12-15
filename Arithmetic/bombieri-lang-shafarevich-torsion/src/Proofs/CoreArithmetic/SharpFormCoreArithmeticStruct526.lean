module
public import Proofs.MatrixLinear.SharpFormLogHeightSubmodule
public import Proofs.MatrixLinear.SharpFormCoreArithmeticNs3768
public import Proofs.PolynomialRings.SharpFormPolyProdPoly

@[expose] public section

namespace Arithmetic2.V.SharpForm
open Arithmetic2.V.MatrixLinearNs1664 Arithmetic2.V.MatrixLinearNs768.PolynomialRingsNs14

structure CoreArithmeticStruct526 : Prop where
  card_le_lem_860 : MatrixLinearNs12.WittSubspaceNs188
  short : PadicNormMatrixDetStruct
  bracket : MatrixLinearStruct192
  mvpolyPolyDef_368 : LinIndepSubmoduleCardStruct2
  core_arithmetic_eq_lem_14346 : AbelianHeightsStruct214
  ext : MatrixLinearNs2526.PolynomialRingsStruct226
  closure : CoreArithmeticNs144.ArtinGaloisStruct676
  lift : IsMvpolyPolyExistsPred24
  cut : PolynomialRingsNs1760
  coreArithmeticDef_1626 : WittSubspaceNs66.IsCoreArithmeticLePred296
  parameters : ∀ a, WittSubspaceNs66.PolynomialRingsNs1758 a (WittSubspaceNs66.coreArithmeticDef_1626 a)^[81]
  factor : ∀ a, WittSubspaceNs66.IsMvpolyPolyCoeffExistsPred44 a (WittSubspaceNs66.coreArithmeticDef_1626 a)^[81]
  convexMeasureDef_208 : One.SumStruct158

structure CoreArithmeticStruct130 : Prop where
  abs_iff_lem_210 : WittSubspaceNormsNs4
  matrix_linear_eq_lem_7270 : ValStruct28
  witt_subspace_eq_lem_3218 : WittSubspaceNs350
  matrix_linear_eq_lem_6716 : MatrixLinearNs676
  matrix_linear_eq_lem_12020 : MatrixLinearNs1808
  witt_subspace_eq_lem_192 : WittSubspaceNs1152
  witt_subspace_eq_lem_724 : WittSubspaceNs390
  padic_val_prime_abs_exists_lem : LogHeightPadicValLogStruct

structure CoreArithmeticStruct106 : Prop where
  mvpoly_poly_eq_lem_1728 : PolynomialRingsNormNs
  polynomial_rings_eq_lem_3578 : PolynomialRingsNs926
  core_arithmetic_eq_lem_25154 : IsMatrixLinearEqPred1734
  matrix_linear_eq_lem_12778 : IsMatrixLinearEqPred1862
  matrix_linear_eq_lem_11662 : MatrixLinearNs908
  polynomial_rings_eq_lem_3978 : PolynomialRingsSimpleNs2
  polynomial_rings_eq_lem_6416 : PolynomialRingsNs248
  polynomial_rings_eq_lem_6706 : PolynomialRingsNs426
  polynomial_rings_eq_lem_4768 : PolynomialRingsSimpleNs
  core_arithmetic_eq_lem_20432 : IsArtinGaloisEqPred382
  log_le_lem_104 : MatrixLinearStruct268
  core_arithmetic_eq_lem_20144 : IsWittSubspaceEqPred266

structure CoreArithmeticStruct44 : Prop where
  core_arithmetic_eq_lem_4014 : PolyCoeffNatDegStruct4
  core_arithmetic_eq_lem_3468 : CoreArithmeticNs3464
  polynomial_rings_eq_lem_3904 : PolynomialRingsValuedNs
  combinatorics_graph_mem_lem_342 : IsPolynomialRingsEqPred706
  matrix_linear_eq_lem_11442 : SumProdStruct10
  abs_eq_lem_674 : CardStruct146
  core_arithmetic_eq_lem_12634 : IsPolynomialRingsEqPred86
  core_arithmetic_eq_lem_14008 : IsCardSumProdExistsPred
  combinatorics_graph_eq_lem_3162 : SchemesCurvesNs368
  leadingTerm : SumProdStruct22
  combinatorics_graph_eq_lem_2964 : MvpolyPolySumStruct
  polynomial_rings_eq_zero_lem_226 : IsPolynomialRingsEqPred1160
  mvpoly_poly_eq_lem_2638 : IsPolynomialRingsEqPred1152
  mvpoly_poly_coeff_eq_zero_lem_52 : MvpolyPolyCoeffStruct38
  combinatorics_graph_eq_lem_1636 : IsPolynomialRingsEqPred1452
  matrix_linear_le_lem_2056 : PolynomialRingsNs1178
  core_arithmetic_eq_lem_1110 : PrimeStruct38
  core_arithmetic_eq_lem_25338 : IsPolynomialRingsEqPred814

structure CoreArithmeticStruct324 : Prop where
  matrixDef_666 : LinIndepMatrixDetStruct2
  det_ne_zero_lem_182 : IsMatrixLinearEqPred1614
  val_fld_4554 : IsMatrixLinearEqPred1880
  val_fld_598 : IsMatrixLinearEqPred764
  val_fld_5440 : IsMatrixLinearEqPred16
  val_fld_3398 : IsMatrixLinearEqPred1362
  val_fld_6342 : IsMatrixLinearEqPred1610
  val_fld_6476 : IsMatrixLinearEqPred1384
  val_fld_4918 : IsMatrixLinearEqPred1376
  matrix_eq_lem_1484 : ArtinGaloisNs1386

structure CoreArithmeticStruct438 : Prop where
  matrix_linear_eq_lem_11140 : MatrixLinearBracketNs
  matrix_linear_eq_lem_868 : PolynomialRingsNs728
  witt_subspace_eq_lem_2086 : WittSubspaceNs450
  witt_subspace_eq_lem_1968 : WittSubspaceNs1070
  det_exists_lem_26 : IsMatrixLinearEqPred110
  matrix_linear_eq_lem_8916 : MatrixLinearNs798
  core_arithmetic_eq_lem_3758 : IsMatrixLinearLePred154
  matrix_linear_eq_lem_13450 : AbelianHeightsNs288
  abs_le_lem_82 : MatrixLinearNs690
  matrix_linear_eq_lem_7088 : IsMatrixLinearEqPred1436

structure PolynomialRingsNs54 : Prop where
  ball : WittSubspaceNormsNs4
  etale : IsMvpolyPolyLePred82
  sized : IsMatrixLinearLePred80
  reg : MvpolyPolySumStruct8
  linear : IsWittTeichmullerMvpolyEqPred
  dependent : WittSubspaceStruct6
  mvpolyPolyDef_636 : IsMvpolyPolyExistsPred72
  bound : MatrixLinearStruct336
  above : MvpolyPolyStruct328
  adjoin : IsWittSubspaceLePred
  extension : MatrixLinearStruct268
  lift : LinIndepStruct12
  mult : IsMatrixLinearLePred154
  basis : IsLinIndepExpLePred2

theorem witt_subspace_prop_of_witt_mvpoly_lem_78 (k : CoreArithmeticStruct526) (l : CoreArithmeticStruct130) (g : CoreArithmeticStruct106) (s : CoreArithmeticStruct44) (o : CoreArithmeticStruct324)
    (c : CoreArithmeticStruct438) : PolynomialRingsNs54 :=
  have wittSubspaceDef_534 := l.witt_subspace_eq_lem_3218 k.card_le_lem_860
  have add := l.matrix_linear_eq_lem_6716 k.card_le_lem_860 l.abs_iff_lem_210
  have dichotomy := l.witt_subspace_eq_lem_192 k.card_le_lem_860 k.short l.abs_iff_lem_210 l.matrix_linear_eq_lem_7270
  have etale := g.mvpoly_poly_eq_lem_1728 k.coreArithmeticDef_1626 k.parameters
  have sized := g.polynomial_rings_eq_lem_3578 k.core_arithmetic_eq_lem_14346 k.ext etale
  have reg := g.core_arithmetic_eq_lem_25154 k.ext sized
  have linear := g.matrix_linear_eq_lem_12778 reg
  have dual := g.matrix_linear_eq_lem_11662 reg linear
  have dependent := g.polynomial_rings_eq_lem_3978 k.core_arithmetic_eq_lem_14346 sized reg
  have mvpolyPolyDef_636 := g.polynomial_rings_eq_lem_6416 k.coreArithmeticDef_1626 k.factor sized
  have above := g.polynomial_rings_eq_lem_4768 k.lift k.core_arithmetic_eq_lem_14346 k.ext etale
  have adjoin := g.core_arithmetic_eq_lem_20432 k.cut reg above
  have gate := g.core_arithmetic_eq_lem_20144 k.convexMeasureDef_208 wittSubspaceDef_534 reg linear dependent
  have roots := s.mvpoly_poly_eq_lem_2638 s.core_arithmetic_eq_lem_4014 s.core_arithmetic_eq_lem_3468 s.combinatorics_graph_eq_lem_2964 (s.polynomial_rings_eq_zero_lem_226 s.core_arithmetic_eq_lem_4014
    (s.polynomial_rings_eq_lem_3904 s.core_arithmetic_eq_lem_4014) (s.core_arithmetic_eq_lem_12634 s.matrix_linear_eq_lem_11442 s.abs_eq_lem_674) s.core_arithmetic_eq_lem_14008 s.combinatorics_graph_eq_lem_3162
    s.leadingTerm) (s.combinatorics_graph_mem_lem_342 s.core_arithmetic_eq_lem_4014 s.core_arithmetic_eq_lem_3468)
  have lift := s.core_arithmetic_eq_lem_25338 k.closure l.matrix_linear_eq_lem_7270 reg linear dual (g.polynomial_rings_eq_lem_6706 mvpolyPolyDef_636) (s.matrix_linear_le_lem_2056
    s.mvpoly_poly_coeff_eq_zero_lem_52 roots (s.combinatorics_graph_eq_lem_1636 s.core_arithmetic_eq_lem_4014 roots)) s.core_arithmetic_eq_lem_1110
  have iterates := o.val_fld_4554 reg linear
  have h_eq_hyp_226 := o.matrix_eq_lem_1484 l.matrix_linear_eq_lem_7270 reg linear dual (o.val_fld_4918 dichotomy reg iterates
    (o.val_fld_598 reg linear (o.det_ne_zero_lem_182 k.card_le_lem_860 l.matrix_linear_eq_lem_7270 o.matrixDef_666) iterates)
    (o.val_fld_6342 (o.val_fld_5440 k.card_le_lem_860 l.abs_iff_lem_210) (o.val_fld_3398 k.card_le_lem_860))
    (o.val_fld_6476 reg linear iterates))
  have matrix_linear_eq_lem_7380 := c.matrix_linear_eq_lem_8916 k.card_le_lem_860 l.abs_iff_lem_210 l.matrix_linear_eq_lem_7270 wittSubspaceDef_534 add (l.witt_subspace_eq_lem_724 k.card_le_lem_860 l.abs_iff_lem_210)
    l.padic_val_prime_abs_exists_lem reg linear g.log_le_lem_104 adjoin gate dual (c.matrix_linear_eq_lem_11140 reg g.log_le_lem_104)
    (c.matrix_linear_eq_lem_868 k.bracket k.mvpolyPolyDef_368 reg linear) (c.witt_subspace_eq_lem_1968 k.bracket k.card_le_lem_860 add
      (l.matrix_linear_eq_lem_12020 k.card_le_lem_860) reg linear (c.witt_subspace_eq_lem_2086 k.card_le_lem_860 l.abs_iff_lem_210)) (c.det_exists_lem_26 reg dual)
  ⟨l.abs_iff_lem_210, etale, sized, reg, linear, dependent, mvpolyPolyDef_636, g.polynomial_rings_eq_lem_6706 mvpolyPolyDef_636, above, adjoin, g.log_le_lem_104,
    lift, c.core_arithmetic_eq_lem_3758, c.matrix_linear_eq_lem_7088 wittSubspaceDef_534 dichotomy reg c.core_arithmetic_eq_lem_3758 matrix_linear_eq_lem_7380 (c.abs_le_lem_82 wittSubspaceDef_534 reg c.core_arithmetic_eq_lem_3758 h_eq_hyp_226
      (c.matrix_linear_eq_lem_13450 k.card_le_lem_860 l.abs_iff_lem_210 reg linear dual s.mvpoly_poly_coeff_eq_zero_lem_52 c.core_arithmetic_eq_lem_3758 lift gate) matrix_linear_eq_lem_7380)⟩

end Arithmetic2.V.SharpForm
