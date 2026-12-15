import Proofs.WittSubspace.GenusPolynomialRingsEq

namespace Arithmetic2.MilnorWood.Genus.PolynomialRingsNs50

structure WittSubspaceNs56 : Prop where
  val_fld_1160 : CoeffStruct22
  val_fld_4804 : IdealCoeffStruct
  root : ComplexAnalyticNs2
  val_fld_5560 : MatrixLinearNs1716
  move : CombinatoricsGraphNs704
  val_fld_5536 : MatrixLinearNs2088
  relation : ArtinGaloisNs24
  pair : Pair
  generate : Generate
  val_fld_222 : PolynomialRingsStruct138

structure ConvexMeasureNs20 : Prop where
  core_arithmetic_eq_lem_24118 : WittSubspaceNs56
  val_fld_4310 : WittSubspaceStruct264
  val_fld_5328 : MvpolyPolyStruct112
  matrix_linear_ne_of_mvpoly_poly_lem : FinrankSumStruct
  core_arithmetic_eq_lem_5498 : ArtinGaloisNs68
  normalForm : DyadicSignedPlaquetteExpansion
  val_fld_5428 : WittSubspaceStruct18
  matrix_linear_prop_of_ideal_matrix_lem : WittSubspaceDegreeNs
  val_fld_6004 : WittSubspaceStruct332
  extensions : IdealInjSurjStruct
  model : ArtinGaloisNs80
  schemes_curves_exists_lem_30 : CoreArithmeticNs2390
  matrix_linear_mem_of_val_lem_10 : IsSubmoduleExistsPred90
  val_fld_4366 : WittSubspaceStruct108
  core_arithmetic_eq_lem_23980 : MatrixLinearNs602
  val_fld_1982 : MatrixLinearNs132
  val_fld_6624 : WittSubspaceStruct294
  val_fld_3540 : FinPlaceStruct14
  val_fld_308 : WittSubspaceStruct316

def IsCoreArithmeticEqPred898 : Prop := CoeffStruct22 → IdealCoeffStruct

def IsMvpolyPolyEqZeroPred44 : Prop := CoeffStruct22 → IdealCoeffStruct → ComplexAnalyticNs2

def IsCoreArithmeticEqPred402 : Prop := IdealCoeffStruct → MatrixLinearNs1716

def IsMatrixLinearEqPred368 : Prop := IdealCoeffStruct → MatrixLinearNs1716 → CombinatoricsGraphNs704

def IsCoreArithmeticEqPred618 : Prop := MatrixLinearNs1716 → MatrixLinearNs2088

def IsCoreArithmeticEqPred2476 : Prop := MatrixLinearNs1716 → MatrixLinearNs2088 → ArtinGaloisNs24

def IsCoreArithmeticEqPred1942 : Prop := MatrixLinearNs1716 → ArtinGaloisNs24 → Pair → Generate

def IsCoreArithmeticEqPred996 : Prop := MatrixLinearNs1716 → ArtinGaloisNs24 → MvpolyPolyCoprimeStruct → PolynomialRingsStruct138

def IsCoreArithmeticEqPred708 : Prop := WittSubspaceNs56 → WittSubspaceStruct264

def IsCoreArithmeticEqPred2250 : Prop := WittSubspaceNs56 → WittSubspaceStruct264 → MvpolyPolyStruct112

def IsArtinGaloisEqPred1342 : Prop := WittSubspaceNs56 → FinrankSumStruct

def IsCoreArithmeticEqPred48 : Prop := WittSubspaceNs56 → WittSubspaceStruct264 → FinrankSumStruct → ArtinGaloisNs68

def IsWittSubspaceEqPred1564 : Prop := WittSubspaceNs56 → WittSubspaceStruct264 → DyadicSignedPlaquetteExpansion

def IsCoreArithmeticEqPred1178 : Prop := WittSubspaceNs56 → DyadicSignedPlaquetteExpansion → WittSubspaceStruct18

def IsCoreArithmeticEqPred1482 : Prop := WittSubspaceNs56 → WittSubspaceStruct264 → MvpolyPolyStruct112 → FinrankSumStruct → DyadicSignedPlaquetteExpansion → WittSubspaceDegreeNs

def IsCoreArithmeticEqPred780 : Prop := WittSubspaceNs56 → WittSubspaceStruct264 → MvpolyPolyStruct112 → ArtinGaloisNs68 → AbelianHeightsNs284 → WittSubspaceStruct332

def IsArtinGaloisEqPred904 : Prop := WittSubspaceNs56 → ArtinGaloisNs80

def IsCoreArithmeticEqPred628 : Prop := WittSubspaceNs56 → WittSubspaceStruct264 → WittSubspaceStruct18 → WittSubspaceDegreeNs → IdealInjSurjStruct → ArtinGaloisNs80 → CoreArithmeticNs2390

def IsArtinGaloisEqPred1094 : Prop := WittSubspaceNs56 → MatrixLinearNs1498

def IsMatrixLinearEqPred74 : Prop := WittSubspaceNs56 → WittSubspaceStruct264 → WittSubspaceStruct18 → IdealInjSurjStruct → ArtinGaloisNs80 → CoreArithmeticNs2390 → MatrixLinearNs1498 → IsSubmoduleExistsPred90

def IsCoreArithmeticEqPred1100 : Prop := WittSubspaceNs56 → WittSubspaceStruct108

def IsCoreArithmeticEqPred562 : Prop := WittSubspaceNs56 → MatrixLinearNs602

def IsCoreArithmeticEqPred2010 : Prop := WittSubspaceNs56 → MatrixLinearNs132

def IsCoreArithmeticEqPred1780 : Prop := WittSubspaceNs56 → MatrixLinearNs602 → MatrixLinearNs132 → WittSubspaceStruct294

def IsCoreArithmeticEqPred1872 : Prop := WittSubspaceNs56 → DyadicSignedPlaquetteExpansion → WittSubspaceStruct18 → ArtinGaloisNs80 → MatrixLinearNs132 → FinPlaceStruct14

def IsCoreArithmeticEqPred826 : Prop := WittSubspaceNs56 → WittSubspaceStruct316

structure WittSubspaceNs1034 : Prop where
  val_fld_1160 : CoeffStruct22
  val_fld_4804 : IsCoreArithmeticEqPred898
  root : IsMvpolyPolyEqZeroPred44
  val_fld_5560 : IsCoreArithmeticEqPred402
  move : IsMatrixLinearEqPred368
  val_fld_5536 : IsCoreArithmeticEqPred618
  relation : IsCoreArithmeticEqPred2476
  pair : Pair
  val_fld_5332 : MvpolyPolyCoprimeStruct
  generate : IsCoreArithmeticEqPred1942
  val_fld_222 : IsCoreArithmeticEqPred996
  val_fld_4310 : IsCoreArithmeticEqPred708
  val_fld_5328 : IsCoreArithmeticEqPred2250
  matrix_linear_ne_of_mvpoly_poly_lem : IsArtinGaloisEqPred1342
  core_arithmetic_eq_lem_5498 : IsCoreArithmeticEqPred48
  normalForm : IsWittSubspaceEqPred1564
  val_fld_5428 : IsCoreArithmeticEqPred1178
  matrix_linear_prop_of_ideal_matrix_lem : IsCoreArithmeticEqPred1482
  val_fld_32 : AbelianHeightsNs284
  val_fld_6004 : IsCoreArithmeticEqPred780
  extensions : IdealInjSurjStruct
  model : IsArtinGaloisEqPred904
  schemes_curves_exists_lem_30 : IsCoreArithmeticEqPred628
  matrix_linear_le_of_mvpoly_poly_lem_2 : IsArtinGaloisEqPred1094
  matrix_linear_mem_of_val_lem_10 : IsMatrixLinearEqPred74
  val_fld_4366 : IsCoreArithmeticEqPred1100
  core_arithmetic_eq_lem_23980 : IsCoreArithmeticEqPred562
  val_fld_1982 : IsCoreArithmeticEqPred2010
  val_fld_6624 : IsCoreArithmeticEqPred1780
  val_fld_3540 : IsCoreArithmeticEqPred1872
  val_fld_308 : IsCoreArithmeticEqPred826

theorem WittSubspaceNs1034.top (s : WittSubspaceNs1034) : ConvexMeasureNs20 := by
  have val_fld_1160 : CoeffStruct22 := s.val_fld_1160
  have val_fld_4804 : IdealCoeffStruct := s.val_fld_4804 val_fld_1160
  have root : ComplexAnalyticNs2 := s.root val_fld_1160 val_fld_4804
  have val_fld_5560 : MatrixLinearNs1716 := s.val_fld_5560 val_fld_4804
  have move : CombinatoricsGraphNs704 := s.move val_fld_4804 val_fld_5560
  have val_fld_5536 : MatrixLinearNs2088 := s.val_fld_5536 val_fld_5560
  have relation : ArtinGaloisNs24 := s.relation val_fld_5560 val_fld_5536
  have pair : Pair := s.pair
  have val_fld_5332 : MvpolyPolyCoprimeStruct := s.val_fld_5332
  have generate : Generate := s.generate val_fld_5560 relation pair
  have val_fld_222 : PolynomialRingsStruct138 := s.val_fld_222 val_fld_5560 relation val_fld_5332
  have core_arithmetic_eq_lem_24118 : WittSubspaceNs56 :=
    ⟨val_fld_1160, val_fld_4804, root, val_fld_5560, move, val_fld_5536, relation, pair, generate, val_fld_222⟩
  have val_fld_4310 : WittSubspaceStruct264 := s.val_fld_4310 core_arithmetic_eq_lem_24118
  have val_fld_5328 : MvpolyPolyStruct112 := s.val_fld_5328 core_arithmetic_eq_lem_24118 val_fld_4310
  have matrix_linear_ne_of_mvpoly_poly_lem : FinrankSumStruct := s.matrix_linear_ne_of_mvpoly_poly_lem core_arithmetic_eq_lem_24118
  have core_arithmetic_eq_lem_5498 : ArtinGaloisNs68 := s.core_arithmetic_eq_lem_5498 core_arithmetic_eq_lem_24118 val_fld_4310 matrix_linear_ne_of_mvpoly_poly_lem
  have normalForm : DyadicSignedPlaquetteExpansion := s.normalForm core_arithmetic_eq_lem_24118 val_fld_4310
  have val_fld_5428 : WittSubspaceStruct18 := s.val_fld_5428 core_arithmetic_eq_lem_24118 normalForm
  have matrix_linear_prop_of_ideal_matrix_lem : WittSubspaceDegreeNs := s.matrix_linear_prop_of_ideal_matrix_lem
    core_arithmetic_eq_lem_24118 val_fld_4310 val_fld_5328 matrix_linear_ne_of_mvpoly_poly_lem normalForm
  have val_fld_32 : AbelianHeightsNs284 := s.val_fld_32
  have val_fld_6004 : WittSubspaceStruct332 := s.val_fld_6004
    core_arithmetic_eq_lem_24118 val_fld_4310 val_fld_5328 core_arithmetic_eq_lem_5498 val_fld_32
  have extensions : IdealInjSurjStruct := s.extensions
  have model : ArtinGaloisNs80 := s.model core_arithmetic_eq_lem_24118
  have schemes_curves_exists_lem_30 : CoreArithmeticNs2390 := s.schemes_curves_exists_lem_30
    core_arithmetic_eq_lem_24118 val_fld_4310 val_fld_5428 matrix_linear_prop_of_ideal_matrix_lem extensions model
  have matrix_linear_le_of_mvpoly_poly_lem_2 : MatrixLinearNs1498 := s.matrix_linear_le_of_mvpoly_poly_lem_2 core_arithmetic_eq_lem_24118
  have matrix_linear_mem_of_val_lem_10 : IsSubmoduleExistsPred90 := s.matrix_linear_mem_of_val_lem_10
    core_arithmetic_eq_lem_24118 val_fld_4310 val_fld_5428 extensions model schemes_curves_exists_lem_30 matrix_linear_le_of_mvpoly_poly_lem_2
  have val_fld_4366 : WittSubspaceStruct108 := s.val_fld_4366 core_arithmetic_eq_lem_24118
  have core_arithmetic_eq_lem_23980 : MatrixLinearNs602 := s.core_arithmetic_eq_lem_23980 core_arithmetic_eq_lem_24118
  have val_fld_1982 : MatrixLinearNs132 := s.val_fld_1982 core_arithmetic_eq_lem_24118
  have val_fld_6624 : WittSubspaceStruct294 := s.val_fld_6624 core_arithmetic_eq_lem_24118 core_arithmetic_eq_lem_23980 val_fld_1982
  have val_fld_3540 : FinPlaceStruct14 := s.val_fld_3540
    core_arithmetic_eq_lem_24118 normalForm val_fld_5428 model val_fld_1982
  have val_fld_308 : WittSubspaceStruct316 := s.val_fld_308 core_arithmetic_eq_lem_24118
  have cells : ConvexMeasureNs20 :=
    ⟨core_arithmetic_eq_lem_24118, val_fld_4310, val_fld_5328, matrix_linear_ne_of_mvpoly_poly_lem, core_arithmetic_eq_lem_5498, normalForm, val_fld_5428, matrix_linear_prop_of_ideal_matrix_lem, val_fld_6004, extensions,
      model, schemes_curves_exists_lem_30, matrix_linear_mem_of_val_lem_10, val_fld_4366, core_arithmetic_eq_lem_23980, val_fld_1982, val_fld_6624, val_fld_3540, val_fld_308⟩
  exact cells

end Arithmetic2.MilnorWood.Genus.PolynomialRingsNs50
