module
public import Proofs.CoreArithmetic.CorollariesCoreArithmeticEqPart39
public import Proofs.CoreArithmetic.CorollariesCoreArithmeticEqPart38
public import Proofs.CoreArithmetic.CorollariesCoreArithmeticEqPart35
public import Proofs.CoreArithmetic.CorollariesCoreArithmeticEqPart21
public import Proofs.CoreArithmetic.CorollariesCoreArithmeticEqPart43
public import Proofs.CoreArithmetic.CorollariesCoreArithmeticEqPart31
public import Proofs.CoreArithmetic.CorollariesCoreArithmeticEqPart32
public import Proofs.CoreArithmetic.CorollariesCoreArithmeticEqPart49
public import Proofs.CoreArithmetic.CorollariesCoreArithmeticEqPart36
public import Proofs.CoreArithmetic.CorollariesCoreArithmeticLtPart9
public import Proofs.CoreArithmetic.CorollariesCoreArithmeticEqPart41
public import Proofs.CoreArithmetic.CorollariesCoreArithmeticEqPart26
public import Proofs.AbelianHeights.CorollariesAbelianHeights372Part2
public import Proofs.AbelianHeights.CorollariesAbelianHeightsLePart17
public import Proofs.WittSubspace.CorollariesWittSubspace34
public import Proofs.CoreArithmetic.CorollariesCoreArithmetic1996Part2
public import Proofs.CoreArithmetic.CorollariesCoreArithmetic246
public import Proofs.CoreArithmetic.CorollariesCoreArithmeticEqPart53
public import Proofs.CoreArithmetic.CorollariesCoeffLt58
public import Proofs.PolynomialRings.CorollariesPolynomialRingsEqPart2
public import Proofs.AbelianHeights.CorollariesAbelianHeights650Part2
public import Proofs.AbelianHeights.CorollariesAbelianHeightsMem
public import Proofs.AbelianHeights.CorollariesAbelianHeightsEqPart38
public import Proofs.CoreArithmetic.CorollariesCoreArithmetic2538
public import Proofs.AbelianHeights.CorollariesGaloisAbelianHeightsEq
public import Proofs.AbelianHeights.CorollariesFinrankLe274
public import Proofs.CoreArithmetic.CorollariesCoreArithmeticEqPart18
public import Proofs.AbelianHeights.CorollariesAbelianHeightsLtPart3
public import Proofs.MatrixLinear.CorollariesClassesMatrixLinearIff
public import Proofs.MatrixLinear.CorollariesMatrixLinearEqPart2
public import Proofs.CoreArithmetic.CorollariesMatrixCardZmod
public import Proofs.CoreArithmetic.CorollariesCoreArithmetic2548Part2
public import Proofs.PolynomialRings.CorollariesPolynomialRingsEq
public import Proofs.CoreArithmetic.CorollariesCoreArithmetic714
public import Proofs.ZetaLSeries.CorollariesZetaLseriesEq
public import Proofs.ComplexAnalytic.CorollariesComplexAnalyticEq
public import Proofs.AbelianHeights.CorollariesMatrixZmodPrimePart3
public import Proofs.AbelianHeights.CorollariesMatrixZmodPrimePart4

@[expose] public section

namespace Corollaries

theorem core_arithmetic_eq_lem_20694 : IsAbelianHeightsIffPred10 ∧ IsAnalyticOrderEqZeroPred ∧ IsNormAbsLePred6 ∧ IsAbelianHeightsEqPred250 ∧ IsAbelianHeightsExistsPred18 ∧ IsCardEqZeroPred4 :=
  core_arithmetic_prop_lem_458

theorem core_arithmetic_eq_lem_4080 : IsMvpolyPolySumExistsPred4 :=
  matrix_linear_eq_lem_8756 core_arithmetic_eq_lem_788

theorem core_arithmetic_prop_lem_1950 : IsPrimeZmodEqPred10 ∧ IsPrimeZmodEqPred4 ∧ IsPrimeZmodExistsPred2 ∧ IsPrimeZmodNeZeroPred2 ∧ IsPrimeZmodEqPred12 ∧
    IsPrimeZmodExistsPred22 ∧ IsPrimeZmodExistsPred10 :=
  core_arithmetic_prop_lem_714 core_arithmetic_eq_lem_4080 core_arithmetic_eq_lem_20694.1 core_arithmetic_eq_lem_20694.2.2.2.1

theorem core_arithmetic_eq_lem_10724 : ArtinGaloisHomogenizeNs :=
  matrix_linear_prop_lem_806 core_arithmetic_eq_lem_25800 core_arithmetic_prop_lem_1950.2.1 core_arithmetic_prop_lem_1950.2.2.1 core_arithmetic_prop_lem_1950.2.2.2.1
    core_arithmetic_prop_lem_1950.2.2.2.2.2.1 core_arithmetic_eq_lem_20694.2.2.2.1 core_arithmetic_prop_lem_1950.2.2.2.2.1 core_arithmetic_eq_lem_20694.1 core_arithmetic_eq_lem_20694.2.1
    core_arithmetic_eq_lem_1780

theorem core_arithmetic_eq_lem_4182 : IsPrimeZmodNeZeroPred4 :=
  core_arithmetic_prop_lem_1996 core_arithmetic_eq_lem_25800 core_arithmetic_eq_lem_20694.1 core_arithmetic_eq_lem_20694.2.1 core_arithmetic_eq_lem_20694.2.2.2.2.2
    core_arithmetic_eq_lem_14404 core_arithmetic_eq_lem_24788 sum_mem_lem_824
    core_arithmetic_eq_lem_23852 core_arithmetic_eq_lem_20694.2.2.1

theorem core_arithmetic_eq_lem_18008 : SchemesCurvesNs854 := fun p _ t hp ht => by
  obtain ⟨N₀, m₀, c, F, h⟩ := core_arithmetic_eq_lem_10724 p t hp ht
  exact core_arithmetic_eq_lem_4182 p t N₀ m₀ c F hp ht h

theorem core_arithmetic_eq_lem_6788 : IsSurjIffPred2 :=
  core_arithmetic_eq_lem_22554 deriv_eq_lem_500

theorem core_arithmetic_eq_lem_19910 : WittSubspaceFactorsNs :=
  abelian_heights_prop_lem_650 zeta_lseries_eq_lem_36 core_arithmetic_eq_lem_6788 core_arithmetic_eq_lem_3544
    deriv_eq_lem_500 (core_arithmetic_prop_lem_2548 core_arithmetic_eq_lem_6788 core_arithmetic_eq_lem_3544)
    core_arithmetic_eq_lem_20694.2.2.2.2.1 core_arithmetic_eq_lem_4080 core_arithmetic_prop_lem_1950.2.1 core_arithmetic_prop_lem_1950.2.2.1
    core_arithmetic_prop_lem_1950.2.2.2.2.2.1 core_arithmetic_eq_lem_20694.1 core_arithmetic_eq_lem_20694.2.2.2.1 core_arithmetic_eq_lem_19700

theorem core_arithmetic_eq_lem_5480 : IsMvpolyPolyPrimeExistsPred6 :=
  polynomial_rings_prop_lem_1724 core_arithmetic_prop_lem_1950.2.1 core_arithmetic_prop_lem_1950.2.2.1 core_arithmetic_prop_lem_1950.2.2.2.1

theorem core_arithmetic_eq_lem_22968 : FinrankPrimeStruct22 :=
  core_arithmetic_prop_lem_2538 core_arithmetic_eq_lem_12826 core_arithmetic_eq_lem_20694.2.2.2.1 zeta_lseries_eq_lem_36
    deriv_eq_lem_500 (finrank_le_lem_274 core_arithmetic_eq_lem_3544)

theorem core_arithmetic_eq_lem_2560 : AbelianHeightsStruct36 :=
  abelian_heights_prop_lem_654 zeta_lseries_eq_lem_36 deriv_eq_lem_500

theorem core_arithmetic_eq_lem_7366 : PrimeStruct60 :=
  abelian_heights_prop_lem_326 core_arithmetic_eq_lem_19910 abelian_heights_lt_lem_70 core_arithmetic_eq_lem_7668
    core_arithmetic_eq_lem_3544 core_arithmetic_prop_lem_1950.2.1 core_arithmetic_prop_lem_1950.2.2.1 core_arithmetic_prop_lem_1950.2.2.2.1
    core_arithmetic_prop_lem_1950.2.2.2.2.1 core_arithmetic_prop_lem_1950.2.2.2.2.2.1 core_arithmetic_eq_lem_4080 matrix_card_zmod_eq_lem
    core_arithmetic_eq_lem_20694.1 core_arithmetic_eq_lem_20694.2.1 core_arithmetic_eq_lem_20694.2.2.2.1 core_arithmetic_prop_lem_1950.2.2.2.2.2.2 polynomial_rings_eq_lem_6336
    core_arithmetic_eq_lem_788 core_arithmetic_eq_lem_25612 core_arithmetic_eq_lem_19700
    core_arithmetic_eq_lem_11260 core_arithmetic_eq_lem_14680 core_arithmetic_eq_lem_18008

theorem core_arithmetic_eq_lem_19384 : PrimeStruct100 :=
  abelian_heights_prop_lem_248 core_arithmetic_eq_lem_19910 abelian_heights_lt_lem_70 core_arithmetic_prop_lem_1950.2.1
    core_arithmetic_prop_lem_1950.2.2.1 core_arithmetic_prop_lem_1950.2.2.2.1 core_arithmetic_prop_lem_1950.2.2.2.2.1 core_arithmetic_prop_lem_1950.2.2.2.2.2.1
    core_arithmetic_eq_lem_4080 matrix_card_zmod_eq_lem core_arithmetic_eq_lem_20694.1 core_arithmetic_eq_lem_20694.2.1 core_arithmetic_eq_lem_20694.2.2.2.1
    core_arithmetic_prop_lem_1950.2.2.2.2.2.2 polynomial_rings_eq_lem_6336 core_arithmetic_eq_lem_788
    core_arithmetic_eq_lem_25612 core_arithmetic_eq_lem_19700 core_arithmetic_eq_lem_11260
    core_arithmetic_eq_lem_14680 core_arithmetic_eq_lem_18008

end Corollaries
