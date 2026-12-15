import Proofs.WittSubspace.FixedDegreeDefsIndexPart2
import Proofs.CoreArithmetic.WittSubspaceNs488Height2
import Proofs.CoreArithmetic.RelativeFormCoreArithmetic1598Part2
import Proofs.CoreArithmetic.RelativeFormCoreArithmeticStruct30Part2
import Proofs.AbelianHeights.RelativeFormBij22Part2
import Proofs.WittSubspace.CoreArithmeticNs2976CoreArithmeticEq
import Proofs.CombinatoricsGraph.RelativeFormWittSubspaceMvpoly
import Proofs.AbelianHeights.RelativeFormMvpolyPolyMatrix
import Proofs.WittSubspace.RelativeFormIdealIffFinPart3
import Proofs.CombinatoricsGraph.RelativeFormCoreArithmetic3798
import Proofs.MatrixLinear.RelativeFormMatrixLinear1324Part2
import Proofs.CoreArithmetic.RelativeFormCoreArithmeticLePart5
import Proofs.AbelianHeights.RelativeFormMvpolyPolySuppPart2
import Proofs.PolynomialRings.RelativeFormMatrixLinearEqPart3

namespace Arithmetic2.FixedDegree
open Arithmetic2.V Arithmetic2.V.WittSubspaceNs66 Arithmetic2.V.EffectiveForm Arithmetic2.Variants Arithmetic2.Variants.PolynomialRingsNs2322 Arithmetic2.AllDegreesForm
  Arithmetic2.AllDegreesForm.WittSubspaceNs612
open Arithmetic2.RelativeForm

structure WittSubspaceNs1034 : Prop where
  generic : WittSubspaceUniversalNs4
  algebra : WittSubspaceNs130
  wide : IsWittSubspaceEqPred760
  IsConvexMeasureLePred18 : IsWittSubspaceEqPred1314
  input : WittSubspaceNs816
  chain : IsWittSubspaceEqPred814
  prime_eq_lem_28 : IsWittSubspaceEqPred710
  mvpolyPolyDef_1212 : CoreArithmeticNs160
  linear : WittSubspaceMainNs6
  inverse : MvpolyPolyMatrixStruct54
  measurableDef_6 : MvpolyPolyCardStruct46
  mvpolyPolyDef_1390 : IsWittSubspaceEqPred1000
  normal : IsWittSubspaceEqPred686
  artin_galois_eq_lem_7100 : IsWittSubspaceEqPred1500
  IsPolynomialRingsLePred192 : IsWittPrimeCoeffNeZeroPred12
  core_arithmetic_prop_lem_1624 : WittSubspaceNs1142
  tac_step_30 : IsWittSubspaceEqPred206
  plain : IsWittSubspaceEqPred472
  kinds : WittSubspaceNs880
  val_fld_5052 : IsWittSubspaceEqPred1572
  decomposition : ArtinGaloisNs58
  sum_exists_of_abs_lem : WittSubspaceSignNs
  small : WittSubspaceSpanNs
  step : MatrixLinearNs1966
  core_arithmetic_eq_lem_18102 : AbelianHeightsNs386

theorem core_arithmetic_eq_lem_20438 (s : WittSubspaceNs1034) : SumStruct132 := by
  have leaf : ∀ {P}, MatrixLinearNs1300 P → P (artinGaloisDef_40 0 1) := fun h => h 0 _ _ (core_arithmetic_eq_lem_17012 (i := 0) core_arithmetic_eq_lem_16344)
  have clear := WittSubspaceNs48.witt_subspace_eq_lem_3210 core_arithmetic_eq_lem_17390
  have span := CombinatoricsGraphNs30.abs_eq_lem_1488
  have den := CoreArithmeticNs3150.witt_subspace_eq_lem_880 core_arithmetic_eq_lem_23668
  have lin := s.linear s.mvpolyPolyDef_1212
  exact s.small core_arithmetic_eq_lem_16780 core_arithmetic_eq_lem_16344 span (s.prime_eq_lem_28 IsPrimeSpectrumIdealNormIdealExistsPred18 core_arithmetic_eq_lem_9532)
    (s.tac_step_30 span lin (s.mvpolyPolyDef_1390 span lin s.measurableDef_6) (s.normal span s.mvpolyPolyDef_1212 lin s.inverse)
      (s.artin_galois_eq_lem_7100 span s.mvpolyPolyDef_1212 lin) s.IsPolynomialRingsLePred192 _ (s.core_arithmetic_prop_lem_1624 span core_arithmetic_eq_lem_16344 fun a =>
        witt_subspace_exists_lem_26 clear PolynomialRingsNs1992.elim a _ _ (core_arithmetic_eq_lem_17012 (i := 0) core_arithmetic_eq_lem_16344)))
    (s.plain combinatorics_graph_eq_lem_6106)
    (s.sum_exists_of_abs_lem core_arithmetic_eq_lem_16344 combinatorics_graph_eq_lem_6106 den (leaf CombinatoricsGraphNs718.combinatorics_graph_eq_lem_1580) One.polynomial_rings_eq_lem_1288
      (s.kinds (witt_subspace_le_lem_254 matrix_linear_eq_lem_11342) (witt_subspace_eq_lem_3042 core_arithmetic_eq_lem_23668))
          (s.val_fld_5052 den) s.decomposition)
    (s.chain core_arithmetic_eq_lem_16780 core_arithmetic_eq_lem_16344 den combinatorics_graph_eq_lem_6106 (leaf core_arithmetic_eq_lem_5460.2.2)
        (leaf CombinatoricsGraphNs718.polynomial_rings_eq_lem_5378)
      (leaf CombinatoricsGraphNs718.combinatorics_graph_eq_lem_1580) (s.input span clear)
      (s.IsConvexMeasureLePred18 core_arithmetic_eq_lem_16780 core_arithmetic_eq_lem_16344 (witt_subspace_ne_zero_lem_22 matrix_linear_eq_lem_11342)
          (leaf CombinatoricsGraphNs718.PolynomialRingsNs704)
        (s.wide core_arithmetic_eq_lem_16780 core_arithmetic_eq_lem_16344 (leaf (core_arithmetic_eq_lem_332 core_arithmetic_eq_lem_10332)))
        (s.algebra core_arithmetic_eq_lem_17390 span (s.generic span))))

theorem core_arithmetic_eq_lem_4950 (s : WittSubspaceNs1034) : AbcRelativeFixedDegree :=
  have fibre := CoreArithmeticNs1128.core_arithmetic_prop_lem_224 core_arithmetic_eq_lem_16344
  s.core_arithmetic_eq_lem_18102 core_arithmetic_eq_lem_16780 core_arithmetic_eq_lem_16344 (abelian_heights_eq_lem_1068 PolynomialRingsNs70.core_arithmetic_prop_lem_2)
    (fun d => abelian_heights_eq_lem_380 d _ _ (core_arithmetic_eq_lem_17012 (i := 2) core_arithmetic_eq_lem_16344) (core_arithmetic_eq_lem_11902 fibre d fibre.root 1)
      (core_arithmetic_eq_lem_9884 fibre d 0))
    combinatorics_graph_eq_lem_2064 (s.step core_arithmetic_eq_lem_16780 core_arithmetic_eq_lem_16344 cardDef_86
      (fun d => polynomial_rings_le_lem_1664 polynomial_rings_exists_lem_460 d _ _ (core_arithmetic_eq_lem_17012 (i := 2) core_arithmetic_eq_lem_16344)
          (core_arithmetic_eq_lem_11902 fibre d fibre.height 1)
        (core_arithmetic_eq_lem_9884 fibre d 0))
      matrix_linear_eq_lem_10878 combinatorics_graph_eq_lem_2064
      (witt_subspace_prop_lem_626 ⟨core_arithmetic_eq_lem_22948, combinatorics_graph_eq_lem_3344, polynomial_rings_eq_lem_2130, matrix_linear_eq_lem_13198, witt_subspace_eq_lem_36,
          ideal_lt_lem_6, witt_subspace_ne_zero_lem_284,
        CoreArithmeticNs2976.core_arithmetic_eq_lem_5542, CoreArithmeticNs2976.witt_subspace_prop_lem_782, polynomial_rings_eq_lem_986⟩) (core_arithmetic_eq_lem_20438 s))

end Arithmetic2.FixedDegree
