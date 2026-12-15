module
public import Proofs.CoreArithmetic.WittSubspaceNs32SumMem1192
public import Proofs.CoreArithmetic.WittSubspaceNs32LogLt22
public import Proofs.MatrixLinear.WittSubspaceNs32MatrixLinearMem
public import Proofs.CoreArithmetic.WittSubspaceNs32CoreArithmeticLt
public import Proofs.WittSubspace.WittSubspaceNs32CoeffEqWitt
public import Proofs.CombinatoricsGraph.WittSubspaceNs32CombinatoricsGraphEq
public import Proofs.CoreArithmetic.WittSubspaceNs32AbsMem344
public import Proofs.WittSubspace.WittSubspaceNs32InfPlaceLog
public import Proofs.PolynomialRings.WittSubspaceNs32PrimeEq102
public import Proofs.MatrixLinear.WittSubspaceNs32CoeffIff70
public import Proofs.MatrixLinear.WittSubspaceNs32PolynomialRingsEq
public import Proofs.WittSubspace.WittSubspaceNs32PrimeEq102
public import Proofs.WittSubspace.WittSubspaceNs32CoeffExists84
public import Proofs.CoreArithmetic.WittSubspaceNs32CoreArithmeticDvd
public import Proofs.CombinatoricsGraph.WittSubspaceNs32CombinatoricsGraphMem
public import Proofs.MatrixLinear.WittSubspaceNs32CoeffIff70Part2
public import Proofs.CombinatoricsGraph.WittSubspaceNs32CombinatoricsGraphExists
public import Proofs.CoreArithmetic.WittSubspaceNs32CoreArithmeticEq
public import Proofs.CoreArithmetic.WittSubspaceNs32CoreArithmeticNePart2
public import Proofs.CoreArithmetic.WittSubspaceNs32CoreArithmeticEqPart2
public import Proofs.WittSubspace.WittSubspaceNs32IdealNormIdeal
public import Proofs.CoreArithmetic.WittSubspaceNs32WittSubspaceEqPart2
public import Proofs.CoreArithmetic.WittSubspaceNs32CoreArithmeticNe
public import Proofs.WittSubspace.WittSubspaceNs32Mono12

@[expose] public section

namespace Arithmetic2.CurveReduction.WittSubspaceNs32

open Polynomial

theorem witt_subspace_eq_of_prime_lem_142 : IsPrimeEqPred126 := sum_mem_lem_1192

theorem core_arithmetic_eq_lem_5354 : IsPrimeEqPred8 := polynomial_rings_eq_lem_4978 witt_subspace_eq_of_prime_lem_142

theorem core_arithmetic_eq_lem_960 : IsWittPrimeCoeffEqPred2 := coeff_eq_lem_586 witt_subspace_eq_of_prime_lem_142

theorem core_arithmetic_eq_lem_25668 : IsWittPrimeCoeffNeZeroPred := coeff_exists_lem_84 core_arithmetic_eq_lem_5354 core_arithmetic_eq_lem_960

theorem core_arithmetic_eq_lem_10714 : IsWittPrimeCoeffNeZeroPred8 := coeff_eq_lem_782 core_arithmetic_eq_lem_960

theorem core_arithmetic_eq_lem_14758 : SumProdStruct8 := matrix_linear_eq_lem_4558

theorem core_arithmetic_eq_lem_19564 : MonoStruct := coeff_abs_eq_lem_4

theorem core_arithmetic_eq_lem_12264 : NatDegStruct16 := matrix_linear_eq_lem_10176 core_arithmetic_eq_lem_14758

theorem core_arithmetic_eq_lem_13810 : CardProdStruct := combinatorics_graph_eq_lem_5842 core_arithmetic_eq_lem_19564 core_arithmetic_eq_lem_12264

theorem core_arithmetic_eq_lem_16302 : IsPrimeExistsPred56 :=
  core_arithmetic_le_lem_6368 core_arithmetic_eq_lem_14758 core_arithmetic_eq_lem_19564 core_arithmetic_eq_lem_12264

theorem core_arithmetic_eq_lem_23464 : SumStruct16 := abs_sum_lt_lem_2

theorem core_arithmetic_eq_lem_518 : IsWittSubspaceMemPred := abs_mem_lem_344 core_arithmetic_eq_lem_12264

theorem core_arithmetic_eq_lem_14454 : InjCardStruct := combinatorics_graph_eq_lem_3084

theorem core_arithmetic_eq_lem_1920 : InjStruct18 := combinatorics_graph_eq_lem_1686

theorem core_arithmetic_eq_lem_2458 : InjStruct8 := core_arithmetic_eq_lem_20448

theorem core_arithmetic_eq_lem_13652 : InfPlaceFinPlaceFinrankStruct6 := witt_subspace_ne_zero_lem_168

theorem core_arithmetic_eq_lem_13886 : IsLogAbsExistsPred6 := log_lt_lem_22

theorem core_arithmetic_eq_lem_22736 : IsWittSubspaceEqPred432 := core_arithmetic_eq_lem_10942

theorem core_arithmetic_eq_lem_24634 : InjStruct48 := by
  intro ι _ _ L _ v a ha hna i
  refine core_arithmetic_eq_lem_1920 ι L v a 1 1 ha le_rfl ((core_arithmetic_eq_lem_14454 ι L v a ha).2 hna) (fun x y h => ?_) i
  rw [one_mul] at h ⊢
  exact (hna x y).trans (max_le le_rfl h)

theorem card_le_lem_24 : InjCardStruct4 := by
  intro ι _ _ L _ v a ha i
  refine core_arithmetic_eq_lem_1920 ι L v a (Fintype.card ι) (Fintype.card ι + 1) ha (by linarith)
    (core_arithmetic_eq_lem_14454 ι L v a ha).1 (fun x y h => ?_) i
  calc v (x + y) ≤ v x + v y := v.add_le x y
    _ ≤ (Fintype.card ι + 1) * v x := by linarith

theorem core_arithmetic_eq_lem_2168 : InfPlaceFinPlaceLogHeightStruct8 := witt_subspace_lt_lem_180

theorem core_arithmetic_eq_lem_17456 : WittSubspaceStruct150 := core_arithmetic_eq_lem_23398

theorem core_arithmetic_eq_lem_13168 : WittSubspaceStruct208 := abs_ne_zero_lem_40 core_arithmetic_eq_lem_17456

theorem core_arithmetic_eq_lem_24158 : WittSubspaceStruct138 := core_arithmetic_ne_zero_lem_116 core_arithmetic_eq_lem_13168

theorem core_arithmetic_eq_lem_16324 : SumStruct128 := core_arithmetic_ne_zero_lem_426

theorem core_arithmetic_eq_lem_16734 : IsWittPrimeInjEqPred :=
  prime_eq_lem_272 core_arithmetic_eq_lem_5354 core_arithmetic_eq_lem_960 core_arithmetic_eq_lem_25668 core_arithmetic_eq_lem_14758 core_arithmetic_eq_lem_19564
    core_arithmetic_eq_lem_12264 core_arithmetic_eq_lem_13810 core_arithmetic_eq_lem_16302 core_arithmetic_eq_lem_518 core_arithmetic_eq_lem_24158
    core_arithmetic_eq_lem_16324 core_arithmetic_eq_lem_2458

def CoreArithmeticNs1146.witt_subspace_eq_of_mvpoly_poly_lem {k A : Type} [CommRing k] [CommRing A] [Algebra k A]
    (F : CoreArithmeticNs1146 k A) : CoreArithmeticNs1146 k A[X] where
  level := submoduleDef_124 F
  mono := (core_arithmetic_eq_lem_19564 k A F).1
  one_mem := (core_arithmetic_eq_lem_19564 k A F).2.1
  mul_mem {m n a b} ha hb := (core_arithmetic_eq_lem_19564 k A F).2.2 m n a b ha hb

end Arithmetic2.CurveReduction.WittSubspaceNs32
