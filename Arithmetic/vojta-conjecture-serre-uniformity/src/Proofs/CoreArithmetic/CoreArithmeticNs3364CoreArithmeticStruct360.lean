import Proofs.CoreArithmetic.CoreArithmeticNs3364CoreArithmeticEqPart2
import Proofs.ConvexMeasure.EConvexMeasureStruct124
import Proofs.CoreArithmetic.ECoreArithmeticLePart3
import Proofs.CoreArithmetic.CoreArithmeticNs42ExpSumEq
import Proofs.WittSubspace.CoreArithmeticNs216ExpInjAbs
import Proofs.CoreArithmetic.CoreArithmeticNs908CoreArithmeticEqPart3
import Proofs.CoreArithmetic.CoreArithmeticNs48DisjointStruct8
import Proofs.CoreArithmetic.PolynomialRingsNs34DiffDerivEq
import Proofs.CoreArithmetic.CoreArithmeticNs2322CoreArithmeticLePart2

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.E.CoreArithmeticNs3364
open PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666 Arithmetic2.E.CoreArithmeticNs42 Arithmetic2.E.PolynomialRingsNs34
open Arithmetic2.G (WittSubspaceNs122 MatrixLinearNs1586)

structure CoreArithmeticStruct360 : Prop where
  var : IsConvexMeasureEqPred252
  coprimeDef_2 : IsCoreArithmeticEqPred1778
  rep : CoreArithmeticNs42.IsCoreArithmeticEqPred1736
  core_arithmetic_eq_lem_19302 : CoreArithmeticNs42.IsCoreArithmeticEqPred426
  fib : CoreArithmeticNs216.IsWittSubspaceEqPred1234
  core_arithmetic_eq_lem_15508 : CoreArithmeticNs216.IsWittSubspaceEqPred868
  steps : CoreArithmeticNs908.IsCoreArithmeticEqPred250
  MatrixLinearNs2798 : CoreArithmeticNs48.IsCoreArithmeticEqPred2432
  exact : PolynomialRingsNs34.CoreArithmeticNs96
  IsCombinatoricsGraphIffPred16 : CoreArithmeticNs2322.IsCoreArithmeticLePred392

def IsCardLePred26 : Prop := ∀ (n b C Q : ℕ) (c₀ J t : ℝ), ContainsSpecialLinear n b C c₀ J t → 100 ≤ Q → n ≤ Q → (Q : ℝ) ^ 200 ≤ t →
  (∀ z ∈ coreArithmeticDef_1970 J t Q, t ^ 2 ≤ z ∧ z ≤ 2 * J) ∧ 100 * (n : ℝ) * (coreArithmeticDef_1970 J t Q).card ≤ t ^ 3
def IsLogLePred4 : Prop := ∀ (n m : ℕ) (J : ℝ), n ≤ m → (auxiliaryConstant m : ℝ) ≤ J →
  (ConvexMeasureNs1716 2000 n : ℝ) ≤ J ∧ ((100 * m ^ 3 : ℕ) : ℝ) ^ 200 ≤ Real.log J ∧ (100 * m ^ 3) ^ 12 ≤ auxiliaryConstant m

def IsCoreArithmeticEqPred2724 : Prop := CoreArithmeticStruct360 → IsExpLePred20
def IsCoreArithmeticEqPred2964 : Prop := CoreArithmeticStruct360 → IsExpLePred20 → IsCoreArithmeticEqPred1612
def IsCoreArithmeticEqPred1494 : Prop := CoreArithmeticStruct360 → IsExpLePred20 → IsCoreArithmeticEqPred1612 → IsCoreArithmeticEqPred662
def IsCoreArithmeticEqPred1946 : Prop := CoreArithmeticStruct360 → IsExpLePred20 → IsCoreArithmeticEqPred1612 → IsCoreArithmeticEqPred610
def IsCoreArithmeticEqPred2014 : Prop := CoreArithmeticStruct360 → IsExpLePred20 → IsCoreArithmeticEqPred1612 → IsCoreArithmeticEqPred746
def IsCoreArithmeticEqPred2862 : Prop := CoreArithmeticStruct360 → CoreArithmeticNs1654
def IsCoreArithmeticEqPred1962 : Prop := CoreArithmeticStruct360 → CoreArithmeticNs1654 → WittSubspaceNs928
def IsCoreArithmeticEqPred1006 : Prop := CoreArithmeticStruct360 → IsCardLePred58
def IsCoreArithmeticEqPred2602 : Prop := CoreArithmeticStruct360 → CoreArithmeticNs1654 → IsAbsEqZeroPred4
def IsCoreArithmeticEqPred158 : Prop := CoreArithmeticStruct360 → IsExpCardAbsExistsPred2
def IsCoreArithmeticEqPred1822 : Prop := CoreArithmeticStruct360 → IsCoreArithmeticIffPred62
def IsCoreArithmeticEqPred144 : Prop := CoreArithmeticStruct360 → IsCoreArithmeticIffPred62 → IsCoreArithmeticIffPred46
def IsCoreArithmeticEqPred218 : Prop := CoreArithmeticStruct360 → IsPrimeLePred4
def IsCoreArithmeticEqPred2618 : Prop := CoreArithmeticStruct360 → WittSubspaceNs928 → IsCardLePred58 → IsAbsEqZeroPred4 → CoreArithmeticNs2080
def IsCoreArithmeticEqPred1882 : Prop := CoreArithmeticStruct360 → IsLogPrimeEqZeroPred
def IsCoreArithmeticEqPred2396 : Prop := CoreArithmeticStruct360 → IsLogPrimeEqZeroPred2
def IsCoreArithmeticEqPred424 : Prop := CoreArithmeticStruct360 → IsCoreArithmeticEqPred2832
def IsCoreArithmeticEqPred2952 : Prop := CoreArithmeticStruct360 → IsCoreArithmeticEqPred2832 → CoreArithmeticNs600
def IsCoreArithmeticEqPred2186 : Prop := CoreArithmeticStruct360 → IsCoreArithmeticEqPred2832 → IsCoreArithmeticEqPred3006
def IsCoreArithmeticEqPred1168 : Prop := CoreArithmeticStruct360 → IsCoreArithmeticEqPred2832 → IsCoreArithmeticEqPred3006 → IsCoreArithmeticExistsPred104
def IsCoreArithmeticEqPred106 : Prop := CoreArithmeticStruct360 → IsCoreArithmeticEqPred2832 → WittSubspaceNs928 → IsCoreArithmeticEqPred2534
def IsCoreArithmeticEqPred794 : Prop := CoreArithmeticStruct360 → IsCoreArithmeticEqPred2832 → CoreArithmeticNs1654 → CoreArithmeticNs2080 → CombinatoricsGraphNs148
def IsCoreArithmeticEqPred2974 : Prop := CoreArithmeticStruct360 → IsCoreArithmeticEqPred2832 → IsPrimeLePred4 → CoreArithmeticNs376
def IsCoreArithmeticEqPred2220 : Prop := CoreArithmeticStruct360 → IsCoreArithmeticEqPred2832 → IsCoreArithmeticEqPred3006 → WittSubspaceNs928 → IsCardLePred58 → IsAbsEqZeroPred4 → IsPrimeLePred4 → CoreArithmeticNs376 → CoreArithmeticNs3910
def IsCoreArithmeticEqPred1062 : Prop := CoreArithmeticStruct360 → IsCoreArithmeticEqPred2832 → CoreArithmeticNs600 → IsCardLePred58 → ConvexMeasureNs1380
def IsCoreArithmeticEqPred1744 : Prop := CoreArithmeticStruct360 → CoreArithmeticNs3910 → CoreArithmeticNs3960
def IsCoreArithmeticEqPred638 : Prop := CoreArithmeticStruct360 → CoreArithmeticNs1654 → CoreArithmeticNs3910 → ConvexMeasureNs1380 → CoreArithmeticNs3960 → CoreArithmeticNs2804
def IsCoreArithmeticEqPred1518 : Prop := CoreArithmeticStruct360 → IsCoreArithmeticEqPred2832 → IsCoreArithmeticEqPred3006 → IsCoreArithmeticExistsPred104 → WittSubspaceNs928 → IsCardLePred58 → IsAbsEqZeroPred4 → IsPrimeEqPred66
def IsCoreArithmeticEqPred36 : Prop := CoreArithmeticStruct360 → IsCoreArithmeticEqPred2832 → CoreArithmeticNs600 → IsExpCardAbsExistsPred2 → CoreArithmeticNs3910 → IsPrimeEqPred110
def IsCoreArithmeticEqPred760 : Prop := CoreArithmeticStruct360 → IsCoreArithmeticEqPred2832 → IsCoreArithmeticEqPred3006 → WittSubspaceNs928 → IsCardLePred58 → IsAbsEqZeroPred4 → IsPrimeEqZeroPred4
def IsCoreArithmeticEqPred1728 : Prop := CoreArithmeticStruct360 → IsCoreArithmeticEqPred2832 → WittSubspaceNs928 → IsCardLePred58 → IsAbsEqZeroPred4 → IsCoreArithmeticIffPred62 → IsLogPrimeEqZeroPred6
def IsCoreArithmeticEqPred154 : Prop := CoreArithmeticStruct360 → IsCoreArithmeticEqPred2832 → CoreArithmeticNs600 → IsExpCardAbsExistsPred2 → IsLogPrimeExistsPred4
def IsCoreArithmeticEqPred2048 : Prop := CoreArithmeticStruct360 → IsCoreArithmeticEqPred1248
def IsCoreArithmeticEqPred2466 : Prop := CoreArithmeticStruct360 → WittSubspaceNs246
def IsCoreArithmeticEqPred978 : Prop := CoreArithmeticStruct360 → WittSubspaceNs246 → IsCoreArithmeticEqPred2492
def IsCoreArithmeticEqPred682 : Prop := CoreArithmeticStruct360 → IsCoreArithmeticEqPred2832 → IsCoreArithmeticEqPred3006 → CoreArithmeticNs1654 → WittSubspaceNs928 → IsCardLePred58 → IsAbsEqZeroPred4 → IsCoreArithmeticLePred252
def IsCoreArithmeticEqPred420 : Prop := CoreArithmeticStruct360 → CoreArithmeticNs1654 → WittSubspaceNs928 → IsCoreArithmeticExistsPred324
def IsCoreArithmeticEqPred2138 : Prop := CoreArithmeticStruct360 → IsCoreArithmeticEqPred2832 → IsCoreArithmeticEqPred3006 → WittSubspaceNs928 → IsCardLePred58 → IsAbsEqZeroPred4 → CoreArithmeticNs1654 → IsCoreArithmeticExistsPred324 → IsCoreArithmeticEqPred652
def IsCoreArithmeticEqPred1146 : Prop := CoreArithmeticStruct360 → IsCoreArithmeticEqPred3006 → CoreArithmeticNs1654 → WittSubspaceNs246 → IsAbsLePred196
def IsCoreArithmeticEqPred1880 : Prop := CoreArithmeticStruct360 → IsCoreArithmeticLePred462
def IsCoreArithmeticEqPred2956 : Prop := CoreArithmeticStruct360 → IsCoreArithmeticEqPred2832 → IsCardLePred58 → IsCoreArithmeticLePred462 → CoreArithmeticNs3946
def IsCoreArithmeticEqPred2378 : Prop := CoreArithmeticStruct360 → WittSubspaceNs928 → IsCoreArithmeticIffPred46 → IsAbsLePred196 → IsCoreArithmeticLePred462 → IsCoreArithmeticLePred316
def IsCoreArithmeticEqPred934 : Prop := CoreArithmeticStruct360 → IsCoreArithmeticEqPred2492 → CoreArithmeticNs3946 → IsCoreArithmeticLePred316 → CoreArithmeticNs2574
def IsCoreArithmeticEqPred1038 : Prop := CoreArithmeticStruct360 → CoreArithmeticNs1654 → WittSubspaceNs928 → CoreArithmeticNs2574 → IsLogPrimeEqZeroPred → IsCoreArithmeticEqZeroPred16
def IsCoreArithmeticEqPred1662 : Prop := CoreArithmeticStruct360 → IsCoreArithmeticEqPred2832 → WittSubspaceNs928 → IsCardLePred58 → IsAbsEqZeroPred4 → IsCoreArithmeticExistsPred8
def IsCoreArithmeticEqPred1868 : Prop := CoreArithmeticStruct360 → CoreArithmeticNs1654 → IsCoreArithmeticEqPred1248 → CoreArithmeticNs2574 → CoreArithmeticNs964
def IsCoreArithmeticEqPred694 : Prop := CoreArithmeticStruct360 → CoreArithmeticNs3946 → IsCoreArithmeticLePred316 → IsCoreArithmeticEqPred2654
def IsCoreArithmeticEqPred2506 : Prop := CoreArithmeticStruct360 → IsCoreArithmeticEqPred2832 → IsCoreArithmeticEqPred3006 → CoreArithmeticNs1654 → WittSubspaceNs928 → IsCoreArithmeticIffPred46 → IsCoreArithmeticLePred252 → IsAbsLePred196 → CoreArithmeticNs3946 → IsCoreArithmeticLePred316 → CoreArithmeticNs122
def IsCoreArithmeticEqPred1858 : Prop := CoreArithmeticStruct360 → IsCoreArithmeticEqPred2832 → WittSubspaceNs928 → IsCoreArithmeticIffPred46 → IsCardLePred58 → IsAbsEqZeroPred4 → IsLogPrimeEqZeroPred2 → CoreArithmeticNs2574 → IsCoreArithmeticEqZeroPred16 → IsCoreArithmeticExistsPred8 → Liouville
def ArtinGaloisNs2312 : Prop := CoreArithmeticStruct360 → IsCoreArithmeticEqPred2832 → IsCardLePred58 → CoreArithmeticNs3946 → IsCoreArithmeticLePred316 → MatrixLinearNs112
def IsCoreArithmeticEqPred1646 : Prop := CoreArithmeticStruct360 → CoreArithmeticNs2742
def IsCoreArithmeticEqPred166 : Prop := CoreArithmeticStruct360 → CoreArithmeticNs648
def IsCoreArithmeticEqPred528 : Prop := CoreArithmeticStruct360 → CoreArithmeticNs2742 → CoreArithmeticNs648 → CoreArithmeticLawsNs6
def IsCoreArithmeticEqPred100 : Prop := CoreArithmeticStruct360 → CoreArithmeticNs2742 → CoreArithmeticNs648 → WittSubspaceNs246 → IsExpAbsExistsPred8 → IsCoreArithmeticEqPred652 → CoreArithmeticNs964 → IsCoreArithmeticEqPred2654 → CoreArithmeticNs122 → Liouville → MatrixLinearNs112 → CoreArithmeticLawsNs6 → WittSubspaceNs478
def IsCoreArithmeticEqPred1376 : Prop := CoreArithmeticStruct360 → IsCardLePred26
def IsCoreArithmeticEqPred2068 : Prop := CoreArithmeticStruct360 → IsLogLePred4

structure WittSubspaceNs1034 : Prop where
  val_fld_5556 : IsCoreArithmeticEqPred2724
  val_fld_5218 : IsCoreArithmeticEqPred2964
  val_fld_4362 : IsCoreArithmeticEqPred1494
  val_fld_4578 : IsCoreArithmeticEqPred1946
  val_fld_4350 : IsCoreArithmeticEqPred2014
  core_arithmetic_eq_lem_6156 : IsCoreArithmeticEqPred2862
  val_fld_5506 : IsCoreArithmeticEqPred1962
  val_fld_4764 : IsCoreArithmeticEqPred1006
  val_fld_2834 : IsCoreArithmeticEqPred2602
  val_fld_3010 : IsCoreArithmeticEqPred158
  val_fld_4668 : IsCoreArithmeticEqPred1822
  val_fld_1808 : IsCoreArithmeticEqPred144
  val_fld_2424 : IsCoreArithmeticEqPred218
  val_fld_5904 : IsCoreArithmeticEqPred2618
  upperBound : IsCoreArithmeticEqPred1882
  lin_indep_eq_lem_20 : IsCoreArithmeticEqPred2396
  val_fld_5784 : IsCoreArithmeticEqPred424
  val_fld_3430 : IsCoreArithmeticEqPred2952
  val_fld_3550 : IsCoreArithmeticEqPred2186
  val_fld_2290 : IsCoreArithmeticEqPred1168
  val_fld_6220 : IsCoreArithmeticEqPred106
  matrix_linear_eq_lem_9562 : IsCoreArithmeticEqPred794
  val_fld_3934 : IsCoreArithmeticEqPred2974
  val_fld_4674 : IsCoreArithmeticEqPred2220
  val_fld_1302 : IsCoreArithmeticEqPred1062
  val_fld_4844 : IsCoreArithmeticEqPred1744
  val_fld_4268 : IsCoreArithmeticEqPred638
  val_fld_6326 : IsCoreArithmeticEqPred1518
  val_fld_2708 : IsCoreArithmeticEqPred36
  val_fld_1636 : IsCoreArithmeticEqPred760
  val_fld_3966 : IsCoreArithmeticEqPred1728
  val_fld_2994 : IsCoreArithmeticEqPred154
  val_fld_3298 : IsCoreArithmeticEqPred2048
  val_fld_4408 : IsCoreArithmeticEqPred2466
  val_fld_1210 : IsCoreArithmeticEqPred978
  val_fld_2398 : IsCoreArithmeticEqPred682
  val_fld_1332 : IsCoreArithmeticEqPred420
  val_fld_408 : IsCoreArithmeticEqPred2138
  val_fld_4656 : IsCoreArithmeticEqPred1146
  val_fld_1890 : IsCoreArithmeticEqPred1880
  val_fld_5810 : IsCoreArithmeticEqPred2956
  val_fld_5406 : IsCoreArithmeticEqPred2378
  val_fld_6156 : IsCoreArithmeticEqPred934
  val_fld_402 : IsCoreArithmeticEqPred1038
  corner : IsCoreArithmeticEqPred1662
  val_fld_2090 : IsCoreArithmeticEqPred1868
  val_fld_5162 : IsCoreArithmeticEqPred694
  congruence : IsCoreArithmeticEqPred2506
  liouville : IsCoreArithmeticEqPred1858
  reduction : ArtinGaloisNs2312
  val_fld_6580 : IsCoreArithmeticEqPred1646
  val_fld_4702 : IsCoreArithmeticEqPred166
  val_fld_3388 : IsCoreArithmeticEqPred528
  val_fld_1788 : IsCoreArithmeticEqPred100
  val_fld_1744 : IsCoreArithmeticEqPred1376
  core_arithmetic_lt_lem_836 : IsCoreArithmeticEqPred2068

end Arithmetic2.E.CoreArithmeticNs3364
