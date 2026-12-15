import Proofs.PolynomialRings.ConstantTuplePolynomialRings454
import Proofs.CoreArithmetic.Arithmetic2CardLePred122Part2
import Proofs.CoreArithmetic.GCoreArithmeticEqPart9
import Proofs.ConvexMeasure.GFiniteConvexMeasureMemPart3
import Proofs.ConvexMeasure.GPrimePrimeZmodStructPart2
import Proofs.CoreArithmetic.GModWittSubspaceNs122Part3
import Proofs.CoreArithmetic.GWeightsAbsLt466
import Proofs.MatrixLinear.ConstantTupleAbs420Part2
import Proofs.WittSubspace.WittSubspaceNs1048RingConvexMeasureLt
import Proofs.PolynomialRings.ConstantTupleMvpolyPolyNePart2
import Proofs.MatrixLinear.ConstantTupleSubmodulePrime4
import Proofs.MatrixLinear.ConstantTupleMatrixLinearMemPart2
import Proofs.MatrixLinear.ConstantTupleMatrixLinear1070Part2
import Proofs.WittSubspace.ConstantTuplePrimeCoeffLt
import Proofs.WittSubspace.ConstantTupleGenWittSubspaceWittPart2
import Proofs.WittSubspace.WittSubspaceNs738WittEq70
import Proofs.PolynomialRings.Arithmetic2MvpolyPolySupp
import Proofs.WittSubspace.Arithmetic2WittPrime26Part2
import Proofs.WittSubspace.WittSubspaceNs1048IdealEq354
import Proofs.WittSubspace.WittSubspaceNs882WittSubspace22
import Proofs.CoreArithmetic.Arithmetic2SchemesCurvesEq
import Proofs.PolynomialRings.Arithmetic2HouseSchemesCurvesEq
import Proofs.WittSubspace.FLogNormPart2
import Proofs.PolynomialRings.WittSubspaceNs70PolyPolynomialRingsPolyPart2
import Proofs.CombinatoricsGraph.FNormLe1184Part2
import Proofs.WittSubspace.FAuxFinPlaceIdealPart2
import Proofs.PolynomialRings.FPolynomialRingsNePart2
import Proofs.CoreArithmetic.FIdealNormIdeal
import Proofs.PolynomialRings.AMatrixLinear134
import Proofs.PolynomialRings.AMvpolyPoly726
import Proofs.WittSubspace.WittSubspaceNs372PrimeEqPred54
import Proofs.WittSubspace.WittSubspaceNs372RingMatrixLinearExpansion
import Proofs.PolynomialRings.AArtinGaloisStruct12
import Proofs.PolynomialRings.AGenSuppSumMem
import Proofs.PolynomialRings.PolynomialRingsNs940MvpolyPolyExists
import Proofs.MatrixLinear.AMatrixLinearLePart3
import Proofs.PolynomialRings.EConstantM
import Proofs.CoreArithmetic.CoreArithmeticNs3364CoreArithmeticLePart24
import Proofs.CoreArithmetic.CoreArithmeticNs2294CoreArithmeticLePart3
import Proofs.CombinatoricsGraph.CombinatoricsGraphNs232CombinatoricsGraphEqPart5
import Proofs.CoreArithmetic.CombinatoricsGraphNs232CoreArithmeticLePart7
import Proofs.CoreArithmetic.CombinatoricsGraphNs232CoreArithmeticLePart8
import Proofs.CombinatoricsGraph.CombinatoricsGraphNs232CombinatoricsGraphLePart6
import Proofs.CoreArithmetic.CombinatoricsGraphNs232CoreArithmeticEqPart4
import Proofs.CombinatoricsGraph.CombinatoricsGraphNs232CombinatoricsGraphLePart5
import Proofs.CoreArithmetic.CoreArithmeticNs3364CoreArithmetic3032Part2
import Proofs.CoreArithmetic.CoreArithmeticNs156CoreArithmetic2210Part3
import Proofs.PolynomialRings.Arithmetic2MvpolyPolyCard
import Proofs.CoreArithmetic.ConstantTupleCoreArithmeticEqPart3

namespace Arithmetic2.ConstantTuple.Sized2
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048

section powers
variable {a k s : ℕ}

theorem core_arithmetic_le_lem_2904 (k : ℕ) : 16 * k ^ 4 + 16 * k ^ 3 + 16 ≤ (2 * k + 2) ^ 4 := by
  have : (2 * k + 2) ^ 4 = 16 * k ^ 4 + 16 * k ^ 3 + 16 +
      (48 * k ^ 3 + 96 * k ^ 2 + 64 * k) := by ring
  omega

theorem core_arithmetic_le_lem_4406 (hk : 1 ≤ k) (hs : s ≤ a) :
    960 * k ^ 4 * (k ^ 2 + k) * (12 * k ^ 4) ^ (s - 1) ≤ (2 * k + 2) ^ (4 * a + 11) := by
  have q := core_arithmetic_le_lem_2904 k
  have h₁ : 960 ≤ (2 * k + 2) ^ 5 := le_trans (by norm_num)
      (Nat.pow_le_pow_left (show 4 ≤ 2 * k + 2 by omega) 5)
  have h₂ : k ^ 2 + k ≤ (2 * k + 2) ^ 2 := by nlinarith
  have h₃ : (12 * k ^ 4) ^ (s - 1) ≤ ((2 * k + 2) ^ 4) ^ a :=
    (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by positivity) (by omega))
  calc _ ≤ (2 * k + 2) ^ 5 * (2 * k + 2) ^ 4 * (2 * k + 2) ^ 2 * ((2 * k + 2) ^ 4) ^ a :=
        Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h₁ (by omega)) h₂) h₃
    _ = _ := by rw [← pow_mul, ← pow_add, ← pow_add, ← pow_add, add_comm _ (4 * a)]

theorem core_arithmetic_le_lem_2774 (hk : 1 ≤ k) (hs : s ≤ a) : polynomialRingsDef_984 k s s ≤
    ((2 * k + 2 : ℕ) : ℝ) ^ (4 * (a + 1) + (4 * a + 11)) := by
  have h_le_hyp_14672 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have he : (k : ℝ) ^ 2 / (3 * polynomialRingsDef_244 k) = 4 * (k : ℝ) ^ 4 := by unfold polynomialRingsDef_244; field_simp; ring
  have hc : mvpoly_poly_coeff_le_lem_92 k s 1 * polynomialRingsDef_244 k = 20 * (k : ℝ) ^ 2 * artinGaloisDef_1422 k s := by unfold artinGaloisDef_1422; field_simp
  have q := core_arithmetic_le_lem_2904 k
  have hN : (4 * k ^ 4 + 2) ^ (s + 1) * (960 * k ^ 4 * (k ^ 2 + k) * (12 * k ^ 4) ^ (s - 1)) ≤
      (2 * k + 2) ^ (4 * (a + 1) + (4 * a + 11)) := by
    rw [pow_add (2 * k + 2) (4 * (a + 1)), pow_mul]
    exact Nat.mul_le_mul
      ((Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by positivity) (by omega)))
          (core_arithmetic_le_lem_4406 hk hs)
  unfold polynomialRingsDef_984
  rw [he, hc, core_arithmetic_eq_lem_10264 k s hk, mul_one_div, div_div_eq_mul_div]
  refine (div_le_self (by positivity) (by nlinarith)).trans ?_
  exact_mod_cast hN
end powers

end Arithmetic2.ConstantTuple.Sized2
