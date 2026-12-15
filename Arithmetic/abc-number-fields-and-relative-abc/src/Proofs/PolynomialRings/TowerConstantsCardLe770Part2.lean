import Proofs.PolynomialRings.EConstantM
import Proofs.CoreArithmetic.AbcStatementTowerPart2
import Proofs.CoreArithmetic.Arithmetic2CardLePred122Part2
import Proofs.CoreArithmetic.GCoreArithmeticEqPart9
import Proofs.ConvexMeasure.GFiniteConvexMeasureMemPart3
import Proofs.ConvexMeasure.GPrimePrimeZmodStructPart2
import Proofs.CoreArithmetic.GModWittSubspaceNs122Part3
import Proofs.CoreArithmetic.GWeightsAbsLt466
import Proofs.PolynomialRings.ConstantTuplePolynomialRings454
import Proofs.MatrixLinear.ConstantTupleAbs420Part2
import Proofs.WittSubspace.WittSubspaceNs1048RingConvexMeasureLt
import Proofs.PolynomialRings.ConstantTupleMvpolyPolyNePart2
import Proofs.CoreArithmetic.ConstantTupleCoreArithmeticEqPart3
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
import Proofs.ArtinGalois.WittSubspaceNs908BinomialAbs130
import Proofs.PolynomialRings.WittSubspaceNs908PolynomialRingsStruct44Part2
import Proofs.WittSubspace.WittSubspaceNs908PlaceWittSubspaceMemPart2
import Proofs.WittSubspace.WittSubspaceNs908WittSubspaceEqPart5
import Proofs.WittSubspace.WittSubspaceNs908WittSubspaceNePart2
import Proofs.WittSubspace.WittSubspaceNs908HomMatrixLinearEqPart2
import Proofs.MatrixLinear.ConstantTupleMatrixLinearLePart3
import Proofs.CoreArithmetic.TowerConstantsCoreArithmetic2768
import Proofs.CoreArithmetic.EAbsLe2044Part3

section

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.TowerConstants
open E PlacedTensorLiouville MvPolynomial
open E.WittSubspaceNs908

theorem card_le_lem_770 {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {n s a k : ℕ}
    (hι : Fintype.card ι ≤ a) (hκ : Fintype.card κ ≤ a) (hφ : Fintype.card φ ≤ a) (hn : 0 < n)
    (hna : n ≤ a)
    (hs : s ≤ a) (hak : a ≤ k) :
    Fintype.card (PolynomialRingsStruct44 ι φ s) ≤ 6 * a ^ 2 ∧ Fintype.card (PolynomialRingsStruct392 κ φ s) ≤ 6 * a ^ 2 ∧
      Fintype.card φ ≤ 6 * a ^ 2 ∧ n ≤ 6 * a ^ 2 ∧ s ≤ 6 * a ^ 2 ∧ 6 * a ^ 2 ≤ polynomialRingsDef_150 k := by
  have ha : 1 ≤ a := by omega
  have hk : 1 ≤ k := by omega
  have h_eq_hyp_7938 : k ^ 2 ≤ k ^ 8 := Nat.pow_le_pow_right hk (by norm_num)
  have prop_fld_1970 : a ≤ a ^ 2 := by rw [sq]; exact Nat.le_mul_of_pos_left a ha
  have h_le_hyp_10346 : a ^ 2 ≤ k ^ 2 := Nat.pow_le_pow_left hak 2
  have h_card_le_hyp_416 : s * Fintype.card φ ≤ a ^ 2 := by rw [sq]; exact Nat.mul_le_mul hs hφ
  have h_le_hyp_2760 : 1 ≤ k ^ 8 := Nat.one_le_pow _ _ hk
  simp only [polynomialRingsDef_150, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_unit]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> nlinarith

end Arithmetic2.TowerConstants

end

end

namespace Arithmetic2.TowerConstants
open E WittSubspaceNs70 E.CoreArithmeticNs3956

theorem core_arithmetic_le_lem_1408 {y c a b j : ℕ} (ha : Below 0 y c a) (hb : b ≤ 2 ^ j) :
    Below 0 (y + j) c (a ^ b) := by
  have ha' : a ≤ 2 ^ 2 ^ (y + c) := ha
  change a ^ b ≤ 2 ^ 2 ^ (y + j + c)
  refine (Nat.pow_le_pow_left ha' b).trans ?_
  rw [← pow_mul, add_right_comm, pow_add 2 (y + c)]
  exact Nat.pow_le_pow_right two_pos (Nat.mul_le_mul_left _ hb)

end Arithmetic2.TowerConstants
