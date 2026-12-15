import Proofs.WittSubspace.PolynomialRingsNs34SchemesCurvesNs34Part2
import Proofs.MatrixLinear.PlacedTensorLiouvilleCombinatoricsGraphLe
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureEqPart46
import Proofs.CoreArithmetic.CoreArithmeticNs3746CoreArithmetic2672

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Arithmetic2.E.PolynomialRingsNs34
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs110 CoreArithmeticNs3666

theorem core_arithmetic_le_of_prime_lem_14 {A : MatrixLinearNs110} (d : ConvexMeasureNs62 A) (q : Nat.Primes) {S T : A.M.Sub Unit}
    (hS : A.ConvexMeasureNs104 S)
    (hT : A.ConvexMeasureNs104 T) : 0 ≤ logPrimeDef_2 A q S T := by
  have h : Real.log q * A.matrixPrimeDef_8 q S T ≤ ∑' ℓ : Nat.Primes, Real.log ℓ * A.matrixPrimeDef_8 ℓ S T := by
    have h' := (CoreArithmeticNs3746.log_prime_eq_lem_2 d hS hT).sum_le_tsum {q} fun ℓ _ =>
      mul_nonneg (Real.log_natCast_nonneg _) ENNReal.toReal_nonneg
    rw [Finset.sum_singleton] at h'
    exact h'
  unfold logPrimeDef_2 CoreArithmeticNs908.logPrimeAbsDef
  linarith

theorem core_arithmetic_eq_lem_21916 : PolynomialRingsNs736 := by
  intro A d q n S T hS hT
  refine ⟨core_arithmetic_le_of_prime_lem_14 d q hS hT, ?_⟩
  have IsPolyCoeffNatDegLePred6 := d.matrix_card_le_lem_2 hS hT
  have hb := MatrixLinearNs110.convex_measure_le_lem_3290 q d hS hT n
  have diff_on_diff_exists_lem_8 : 0 ≤ Real.log q := Real.log_natCast_nonneg _
  have hb' := mul_le_mul_of_nonneg_left hb diff_on_diff_exists_lem_8
  simp only [Fintype.card_unit, Nat.cast_one] at IsPolyCoeffNatDegLePred6
  unfold MatrixLinearNs1182 logPrimeDef_2 CoreArithmeticNs908.logPrimeAbsDef
  linarith [hb', IsPolyCoeffNatDegLePred6]

end Arithmetic2.E.PolynomialRingsNs34
