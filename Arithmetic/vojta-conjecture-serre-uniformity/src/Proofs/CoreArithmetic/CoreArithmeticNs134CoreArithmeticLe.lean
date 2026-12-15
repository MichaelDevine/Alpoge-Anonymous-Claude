import Proofs.ConvexMeasure.CoreArithmeticNs2056ConvexMeasureLe

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.CoreArithmeticNs134
open PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666 NumberField WittSubspaceNs70 Arithmetic2.AllDegreesForm Arithmetic2.AllDegreesForm.CoreArithmeticNs2854

namespace CoreArithmeticNs2514

theorem core_arithmetic_le_of_prime_lem_14 (A : ConvexMeasureReductionNs) (q : Nat.Primes) {S T : A.M.Sub Unit}
    (h : Summable fun ℓ : Nat.Primes => Real.log ℓ * A.B.matrixPrimeDef_8 ℓ S T) : 0 ≤ A.B.logPrimeDef_2 q S T := by
  have h' : Real.log q * A.B.matrixPrimeDef_8 q S T ≤ ∑' ℓ : Nat.Primes, Real.log ℓ * A.B.matrixPrimeDef_8 ℓ S T := by
    have h'' := h.sum_le_tsum {q} fun ℓ _ =>
      mul_nonneg (Real.log_natCast_nonneg _) ENNReal.toReal_nonneg
    rwa [Finset.sum_singleton] at h''
  unfold CoreArithmeticNs2482.logPrimeDef_2 CoreArithmeticNs2482.logPrimeSumDef
  linarith

end CoreArithmeticNs2514

theorem core_arithmetic_prop_lem_3782 (deg : CoreArithmeticNs2056.IsConvexMeasureLePred40) (summable : CoreArithmeticNs2056.CoreArithmeticNs2180)
    (h_step_hyp_54914 : CoreArithmeticNs2056.IsPrimeLePred92) : IsPrimeLePred122 := by
  intro A q n S T hS hT
  refine ⟨CoreArithmeticNs2514.core_arithmetic_le_of_prime_lem_14 A q (summable A S T hS hT), ?_⟩
  have IsPolyCoeffNatDegLePred6 := deg A S T hS hT
  have hb := mul_le_mul_of_nonneg_left (h_step_hyp_54914 A q S T n hS hT) (Real.log_natCast_nonneg (q : ℕ))
  unfold ConvexMeasureReductionNs.MatrixLinearNs1182 CoreArithmeticNs2482.logPrimeDef_2
  linarith [hb, IsPolyCoeffNatDegLePred6]

end Arithmetic2.AllDegreesForm.CoreArithmeticNs134
