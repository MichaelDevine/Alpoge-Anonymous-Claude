import Proofs.CoreArithmetic.BoxCoreArithmeticEqPart6

open scoped BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.CoreArithmeticNs134
open PlacedTensorLiouville NumberField Arithmetic2.AllDegreesForm Arithmetic2.AllDegreesForm.CoreArithmeticNs2854

namespace CoreArithmeticNs846

private theorem log_prime_sum_le_lem_30 (A : ConvexMeasureReductionNs) (ℓ : Nat.Primes) (U U' : A.M.Sub Unit) :
    0 ≤ Real.log ℓ * A.B.matrixPrimeDef_8 ℓ U U' :=
  mul_nonneg (Real.log_natCast_nonneg _) ENNReal.toReal_nonneg

private theorem convex_measure_le_lem_1680 (A : ConvexMeasureReductionNs) (U U' : A.M.Sub Unit) : 0 ≤ A.B.logPrimeSumDef U U' :=
  tsum_nonneg fun ℓ => log_prime_sum_le_lem_30 A ℓ U U'

end CoreArithmeticNs846

open CoreArithmeticNs846 in
theorem core_arithmetic_eq_lem_15150 (parts : Box.IsCoreArithmeticEqPred854) : CoreArithmeticNs846 := by
  obtain ⟨IsPolyCoeffNatDegLePred6, hsum, h_step_hyp_26672⟩ := parts
  intro A U U' hU hU'
  have hsup := IsPolyCoeffNatDegLePred6 A U U' hU hU'
  have hs := A.sum_le_lem_244 (A.convex_measure_eq_lem_6516 hU hU')
  have hi := A.sum_le_lem_244 (A.convex_measure_eq_lem_690 hU hU')
  have h_le_hyp_2316 := convex_measure_le_lem_1680 A U U'
  refine ⟨⟨fun ℓ => ENNReal.toReal_nonneg, fun s => ?_⟩, by linarith, by linarith, h_step_hyp_26672 A U U' hU hU'⟩
  have hle : ∑ ℓ ∈ s, Real.log ℓ * A.B.matrixPrimeDef_8 ℓ U U' ≤ A.B.logPrimeSumDef U U' :=
    (hsum A U U' hU hU').sum_le_tsum s fun ℓ _ => log_prime_sum_le_lem_30 A ℓ U U'
  have heq : ∑ ℓ ∈ s, A.B.matrixPrimeDef_8 ℓ U U' * Real.log (ℓ : ℕ) = ∑ ℓ ∈ s, Real.log ℓ * A.B.matrixPrimeDef_8 ℓ U U' :=
    Finset.sum_congr rfl fun ℓ _ => mul_comm _ _
  rw [heq]
  linarith

end Arithmetic2.AllDegreesForm.CoreArithmeticNs134
