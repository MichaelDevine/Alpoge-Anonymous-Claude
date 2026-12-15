import Proofs.WittSubspace.CoreArithmeticNs3872PrimeEqPred134

open scoped BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.CoreArithmeticNs134.CoreArithmeticNs3872
open PlacedTensorLiouville NumberField Arithmetic2.AllDegreesForm Arithmetic2.AllDegreesForm.CoreArithmeticNs2854 Arithmetic2.AllDegreesForm.CoreArithmeticNs134

theorem core_arithmetic_eq_lem_4532 (h : CoreArithmeticNs2180) : IsLogPrimeSumLePred16 := by
  intro A q U U' s hU hU' hq
  have hsum := (h A U U' hU hU').2
  have hle : ∑ ℓ ∈ insert q s, Real.log ℓ * A.B.matrixPrimeDef_8 ℓ U U' ≤
      ∑' ℓ : Nat.Primes, Real.log ℓ * A.B.matrixPrimeDef_8 ℓ U U' :=
    hsum.sum_le_tsum _ fun ℓ _ => mul_nonneg (Real.log_natCast_nonneg _) ENNReal.toReal_nonneg
  rw [Finset.sum_insert hq] at hle
  unfold CoreArithmeticNs2482.logPrimeDef_2 CoreArithmeticNs2482.logPrimeSumDef
  linarith

end Arithmetic2.AllDegreesForm.CoreArithmeticNs134.CoreArithmeticNs3872
