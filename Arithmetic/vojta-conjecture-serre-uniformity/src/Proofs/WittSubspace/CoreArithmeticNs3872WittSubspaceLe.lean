import Proofs.WittSubspace.CoreArithmeticNs3872PrimeEqPred134

open scoped BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.CoreArithmeticNs134.CoreArithmeticNs3872
open PlacedTensorLiouville NumberField Arithmetic2.AllDegreesForm Arithmetic2.AllDegreesForm.CoreArithmeticNs2854 Arithmetic2.AllDegreesForm.CoreArithmeticNs134

namespace WittSubspaceNs522

theorem witt_subspace_le_lem {F : Type} [Field F] [NumberField F] (ℓ : Nat.Primes) (a : 𝓞 F) :
    0 ≤ Real.log ℓ * ((padicValInt ℓ (Algebra.norm ℤ a) : ℝ) / Module.finrank ℚ F) :=
  mul_nonneg (Real.log_natCast_nonneg _) (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))

end WittSubspaceNs522

open WittSubspaceNs522 in
theorem witt_subspace_eq_lem_2998 : WittSubspaceNs522 := by
  intro le val_fld_3284 A q a U U' ha
  have hsum := (val_fld_3284 A.F q a ha).1
  have hrel : 0 ≤ ConvexMeasureNs2062.rel U U' := ConvexMeasureNs2062.convex_measure_le_lem_3808 U U'
  refine ⟨?_, ?_⟩
  · unfold CoreArithmeticNs2482.logPrimeSumDef_12
    exact Finset.sum_nonneg fun ℓ _ => mul_nonneg (Real.log_natCast_nonneg _) ENNReal.toReal_nonneg
  · rw [hsum, Finset.sum_mul]
    unfold CoreArithmeticNs2482.logPrimeSumDef_12
    calc _ ≤ ∑ ℓ ∈ (Heights.ConvexMeasureNs30.coreArithmeticDef_100 (Algebra.norm ℤ a).natAbs).erase q,
            Real.log ℓ * ((padicValInt ℓ (Algebra.norm ℤ a) : ℝ) / Module.finrank ℚ A.F) * ConvexMeasureNs2062.rel U U' := by
          refine Finset.sum_le_sum fun ℓ _ => ?_
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left (le A ℓ a U U' ha) (Real.log_natCast_nonneg _)
      _ ≤ _ := by
          convert Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset q _)
            (fun ℓ _ _ => mul_nonneg (witt_subspace_le_lem ℓ a) hrel)

end Arithmetic2.AllDegreesForm.CoreArithmeticNs134.CoreArithmeticNs3872
