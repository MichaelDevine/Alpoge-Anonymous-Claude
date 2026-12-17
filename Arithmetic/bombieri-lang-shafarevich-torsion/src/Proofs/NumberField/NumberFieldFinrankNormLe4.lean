import Proofs.NumberField.NumberFieldFinrankNorm2

open scoped BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs263.AuxStruct328
open aux_sym_4249 NumberField aux_sym_5167.aux_sym_10058 aux_sym_5167.aux_sym_10058.AuxNs4887 aux_sym_5167.aux_sym_10058.AuxNs263

namespace AuxNs3170

theorem aux_le_lem_70 {F : Type} [Field F] [NumberField F] (ℓ : Nat.Primes) (a : 𝓞 F) :
    0 ≤ Real.log ℓ * ((padicValInt ℓ (Algebra.norm ℤ a) : ℝ) / Module.finrank ℚ F) :=
  mul_nonneg (Real.log_natCast_nonneg _) (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))

end AuxNs3170

open AuxNs3170 in
theorem aux_lem_27981 : AuxNs3170 := by
  intro le aux_sym_5544 A q a U U' ha
  have hsum := (aux_sym_5544 A.F q a ha).1
  have hrel : 0 ≤ AuxStruct315.rel U U' := AuxStruct315.aux_le_lem_9282 U U'
  refine ⟨?_, ?_⟩
  · unfold AuxNs4244.normLogSumDef
    exact Finset.sum_nonneg fun ℓ _ => mul_nonneg (Real.log_natCast_nonneg _) ENNReal.toReal_nonneg
  · rw [hsum, Finset.sum_mul]
    unfold AuxNs4244.normLogSumDef
    calc _ ≤ ∑ ℓ ∈ (AuxNs1028.AuxStruct10.aux_decl_429 (Algebra.norm ℤ a).natAbs).erase q,
            Real.log ℓ * ((padicValInt ℓ (Algebra.norm ℤ a) : ℝ) / Module.finrank ℚ A.F) * AuxStruct315.rel U U' := by
          refine Finset.sum_le_sum fun ℓ _ => ?_
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left (le A ℓ a U U' ha) (Real.log_natCast_nonneg _)
      _ ≤ _ := by
          convert Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset q _)
            (fun ℓ _ _ => mul_nonneg (aux_le_lem_70 ℓ a) hrel)

end aux_sym_5167.aux_sym_10058.AuxNs263.AuxStruct328
