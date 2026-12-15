import Proofs.CoreArithmetic.CoreArithmeticNs134PrimeNeZeroPart2

open scoped BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.CoreArithmeticNs134
open PlacedTensorLiouville NumberField Arithmetic2.AllDegreesForm Arithmetic2.AllDegreesForm.CoreArithmeticNs2854

variable {A₀ : MatrixLinearNs110} {F : Type} [Field F] [NumberField F] (B : CoreArithmeticNs2482 A₀ F)

private theorem matrix_ne_of_prime_lem (ℓ : Nat.Primes) {a : 𝓞 F} (ha : a ≠ 0)
    (U U' : B.M.Sub Unit) :
    (B.pl ℓ).T.rel (B.IsPolynomialRingsExistsPred102 ℓ U) (B.IsPolynomialRingsExistsPred102 ℓ U' ⊔ B.op ℓ (Matrix.of fun _ _ : Unit => a)
        (B.pl ℓ).T.o) ≠ ⊤ := by
  refine ne_top_of_le_ne_top ?_ (MatrixLinearNs938.convex_measure_le_lem_3936 _ _ le_sup_right)
  rw [B.prime_ne_zero_fld ℓ a U ha]
  exact ENNReal.ofReal_ne_top

private theorem core_arithmetic_le_of_prime_lem_90 (ℓ : Nat.Primes) {a : 𝓞 F} (ha : a ≠ 0) (U U' h_step_hyp_4496 : B.M.Sub Unit) :
    B.IsCoreArithmeticNePred24 ℓ a U h_step_hyp_4496 ≤ B.IsCoreArithmeticNePred24 ℓ a U U' + B.IsCoreArithmeticNePred24 ℓ a U' h_step_hyp_4496 := by
  unfold CoreArithmeticNs2482.IsCoreArithmeticNePred24
  set o := B.op ℓ (Matrix.of fun _ _ : Unit => a) (B.pl ℓ).T.o
  have hsup : (B.pl ℓ).T.rel (B.IsPolynomialRingsExistsPred102 ℓ U' ⊔ o) (B.IsPolynomialRingsExistsPred102 ℓ h_step_hyp_4496 ⊔ o) ≤
      (B.pl ℓ).T.rel (B.IsPolynomialRingsExistsPred102 ℓ U') (B.IsPolynomialRingsExistsPred102 ℓ h_step_hyp_4496 ⊔ o) := by
    have h := MatrixLinearNs938.convex_measure_le_lem_2880 (B.pl ℓ).T.toCoreArithmeticNs3730 (B.IsPolynomialRingsExistsPred102 ℓ U') (B.IsPolynomialRingsExistsPred102 ℓ h_step_hyp_4496 ⊔ o) o
    rwa [sup_assoc, sup_idem] at h
  have hle : (B.pl ℓ).T.rel (B.IsPolynomialRingsExistsPred102 ℓ U) (B.IsPolynomialRingsExistsPred102 ℓ h_step_hyp_4496 ⊔ o) ≤
      (B.pl ℓ).T.rel (B.IsPolynomialRingsExistsPred102 ℓ U) (B.IsPolynomialRingsExistsPred102 ℓ U' ⊔ o) + (B.pl ℓ).T.rel (B.IsPolynomialRingsExistsPred102 ℓ U') (B.IsPolynomialRingsExistsPred102 ℓ h_step_hyp_4496 ⊔ o) :=
    (MatrixLinearNs938.convex_measure_le_lem_2974 _ _ (B.IsPolynomialRingsExistsPred102 ℓ U' ⊔ o) _).trans (add_le_add le_rfl hsup)
  rw [← ENNReal.toReal_add (matrix_ne_of_prime_lem B ℓ ha U U')
      (matrix_ne_of_prime_lem B ℓ ha U' h_step_hyp_4496)]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.2
    ⟨matrix_ne_of_prime_lem B ℓ ha U U', matrix_ne_of_prime_lem B ℓ ha U' h_step_hyp_4496⟩) hle

theorem log_eq_lem_54 : IsPrimeNeZeroPred40 := by
  intro A q a U U' h_step_hyp_4496 ha
  unfold CoreArithmeticNs2482.logPrimeSumDef_12
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun ℓ _ => ?_
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (core_arithmetic_le_of_prime_lem_90 A.B ℓ ha U U' h_step_hyp_4496) (Real.log_natCast_nonneg _)

end Arithmetic2.AllDegreesForm.CoreArithmeticNs134
