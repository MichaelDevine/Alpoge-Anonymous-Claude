import Proofs.WittSubspace.CoreArithmeticNs3872PrimeEqPred134

open scoped BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.CoreArithmeticNs134.CoreArithmeticNs3872
open PlacedTensorLiouville NumberField Arithmetic2.AllDegreesForm Arithmetic2.AllDegreesForm.CoreArithmeticNs2854 Arithmetic2.AllDegreesForm.CoreArithmeticNs134

namespace CoreArithmeticNs2254

theorem log_sum_le_of_prime_lem_46 (s : Finset Nat.Primes) {f g : Nat.Primes → ℝ} (h : ∀ ℓ, f ℓ ≤ g ℓ) :
    ∑ ℓ ∈ s, Real.log ℓ * f ℓ ≤ ∑ ℓ ∈ s, Real.log ℓ * g ℓ :=
  Finset.sum_le_sum fun ℓ _ =>
    mul_le_mul_of_nonneg_left (h ℓ) (Real.log_nonneg (by exact_mod_cast ℓ.2.one_lt.le))

end CoreArithmeticNs2254

open CoreArithmeticNs2254 in
theorem core_arithmetic_eq_lem_21178 : CoreArithmeticNs2254 := by
  intro sup inf lower val_fld_3284 h_step_hyp_30310 A q a U U' V ha hU hU'
  classical
  set s := (Heights.ConvexMeasureNs30.coreArithmeticDef_100 (Algebra.norm ℤ a).natAbs).erase q with hs
  have hq : q ∉ s := Finset.notMem_erase q _
  have hidx := h_step_hyp_30310 A q U U' s hU hU' hq
  have hlen : ∀ W W', A.B.logPrimeSumDef_12 q a W W' = ∑ ℓ ∈ s, Real.log ℓ * A.B.IsCoreArithmeticNePred24 ℓ a W W' := fun W W' => by
    simp only [CoreArithmeticNs2482.logPrimeSumDef_12, hs]
  refine ⟨?_, ?_, ?_⟩
  · have key : ∑ ℓ ∈ s, Real.log ℓ * A.B.IsCoreArithmeticNePred24 ℓ a (U ⊔ U') V ≤
        ∑ ℓ ∈ s, Real.log ℓ * A.B.IsCoreArithmeticNePred24 ℓ a U V + ∑ ℓ ∈ s, Real.log ℓ * A.B.IsCoreArithmeticNePred24 ℓ a U' V +
          ∑ ℓ ∈ s, Real.log ℓ * A.B.matrixPrimeDef_8 ℓ U U' := by
      simp only [← Finset.sum_add_distrib, ← mul_add]
      exact log_sum_le_of_prime_lem_46 s fun ℓ => sup A ℓ a U U' V ha hU hU'
    rw [hlen, hlen, hlen]
    linarith
  · have key : ∑ ℓ ∈ s, Real.log ℓ * A.B.IsCoreArithmeticNePred24 ℓ a V (U ⊓ U') ≤
        ∑ ℓ ∈ s, Real.log ℓ * A.B.IsCoreArithmeticNePred24 ℓ a V U + ∑ ℓ ∈ s, Real.log ℓ * A.B.IsCoreArithmeticNePred24 ℓ a V U' +
          ∑ ℓ ∈ s, Real.log ℓ * A.B.matrixPrimeDef_8 ℓ U U' := by
      simp only [← Finset.sum_add_distrib, ← mul_add]
      exact log_sum_le_of_prime_lem_46 s fun ℓ => inf A ℓ a U U' V ha hU hU'
    rw [hlen, hlen, hlen]
    linarith
  · have h_eq_hyp_5212 := (val_fld_3284 A.F q a ha).2
    have key : padicValFinrankLogDef q a * ConvexMeasureNs2062.rel U U' ≤
        ∑ ℓ ∈ s, Real.log ℓ * A.B.IsCoreArithmeticNePred24 ℓ a U U' + ∑ ℓ ∈ s, Real.log ℓ * A.B.matrixPrimeDef_8 ℓ U U' := by
      rw [h_eq_hyp_5212, Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun ℓ _ => ?_
      rw [mul_assoc, ← mul_add]
      exact mul_le_mul_of_nonneg_left (lower A ℓ a U U' ha hU hU')
        (Real.log_nonneg (by exact_mod_cast ℓ.2.one_lt.le))
    rw [hlen]
    linarith

end Arithmetic2.AllDegreesForm.CoreArithmeticNs134.CoreArithmeticNs3872
