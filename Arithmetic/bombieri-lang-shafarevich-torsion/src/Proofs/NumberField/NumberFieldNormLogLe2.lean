import Proofs.NumberField.NumberFieldFinrankNorm2

open scoped BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs263.AuxStruct328
open aux_sym_4249 NumberField aux_sym_5167.aux_sym_10058 aux_sym_5167.aux_sym_10058.AuxNs4887 aux_sym_5167.aux_sym_10058.AuxNs263

namespace AuxNs3863

theorem log_sum_le_lem_49 (s : Finset Nat.Primes) {f g : Nat.Primes → ℝ} (h : ∀ ℓ, f ℓ ≤ g ℓ) :
    ∑ ℓ ∈ s, Real.log ℓ * f ℓ ≤ ∑ ℓ ∈ s, Real.log ℓ * g ℓ :=
  Finset.sum_le_sum fun ℓ _ =>
    mul_le_mul_of_nonneg_left (h ℓ) (Real.log_nonneg (by exact_mod_cast ℓ.2.one_lt.le))

end AuxNs3863

open AuxNs3863 in
theorem aux_lem_27363 : AuxNs3863 := by
  intro sup inf lower aux_sym_5544 h_step_26753 A q a U U' V ha hU hU'
  classical
  set s := (AuxNs1028.AuxStruct10.aux_decl_429 (Algebra.norm ℤ a).natAbs).erase q with hs
  have hq : q ∉ s := Finset.notMem_erase q _
  have hidx := h_step_26753 A q U U' s hU hU' hq
  have hlen : ∀ W W', A.B.normLogSumDef q a W W' = ∑ ℓ ∈ s, Real.log ℓ * A.B.auxDef_13309 ℓ a W W' := fun W W' => by
    simp only [AuxNs4244.normLogSumDef, hs]
  refine ⟨?_, ?_, ?_⟩
  · have key : ∑ ℓ ∈ s, Real.log ℓ * A.B.auxDef_13309 ℓ a (U ⊔ U') V ≤
        ∑ ℓ ∈ s, Real.log ℓ * A.B.auxDef_13309 ℓ a U V + ∑ ℓ ∈ s, Real.log ℓ * A.B.auxDef_13309 ℓ a U' V +
          ∑ ℓ ∈ s, Real.log ℓ * A.B.auxDef_9267 ℓ U U' := by
      simp only [← Finset.sum_add_distrib, ← mul_add]
      exact log_sum_le_lem_49 s fun ℓ => sup A ℓ a U U' V ha hU hU'
    rw [hlen, hlen, hlen]
    linarith
  · have key : ∑ ℓ ∈ s, Real.log ℓ * A.B.auxDef_13309 ℓ a V (U ⊓ U') ≤
        ∑ ℓ ∈ s, Real.log ℓ * A.B.auxDef_13309 ℓ a V U + ∑ ℓ ∈ s, Real.log ℓ * A.B.auxDef_13309 ℓ a V U' +
          ∑ ℓ ∈ s, Real.log ℓ * A.B.auxDef_9267 ℓ U U' := by
      simp only [← Finset.sum_add_distrib, ← mul_add]
      exact log_sum_le_lem_49 s fun ℓ => inf A ℓ a U U' V ha hU hU'
    rw [hlen, hlen, hlen]
    linarith
  · have h_step_30186 := (aux_sym_5544 A.F q a ha).2
    have key : numberFieldFinrankNormDef_9 q a * AuxStruct315.rel U U' ≤
        ∑ ℓ ∈ s, Real.log ℓ * A.B.auxDef_13309 ℓ a U U' + ∑ ℓ ∈ s, Real.log ℓ * A.B.auxDef_9267 ℓ U U' := by
      rw [h_step_30186, Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun ℓ _ => ?_
      rw [mul_assoc, ← mul_add]
      exact mul_le_mul_of_nonneg_left (lower A ℓ a U U' ha hU hU')
        (Real.log_nonneg (by exact_mod_cast ℓ.2.one_lt.le))
    rw [hlen]
    linarith

end aux_sym_5167.aux_sym_10058.AuxNs263.AuxStruct328
