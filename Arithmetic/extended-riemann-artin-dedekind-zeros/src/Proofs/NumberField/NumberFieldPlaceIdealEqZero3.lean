import Mathlib
import Proofs.ZetaAndIdealCharacterConditions
import Proofs.NumberField.NumberFieldPlaceTrace9
import Proofs.NumberField.NumberFieldPlaceSubmoduleEq5

namespace AuxNs288

namespace aux_sym_9369

open NumberField NumberField.InfinitePlace Complex

open scoped nonZeroDivisors

variable {K : Type*} [Field K] [NumberField K]

open Ideal in
theorem sum_eq_zero_of_ideal_lem (c : aux_sym_851 K)
    (hc : ∀ a : 𝓞 K, a ≠ 0 → IsCoprime (span {a}) c.modulus → c.toFun (span {a}) = 1)
    (hnp : ¬ c.aux_sym_72) {ι : Type*} [Fintype ι] (J : ι → (Ideal (𝓞 K))⁰)
    (aux_sym_5952 : Function.Bijective fun i ↦ ClassGroup.mk0 (J i))
    (hcop : ∀ i, IsCoprime (J i : Ideal (𝓞 K)) c.modulus) :
    ∑ i, (c.toFun (J i))⁻¹ = 0 := by
  classical
  let e := Equiv.ofBijective _ aux_sym_5952
  have key : ∀ I : (Ideal (𝓞 K))⁰, IsCoprime (I : Ideal (𝓞 K)) c.modulus →
      c.toFun I = c.toFun (J (e.symm (ClassGroup.mk0 I))) := by
    intro I hI
    exact eq_of_ideal_lem_106 c hc (e.apply_symm_apply (ClassGroup.mk0 I)).symm hI (hcop _)
  obtain ⟨aux_sym_7350, hI0, h_step_28909, aux_sym_8036⟩ :
      ∃ I : Ideal (𝓞 K), I ≠ ⊥ ∧ IsCoprime I c.modulus ∧ c.toFun I ≠ 1 := by
    unfold aux_sym_851.aux_sym_72 at hnp
    push Not at hnp
    exact hnp
  have h_step_9314 : aux_sym_7350 ∈ (Ideal (𝓞 K))⁰ := mem_nonZeroDivisors_of_ne_zero hI0
  let h_step_9521 : (Ideal (𝓞 K))⁰ := ⟨aux_sym_7350, h_step_9314⟩
  have hsum : ∑ i, (c.toFun (J i))⁻¹ = ∑ C : ClassGroup (𝓞 K), (c.toFun (J (e.symm C)))⁻¹ :=
    (e.symm.sum_comp (fun i => (c.toFun (J i))⁻¹)).symm
  have hshift : ∀ C : ClassGroup (𝓞 K), c.toFun (J (e.symm (ClassGroup.mk0 h_step_9521 * C))) =
      c.toFun aux_sym_7350 * c.toFun (J (e.symm C)) := by
    intro C
    have aux_sym_8200 : IsCoprime ((h_step_9521 * J (e.symm C) : (Ideal (𝓞 K))⁰) : Ideal (𝓞 K)) c.modulus := by
      rw [Submonoid.coe_mul]
      exact IsCoprime.mul_left h_step_28909 (hcop _)
    have h1 := key (h_step_9521 * J (e.symm C)) aux_sym_8200
    have h2 : ClassGroup.mk0 (J (e.symm C)) = C := e.apply_symm_apply C
    rw [map_mul, h2] at h1
    rw [← h1, Submonoid.coe_mul, c.map_mul]
  have hS : ∑ C : ClassGroup (𝓞 K), (c.toFun (J (e.symm C)))⁻¹ =
      (c.toFun aux_sym_7350)⁻¹ * ∑ C : ClassGroup (𝓞 K), (c.toFun (J (e.symm C)))⁻¹ := by
    calc ∑ C : ClassGroup (𝓞 K), (c.toFun (J (e.symm C)))⁻¹
        = ∑ C : ClassGroup (𝓞 K), (c.toFun (J (e.symm (ClassGroup.mk0 h_step_9521 * C))))⁻¹ :=
          (Equiv.sum_comp (Equiv.mulLeft (ClassGroup.mk0 h_step_9521))
            (fun C => (c.toFun (J (e.symm C)))⁻¹)).symm
      _ = ∑ C : ClassGroup (𝓞 K), (c.toFun aux_sym_7350)⁻¹ * (c.toFun (J (e.symm C)))⁻¹ := by
          refine Finset.sum_congr rfl fun C _ => ?_
          rw [hshift, mul_inv]
      _ = (c.toFun aux_sym_7350)⁻¹ * ∑ C : ClassGroup (𝓞 K), (c.toFun (J (e.symm C)))⁻¹ := by
          rw [Finset.mul_sum]
  have hne' : (c.toFun aux_sym_7350)⁻¹ ≠ 1 := fun h => aux_sym_8036 (inv_eq_one.1 h)
  rw [hsum]
  have h0 : (1 - (c.toFun aux_sym_7350)⁻¹) * ∑ C : ClassGroup (𝓞 K), (c.toFun (J (e.symm C)))⁻¹ = 0 := by
    rw [sub_mul, one_mul, ← hS, sub_self]
  rcases mul_eq_zero.1 h0 with h | h
  · exact absurd (sub_eq_zero.1 h).symm hne'
  · exact h

end aux_sym_9369

end AuxNs288
