import Mathlib
import Proofs.ZetaLSeries.DeductionZetaLseriesEq
import Proofs.ZetaLSeries.DeductionInfPlaceProd
import Proofs.WittSubspace.DeductionWittSubspaceEqPart6

namespace Deduction

namespace ZetaLSeriesNs44

open NumberField NumberField.InfinitePlace Complex

open scoped nonZeroDivisors

variable {K : Type*} [Field K] [NumberField K]

open Ideal in
theorem sum_eq_zero_of_ideal_coprime_lem (c : ZetaLSeriesNs6 K)
    (hc : ∀ a : 𝓞 K, a ≠ 0 → IsCoprime (span {a}) c.modulus → c.toFun (span {a}) = 1)
    (hnp : ¬ c.IdealSuppSchemeStruct) {ι : Type*} [Fintype ι] (J : ι → (Ideal (𝓞 K))⁰)
    (matrix_eq_zero_lem_168 : Function.Bijective fun i ↦ ClassGroup.mk0 (J i))
    (hcop : ∀ i, IsCoprime (J i : Ideal (𝓞 K)) c.modulus) :
    ∑ i, (c.toFun (J i))⁻¹ = 0 := by
  classical
  let e := Equiv.ofBijective _ matrix_eq_zero_lem_168
  have key : ∀ I : (Ideal (𝓞 K))⁰, IsCoprime (I : Ideal (𝓞 K)) c.modulus →
      c.toFun I = c.toFun (J (e.symm (ClassGroup.mk0 I))) := by
    intro I hI
    exact witt_subspace_eq_of_ideal_coprime_lem c hc (e.apply_symm_apply (ClassGroup.mk0 I)).symm hI (hcop _)
  obtain ⟨matrixLinearDef_1086, hI0, h_coprime_eq_hyp_2, coeff_ne_zero_of_val_lem⟩ :
      ∃ I : Ideal (𝓞 K), I ≠ ⊥ ∧ IsCoprime I c.modulus ∧ c.toFun I ≠ 1 := by
    unfold ZetaLSeriesNs6.IdealSuppSchemeStruct at hnp
    push Not at hnp
    exact hnp
  have h_mem_hyp_752 : matrixLinearDef_1086 ∈ (Ideal (𝓞 K))⁰ := mem_nonZeroDivisors_of_ne_zero hI0
  let h_ideal_eq_hyp_14 : (Ideal (𝓞 K))⁰ := ⟨matrixLinearDef_1086, h_mem_hyp_752⟩
  have hsum : ∑ i, (c.toFun (J i))⁻¹ = ∑ C : ClassGroup (𝓞 K), (c.toFun (J (e.symm C)))⁻¹ :=
    (e.symm.sum_comp (fun i => (c.toFun (J i))⁻¹)).symm
  have hshift : ∀ C : ClassGroup (𝓞 K), c.toFun (J (e.symm (ClassGroup.mk0 h_ideal_eq_hyp_14 * C))) =
      c.toFun matrixLinearDef_1086 * c.toFun (J (e.symm C)) := by
    intro C
    have mvpoly_poly_tot_deg_le_lem_206 : IsCoprime ((h_ideal_eq_hyp_14 * J (e.symm C) : (Ideal (𝓞 K))⁰) : Ideal (𝓞 K)) c.modulus := by
      rw [Submonoid.coe_mul]
      exact IsCoprime.mul_left h_coprime_eq_hyp_2 (hcop _)
    have h1 := key (h_ideal_eq_hyp_14 * J (e.symm C)) mvpoly_poly_tot_deg_le_lem_206
    have h2 : ClassGroup.mk0 (J (e.symm C)) = C := e.apply_symm_apply C
    rw [map_mul, h2] at h1
    rw [← h1, Submonoid.coe_mul, c.map_mul]
  have hS : ∑ C : ClassGroup (𝓞 K), (c.toFun (J (e.symm C)))⁻¹ =
      (c.toFun matrixLinearDef_1086)⁻¹ * ∑ C : ClassGroup (𝓞 K), (c.toFun (J (e.symm C)))⁻¹ := by
    calc ∑ C : ClassGroup (𝓞 K), (c.toFun (J (e.symm C)))⁻¹
        = ∑ C : ClassGroup (𝓞 K), (c.toFun (J (e.symm (ClassGroup.mk0 h_ideal_eq_hyp_14 * C))))⁻¹ :=
          (Equiv.sum_comp (Equiv.mulLeft (ClassGroup.mk0 h_ideal_eq_hyp_14))
            (fun C => (c.toFun (J (e.symm C)))⁻¹)).symm
      _ = ∑ C : ClassGroup (𝓞 K), (c.toFun matrixLinearDef_1086)⁻¹ * (c.toFun (J (e.symm C)))⁻¹ := by
          refine Finset.sum_congr rfl fun C _ => ?_
          rw [hshift, mul_inv]
      _ = (c.toFun matrixLinearDef_1086)⁻¹ * ∑ C : ClassGroup (𝓞 K), (c.toFun (J (e.symm C)))⁻¹ := by
          rw [Finset.mul_sum]
  have hne' : (c.toFun matrixLinearDef_1086)⁻¹ ≠ 1 := fun h => coeff_ne_zero_of_val_lem (inv_eq_one.1 h)
  rw [hsum]
  have h0 : (1 - (c.toFun matrixLinearDef_1086)⁻¹) * ∑ C : ClassGroup (𝓞 K), (c.toFun (J (e.symm C)))⁻¹ = 0 := by
    rw [sub_mul, one_mul, ← hS, sub_self]
  rcases mul_eq_zero.1 h0 with h | h
  · exact absurd (sub_eq_zero.1 h).symm hne'
  · exact h

end ZetaLSeriesNs44

end Deduction
