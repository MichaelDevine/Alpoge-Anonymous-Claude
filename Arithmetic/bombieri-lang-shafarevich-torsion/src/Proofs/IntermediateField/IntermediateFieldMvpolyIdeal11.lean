import Proofs.IntermediateField.IntermediateFieldDerivationMvpoly59
import Proofs.IntermediateField.IntermediateFieldDerivationMvpolyIff5

set_option autoImplicit false
noncomputable section
namespace AuxNs2186.AuxNs5290
open MvPolynomial IntermediateField Set
open AuxNs5267.aux_sym_2504.J (aux_sym_7980 aux_sym_6832)

theorem aux_sym_882 (aux_sym_5809 : AuxNs2186.auxDef_11003) (aux_sym_7649 : aux_sym_9017.auxDef_12162) : AuxNs2186.auxDef_8046 := by
  intro k K _ _ _ _ fg σ _ _ u D aux_sym_4243 m f pole aux_sym_1573
  obtain ⟨η, q, χ, A, B, i, D', top, h_step_34112, aux_sym_4779, z, q0, aux_sym_1323, aux_sym_9753, aux_sym_2212, e⟩ := pole
  have id := ((aux_sym_5809 k K σ).2 η h_step_34112.tb.1).1 χ z aux_sym_4779
  obtain ⟨O, aux_sym_3308, m1, aux_sym_7974, aux_sym_1112, st⟩ := aux_sym_195 top (o := none) (i := some i) (Option.some_ne_none i).symm (h_step_34112.tb.1.ne_zero i) z
    (fun a p => Ideal.mem_span_singleton.1 (id.le p)) q0 aux_sym_1323 aux_sym_2212
  obtain ⟨w, hw, l⟩ := aux_sym_1573 O ⟨aux_sym_3308, fun c => by simpa using m1 (C c)⟩
  have ch := ((aux_sym_7649 k K fg σ u aux_sym_4243.tb).2 _ D' h_step_34112).2 D aux_sym_4243 w
  have aux_sym_7167 : O.valuation (aux_sym_7980 D' w) ≤ 1 := aux_sym_6832 w fun τ => Finset.prod_le_one' fun b _ => (O.valuation_le_one_iff _).2 (st _ (fun j p => by
    obtain ⟨j, rfl⟩ := Option.ne_none_iff_exists'.1 p
    rw [show D' (τ b) (η (some j)) = _ from h_step_34112.dual (τ b) j]
    split_ifs
    · exact one_mem _
    · exact zero_mem _) _ (hw b))
  have aux_sym_9946 : f * aux_sym_7980 D' u ^ m ∈ O := by
    rw [← O.valuation_le_one_iff, map_mul, map_pow]
    rw [one_mul] at l
    refine (mul_le_mul' l le_rfl).trans ?_
    rw [← mul_pow, ← map_mul, mul_comm, ← ch]
    exact pow_le_one' aux_sym_7167 m
  obtain ⟨aux_sym_3389, aux_sym_8287⟩ := aux_sym_1112 B aux_sym_9753
  refine aux_sym_7974 ?_
  rw [show (η (some i))⁻¹ = aeval η A * (f * aux_sym_7980 D' u ^ m) * (aeval η B)⁻¹ from inv_eq_of_mul_eq_one_right (by
    rw [← mul_assoc, ← mul_assoc, ← mul_assoc, ← e, mul_inv_cancel₀ aux_sym_3389])]
  exact mul_mem (mul_mem (m1 A) aux_sym_9946) aux_sym_8287
end AuxNs2186.AuxNs5290
