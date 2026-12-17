import Proofs.IntermediateField.IntermediateFieldDerivationMvpoly19
import Proofs.IntermediateField.IntermediateFieldDerivationMatrixMem

set_option autoImplicit false
noncomputable section
namespace aux_sym_9017.AuxNs2641
open Submodule Set AuxNs3602
theorem aux_sym_3015 : aux_sym_9017.auxDef_6503 := by
  intro Ω R _ _ _ _ M x θ aux_sym_517 x1 top τ _ δ V ρ hδ fg
  have o : 1 ∈ aux_sym_251 Ω x := subset_span x1
  obtain ⟨c, d, d0, d1, h⟩ := aux_sym_4865 x rfl o top aux_sym_517 δ hδ fg
  refine ⟨3 * c * ρ, d ^ (3 * (ρ - 0)), pow_ne_zero _ d0, fun l => ⟨fun i => (aux_sym_251 Ω x ^ (3 * c * i)).map (LinearMap.mulLeft Ω (θ ^ l * d ^ (3 * (ρ - i)))), ?_, ?_, 1, aux_sym_9003 o _, mul_one _⟩⟩
  · rintro i hi v aux_sym_6589 _ ⟨u, hu, rfl⟩
    have e1 : 3 * (ρ - i) = 3 * (ρ - (i + 1)) + 3 := by omega
    have := h l (3 * (ρ - (i + 1))) (3 * c * i) v aux_sym_6589 u hu
    rw [← e1, ← Nat.mul_succ] at this
    exact this
  · rintro i hi _ ⟨u, hu, rfl⟩
    obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hi
    have := Submodule.mul_mem_mul (mem_span_singleton_self (R := Ω) (θ ^ l)) (aux_sym_1403 o (aux_decl_370 (pm d1 (3 * (i + t - i))) hu) (j := 3 * c * (i + t)) (by rw [Nat.add_sub_cancel_left]; exact le_of_eq (by ring)))
    rw [← mul_assoc] at this
    exact this
end aux_sym_9017.AuxNs2641
