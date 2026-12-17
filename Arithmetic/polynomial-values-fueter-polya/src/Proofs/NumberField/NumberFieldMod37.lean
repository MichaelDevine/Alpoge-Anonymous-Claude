module
public import Proofs.NumberField.NumberFieldFinrankLog11

@[expose] public section

noncomputable section

namespace aux_sym_5167.AuxNs4620

open NumberField IsDedekindDomain Real Module

theorem aux_lem_25136 : auxDef_5077 := by
  intro h_step_23787 h_step_5812 L _ _ N k ρ x x₀ z hρ hx hx₀ hz
  have h := h_step_5812 L k ρ x (auxDef_8720 ρ x \ (auxDef_7956 ρ ∪ auxDef_8720 ρ x₀))
    (fun _ => N / Nat.gcd N (k + 2) * (k + 2).choose 2) hρ hx
    (fun v aux_sym_6589 m hm => h_step_23787 L N k ρ x x₀ z v hρ hx hx₀ hz
      (fun hb => aux_sym_6589.2 (Or.inl hb)) (fun hm₀ => aux_sym_6589.2 (Or.inr hm₀)) aux_sym_6589.1 m hm)
  rw [sumDef_93, mul_comm, finsum_mem_mul]
  simpa only [mul_comm] using h

end aux_sym_5167.AuxNs4620
