module
public import Proofs.WittVector.WittNumberFieldPlace9

public section

namespace aux_sym_5167.aux_sym_3096.AuxNs150

open Polynomial

theorem aux_lem_29616 : auxDef_530 := by
  intro h_step_53332 h_step_4702 p _ k _ b ρ hρ
  obtain ⟨b₀, hb⟩ : ∃ b₀, b.coeff 0 = b₀ := ⟨_, rfl⟩
  obtain ⟨ρ₀, h_step_8417⟩ : ∃ ρ₀, ρ.coeff 0 = ρ₀ := ⟨_, rfl⟩
  rw [h_step_8417] at hρ
  obtain ⟨x, hx⟩ : ∃ x : k[X], C ρ₀⁻¹ * (X - C b₀) = x := ⟨_, rfl⟩
  obtain ⟨aux_sym_5060, hsymm, aux_sym_2955, h_step_42802, -⟩ := h_step_53332 p Fact.out k[X]
  have hcomp : (aux_decl_454 p (X - 1 : k[X]) 1).comp x = aux_decl_454 p (x - 1) 1 := by
    have h := aux_sym_5060 k[X] (compRingHom x) (X - 1) 1
    simp only [coe_compRingHom_apply] at h
    rwa [sub_comp, X_comp, one_comp] at h
  have aux_sym_3318 : C ρ₀ * (x - 1) = X - C b₀ - C ρ₀ := by
    rw [← hx, mul_sub, ← mul_assoc, ← C_mul, mul_inv_cancel₀ hρ, C_1, one_mul, mul_one]
  have key : aux_decl_454 p (C ρ₀) (C b₀) + aux_decl_454 p (X - C b₀ - C ρ₀) (C b₀ + C ρ₀) =
      aux_decl_454 p (X - C b₀ - C ρ₀) (C ρ₀) + aux_decl_454 p (X - C b₀) (C b₀) := by
    have h := h_step_42802 (C ρ₀) (C b₀) (X - C b₀ - C ρ₀)
    rwa [add_comm (C ρ₀) (C b₀), sub_add_cancel] at h
  have hC : C (aux_decl_454 p b₀ ρ₀) = aux_decl_454 p (C ρ₀) (C b₀) := by
    rw [hsymm, ← (h_step_53332 p Fact.out k).1 k[X] C]
  unfold wittPolyCoeffDef coeffDef_21
  rw [WittVector.add_coeff_zero, (h_step_4702 p k b ρ).1, hb, h_step_8417, hx, hcomp, mul_add, ← C_mul,
    mul_div_cancel₀ _ (pow_ne_zero p hρ), C_pow, ← aux_sym_2955, aux_sym_3318, mul_one, C_add, C_add, hC,
    C_add, sub_add_eq_sub_sub X]
  linear_combination key

end aux_sym_5167.aux_sym_3096.AuxNs150
