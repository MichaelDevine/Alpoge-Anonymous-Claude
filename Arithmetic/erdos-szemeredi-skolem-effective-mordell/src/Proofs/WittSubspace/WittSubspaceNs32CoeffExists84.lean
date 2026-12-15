module
public import Proofs.WittSubspace.WittSubspaceNs32PrimeEqPred126

public section

namespace Arithmetic2.CurveReduction.WittSubspaceNs32

open Polynomial

theorem coeff_exists_lem_84 : IsWittSubspaceEqPred28 := by
  intro h_eq_hyp_9320 h_step_hyp_5348 p _ k _ b ρ hρ
  obtain ⟨b₀, hb⟩ : ∃ b₀, b.coeff 0 = b₀ := ⟨_, rfl⟩
  obtain ⟨ρ₀, h_le_hyp_2296⟩ : ∃ ρ₀, ρ.coeff 0 = ρ₀ := ⟨_, rfl⟩
  rw [h_le_hyp_2296] at hρ
  obtain ⟨x, hx⟩ : ∃ x : k[X], C ρ₀⁻¹ * (X - C b₀) = x := ⟨_, rfl⟩
  obtain ⟨mvpoly_poly_coeff_eq_lem_106, hsymm, supp_deg_mem_lem, h_step_hyp_48378, -⟩ := h_eq_hyp_9320 p Fact.out k[X]
  have hcomp : (sumDef_32 p (X - 1 : k[X]) 1).comp x = sumDef_32 p (x - 1) 1 := by
    have h := mvpoly_poly_coeff_eq_lem_106 k[X] (compRingHom x) (X - 1) 1
    simp only [coe_compRingHom_apply] at h
    rwa [sub_comp, X_comp, one_comp] at h
  have nat_deg_eq_of_mvpoly_poly_lem_12 : C ρ₀ * (x - 1) = X - C b₀ - C ρ₀ := by
    rw [← hx, mul_sub, ← mul_assoc, ← C_mul, mul_inv_cancel₀ hρ, C_1, one_mul, mul_one]
  have key : sumDef_32 p (C ρ₀) (C b₀) + sumDef_32 p (X - C b₀ - C ρ₀) (C b₀ + C ρ₀) =
      sumDef_32 p (X - C b₀ - C ρ₀) (C ρ₀) + sumDef_32 p (X - C b₀) (C b₀) := by
    have h := h_step_hyp_48378 (C ρ₀) (C b₀) (X - C b₀ - C ρ₀)
    rwa [add_comm (C ρ₀) (C b₀), sub_add_cancel] at h
  have hC : C (sumDef_32 p b₀ ρ₀) = sumDef_32 p (C ρ₀) (C b₀) := by
    rw [hsymm, ← (h_eq_hyp_9320 p Fact.out k).1 k[X] C]
  unfold coeffWittDef coeffDef_40
  rw [WittVector.add_coeff_zero, (h_step_hyp_5348 p k b ρ).1, hb, h_le_hyp_2296, hx, hcomp, mul_add, ← C_mul,
    mul_div_cancel₀ _ (pow_ne_zero p hρ), C_pow, ← supp_deg_mem_lem, nat_deg_eq_of_mvpoly_poly_lem_12, mul_one, C_add, C_add, hC,
    C_add, sub_add_eq_sub_sub X]
  linear_combination key

end Arithmetic2.CurveReduction.WittSubspaceNs32
