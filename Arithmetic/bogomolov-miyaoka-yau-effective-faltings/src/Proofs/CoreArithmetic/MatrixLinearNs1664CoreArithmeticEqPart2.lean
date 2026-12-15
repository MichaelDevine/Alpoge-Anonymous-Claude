import Proofs.WittSubspace.MatrixLinearNs1664MvpolyPolyAbs

noncomputable section

open NumberField Module Polynomial

namespace Arithmetic2.MilnorWood.MatrixLinearNs1664
open MatrixLinearNs110

theorem core_arithmetic_eq_lem_11388 : IsWittSubspaceEqPred978 := by
  rintro sumDef_588 d hd ⟨e, rfl⟩
  obtain ⟨B, hB, h⟩ := sumDef_588 e (by omega)
  have hB0 : 0 < B := by linarith
  refine ⟨B * (B * 2), fun M => ?_⟩
  obtain ⟨t, f, ht, hm, IsPolyCoeffNatDegLePred6, -, -, polynomial_rings_le_of_mvpoly_poly_lem_152, mvpoly_poly_ideal_exists_lem_42, α, hα, β, hβ, h_step_hyp_24346, hβα⟩ := h (B * M)
  refine ⟨f, hm, IsPolyCoeffNatDegLePred6, le_of_mul_le_mul_left (ht.trans polynomial_rings_le_of_mvpoly_poly_lem_152) hB0, α, hα, β, hβ, mvpoly_poly_ideal_exists_lem_42.trans ?_⟩
  have h1 : ‖α‖ ≤ 2 * ‖α - β‖ := by linarith [norm_sub_norm_le α β]
  rw [mul_assoc, mul_assoc]
  exact mul_le_mul_of_nonneg_left (h_step_hyp_24346.trans (mul_le_mul_of_nonneg_left h1 hB0.le)) hB0.le

end Arithmetic2.MilnorWood.MatrixLinearNs1664
