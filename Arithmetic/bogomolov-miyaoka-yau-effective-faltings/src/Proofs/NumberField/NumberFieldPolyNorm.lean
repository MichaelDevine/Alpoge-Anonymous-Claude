import Proofs.NumberField.NumberFieldPlacePoly21

noncomputable section

open NumberField Module Polynomial

namespace aux_sym_5167.aux_sym_7962.aux_sym_6479
open aux_sym_279

theorem aux_lem_14733 : auxDef_8674 := by
  rintro aux_sym_9871 d hd ⟨e, rfl⟩
  obtain ⟨B, hB, h⟩ := aux_sym_9871 e (by omega)
  have hB0 : 0 < B := by linarith
  refine ⟨B * (B * 2), fun M => ?_⟩
  obtain ⟨t, f, ht, hm, aux_sym_8921, -, -, aux_sym_8976, aux_sym_10764, α, hα, β, hβ, h_step_21576, hβα⟩ := h (B * M)
  refine ⟨f, hm, aux_sym_8921, le_of_mul_le_mul_left (ht.trans aux_sym_8976) hB0, α, hα, β, hβ, aux_sym_10764.trans ?_⟩
  have h1 : ‖α‖ ≤ 2 * ‖α - β‖ := by linarith [norm_sub_norm_le α β]
  rw [mul_assoc, mul_assoc]
  exact mul_le_mul_of_nonneg_left (h_step_21576.trans (mul_le_mul_of_nonneg_left h1 hB0.le)) hB0.le

end aux_sym_5167.aux_sym_7962.aux_sym_6479
