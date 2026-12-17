import Proofs.NumberField.NumberFieldPlaceLaurent8

noncomputable section

open NumberField Module
open scoped LaurentSeries

namespace aux_sym_5167.aux_sym_7962.AuxNs3697.AuxNs157

private theorem of_number_field_laurent_lem {F : Type} [Field F] [NumberField F] {n m : ℕ} {A : Subalgebra F F⸨X⸩}
    {χ : Fin n → A →ₐ[F] F} {h h' : ℝ} (hh : PolarFormsLe2 m χ h) (hle : h ≤ h') : PolarFormsLe2 m χ h' :=
  fun η θ hη hθ hfin => (hh η θ hη hθ hfin).trans hle

theorem aux_lem_6277 : auxDef_947 := by
  intro h_step_39148 h_step_14012 g n r ε B hg h_step_39162 F E _ _ _ _ _ hr A χ S hA hχ hS
  obtain ⟨h_step_45314, χ', h_step_44515, h_step_13691⟩ := h_step_39148 F E g n A χ ⟨hA.2.1, hA.2.2⟩
  refine ⟨χ', h_step_44515, fun m hm => ?_⟩
  refine of_number_field_laurent_lem (h_step_14012 E g n m (aux_sym_383 A E) χ' _ hg hm h_step_45314 (h_step_13691 _ (h_step_39162 F hr A χ S hA hχ hS))) ?_
  have hr' : (finrank ℚ F : ℝ) ≤ r := by exact_mod_cast hr
  have h_step_7012 : (finrank ℚ E : ℝ) = finrank ℚ F * finrank F E := by
    exact_mod_cast (Module.finrank_mul_finrank ℚ F E).symm
  have h0 : 0 ≤ (m : ℝ) * finrank F E := by positivity
  rw [h_step_7012]
  nlinarith [mul_le_mul_of_nonneg_left hr' h0]

end aux_sym_5167.aux_sym_7962.AuxNs3697.AuxNs157
