import Proofs.Measure.MeasurableMeasureIntegral42

noncomputable section

open NumberField Module
open scoped LaurentSeries

namespace aux_sym_5167.aux_sym_7962.AuxNs5246

private theorem of_number_field_laurent_lem_2 {F : Type} [Field F] [NumberField F] {m : ℕ} {A : Subalgebra F F⸨X⸩} {h h' : ℝ}
    (hh : FormsLe2 m A h) (hle : h ≤ h') : FormsLe2 m A h' :=
  fun η θ hη hθ hfin => (hh η θ hη hθ hfin).trans hle

theorem aux_lem_28599 : auxDef_11195 := by
  intro h_step_39148 h_step_5138 g r ε B hg h_step_39162 F E _ _ _ _ _ hr A S hA hS m hm
  obtain ⟨h_step_45314, h_step_13691⟩ := h_step_39148 F E g A
    ((1 + ε) * (primeSum_2 (S : Set (FinitePlace F)) + Real.log |(NumberField.discr F : ℝ)|) + B) ⟨hA.2.1, hA.2.2⟩
  refine of_number_field_laurent_lem_2 (h_step_5138 E g m (aux_sym_383 A E) _ hg hm h_step_45314 (h_step_13691 (h_step_39162 F hr A S hA hS))) ?_
  have hr' : (finrank ℚ F : ℝ) ≤ r := by exact_mod_cast hr
  have h_step_7012 : (finrank ℚ E : ℝ) = finrank ℚ F * finrank F E := by
    exact_mod_cast (Module.finrank_mul_finrank ℚ F E).symm
  have h0 : 0 ≤ (m : ℝ) * finrank F E := by positivity
  rw [h_step_7012]
  nlinarith [mul_le_mul_of_nonneg_left hr' h0]

end aux_sym_5167.aux_sym_7962.AuxNs5246
