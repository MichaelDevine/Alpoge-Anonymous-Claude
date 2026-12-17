import Proofs.NumberField.NumberFieldPlaceMatrix5

noncomputable section
namespace aux_sym_5167.AuxNs1036
open NumberField Matrix

theorem aux_lem_2393 : auxDef_2858 := by
  intro h_step_17145 h_step_20409 F ι _ _ _ _ n M Φ G w o hG hinj aux_sym_6395 hint hbound
  obtain ⟨τ, hτ, -, h_step_10179⟩ := h_step_17145 F ι n M Φ w hinj aux_sym_6395 hint
  have h_step_12289 := h_step_20409 F n ((Φ w * M).submatrix τ id) w G (hG.trans h_step_10179) hτ
    (fun i k => hint (τ i) k)
  have hpos : 0 < w ((Φ w * M).submatrix τ id).det := FinitePlace.pos_iff.mpr hτ
  calc Real.exp (-o) = (Real.exp o)⁻¹ := Real.exp_neg o
    _ ≤ (w ((Φ w * M).submatrix τ id).det)⁻¹ := inv_anti₀ hpos (hbound τ)
    _ ≤ _ := h_step_12289

end aux_sym_5167.AuxNs1036
