module
public import Proofs.Measure.MeasureIntermediateFieldNumberField

@[expose] public section

namespace aux_sym_5167.aux_sym_6953

theorem aux_lem_22267 : ringHomComplexDef_68 := by
  intro M L _ i ζ hζ x hx
  have hle : subfieldComplexDef M ≤ i.fieldRange :=
    Subfield.closure_le.mpr (Set.singleton_subset_iff.mpr (RingHom.mem_fieldRange.mpr ⟨ζ, hζ⟩))
  obtain ⟨y, hy⟩ := RingHom.mem_fieldRange.mp (hle hx)
  exact ⟨y, hy⟩

end aux_sym_5167.aux_sym_6953
