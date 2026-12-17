module
public import Proofs.NumberField.NumberFieldMvpolyPoly76

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs6011
open NumberField

theorem aux_lem_21853 : auxDef_1137 := by
  refine ⟨?_, fun b hb h => hb ?_⟩
  · simp [aux_sym_5167.aux_sym_349.aux_sym_7133]
  · have h' : ((b : 𝓞 ℚ) : ℚ) = 0 := by rw [h]; rfl
    exact_mod_cast h'

end aux_sym_5167.AuxNs6011
