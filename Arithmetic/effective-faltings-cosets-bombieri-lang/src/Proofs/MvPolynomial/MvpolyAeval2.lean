module
public import Proofs.NumberField.NumberFieldPlaceMvpoly90
public import Proofs.IntermediateField.IntermediateFieldDerivationMvpoly94
public import Proofs.NumberField.NumberFieldMvpolyFinrankLe45
public import Proofs.NumberField.NumberFieldMvpolyFinrankLe44

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs890
open MvPolynomial aux_sym_7242

theorem aux_sym_3606 : aux_sym_7242 := by
  intro G G' hL h_step_4500 h_step_39162 h_step_39220
  refine ⟨fun h_step_21768 => ?_, fun h_step_21768 => ?_⟩ <;>
  · intro g P T m k N f p q hB hF _ hq F _ _ y hy
    obtain ⟨b, δ, hδ, hD, h_step_4656⟩ := derivation_ne_zero_lem_3 P T hB.1
    have hq' : ∀ i, q * δ ^ m * (f i / δ ^ m) = aeval P.x (p i) := fun i => by
      rw [← hq i]
      field_simp
    first
      | exact finrank_log_le_of_number_field_lem_25 hL h_step_4500 h_step_39162 h_step_39220 h_step_21768 g (aux_sym_1085 P b) T m k N _ p _ hD
          (of_derivation_lem_147 h_step_4656 hB) (of_derivation_lem_165 h_step_4656 hF) hq' F y hy
      | exact finrank_log_le_of_number_field_lem_3 hL h_step_4500 h_step_39162 h_step_39220 h_step_21768 g (aux_sym_1085 P b) T m k N _ p _
          hD
          (of_derivation_lem_147 h_step_4656 hB) (of_derivation_lem_165 h_step_4656 hF) hq' F y hy

end aux_sym_5167.AuxNs890
