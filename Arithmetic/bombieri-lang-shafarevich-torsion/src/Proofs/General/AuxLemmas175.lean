import Proofs.IntermediateField.IntermediateFieldMvpolyPoly20
import Proofs.IntermediateField.IntermediateFieldMvpolyRingHomNe
set_option autoImplicit false
namespace AuxNs2186.AuxNs6587

theorem aux_sym_9785 : AuxNs2186.mvpolyAlgHomCoeffDef_2 := by
  intro k K _ _ _ _ fg ι _ _ _ _ τ y h F
  obtain ⟨a1, a2⟩ := intermediate_field_mvpoly_iff_of_prod_lem fg h F (AuxNs2186.aux_sym_225 k y F) rfl
  exact ⟨a1, a2.trans ⟨fun ⟨c, c0, P, p, e⟩ => ⟨_, c, c0, P, ⟨p, rfl⟩, e⟩, fun ⟨_, c, c0, P, p, e⟩ => ⟨c, c0, P, p.1, e⟩⟩⟩

end AuxNs2186.AuxNs6587
