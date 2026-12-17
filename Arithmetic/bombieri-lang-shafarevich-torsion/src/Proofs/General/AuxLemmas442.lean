import Proofs.General.AuxDefs4
import Proofs.IntermediateField.IntermediateFieldDerivationMvpolyEq5

set_option autoImplicit false

namespace aux_sym_7646

theorem aux_lem_31551 : AuxStruct3 → auxDef_4847 := fun o _ _ E _ _ _ _ _ z hn hz => by
  obtain ⟨d, q, G, hG, hS⟩ := IntermediateFieldDerivationNs37.aux_sym_4531 (E := E) z 0 (hz 0).1
  exact ⟨d, q, G, IntermediateFieldDerivationNs37.aux_sym_425 o.sat o.gen o.aux_sym_9916 o.aux_sym_7306 o.derive z hn hz G hG hS,
    fun h => (hz 0).1 (congrFun h 0), hS⟩

end aux_sym_7646
