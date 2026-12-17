import Proofs.Computability.Computable30
import Proofs.General.Sum7

namespace aux_sym_5167.AuxNs105.AuxNs2938.AuxNs3168
open aux_sym_5167.V.aux_sym_7037 aux_sym_5167.V.AuxNs1934

theorem aux_lem_10199 : auxDef_13681 := by
  intro A hA G hG h_step_48755 G' hG'
  have loc : aux_sym_141 G := hA.2.2.1 G hG
  have level := AuxNs2937.aux_lem_8265.level G (aux_sym_1727 G) ⟨h_step_48755, fun _ => le_rfl⟩ loc.2.2.1 loc.2.2.2.1
  exact AuxNs2937.aux_lem_8265.adjoin G (aux_sym_1727 G) G' ⟨h_step_48755.aux_sym_1727, hG'⟩ level

end aux_sym_5167.AuxNs105.AuxNs2938.AuxNs3168
