import Proofs.Computability.Computable30
import Proofs.General.Sum7

namespace aux_sym_5167.AuxNs105.AuxNs2938.AuxNs3168
open aux_sym_5167.V.aux_sym_7037

theorem aux_lem_31956 : auxDef_7963 := by
  intro A hA G' hG'
  exact aux_sym_5167.AuxNs105.AuxNs2938.AuxNs2937.aux_lem_7616.aux_sym_9085 A G'
    ⟨hA.1, fun b => (hA.1.aux_sym_1554 (i := 1) (by norm_num) b).trans (hG' b)⟩

end aux_sym_5167.AuxNs105.AuxNs2938.AuxNs3168
