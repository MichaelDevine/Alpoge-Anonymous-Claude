import Proofs.General.AuxLemmas542
import Proofs.General.AuxLemmas533

namespace aux_sym_7646

theorem aux_decl_185 : AuxNs219 := fun a ha => (aux_lem_293 ha (aux_lem_11968 a ha)).1

theorem aux_lem_2522 : auxDef_86 := aux_decl_185 1 one_pos

theorem aux_lem_30285 (a : ℕ) (ha : 0 < a) : mvpolyAlgHomComplexDef_13 a 0 := (aux_lem_293 ha (aux_lem_11968 a ha)).2

end aux_sym_7646
