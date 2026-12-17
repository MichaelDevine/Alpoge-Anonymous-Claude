import Proofs.General.Log16
import Proofs.General.AuxLemmas1213
import Proofs.General.LogLe27

namespace aux_sym_5167.AuxNs2703
open aux_sym_5167.V aux_sym_5167.AuxNs5494

theorem aux_lem_5549 : logDef_63 := by
  have h := aux_lem_21642 aux_sym_7389 _ _ log_lem_19
  beta_reduce at h
  have closed := (aux_lem_11322 (aux_lem_16492 aux_lem_293.aux_sym_6031)).2
  unfold aux_decl_761 at closed
  exact closed h

theorem aux_lem_11649 : sheafNumberFieldFinrankDef_3 := (aux_lem_8423 aux_sym_7389).2.2 aux_lem_5549

theorem aux_le_lem_2275 (g j : ℕ) : AuxNs1303.auxDef_10831 g j ≤ AuxNs1303.auxDef_7953 g j :=
  aux_lem_13980 aux_lem_293.aux_sym_6031 g j

end aux_sym_5167.AuxNs2703
