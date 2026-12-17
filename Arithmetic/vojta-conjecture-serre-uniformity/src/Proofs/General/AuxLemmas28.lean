import Proofs.WittVector.WittMvpolyMatrix38
import Proofs.Computability.Computable5

namespace aux_sym_5167.E.AuxNs306

theorem aux_lem_24755 (h1 : auxDef_9069) (h2 : auxDef_12046) (h3 : auxDef_7841) (h4 : auxDef_11722) (h5 : auxDef_3448) :
    auxDef_8966 aux_decl_149 auxDef_1065 auxDef_11609 := by
  intro l
  have hc : ennrealNnrealSumDef 2 4 aux_sym_10311 (auxDef_1065 l) l := h1 2 4 aux_sym_10347 aux_sym_6769 (by norm_num [aux_sym_10347]) (by norm_num [aux_sym_10347, aux_sym_6769]) l
  exact h5 (aux_sym_10311 + 2) (auxDef_1065 l) l _ (h3 aux_sym_10311 (auxDef_1065 l) l (h2 2 3 aux_sym_10311 (auxDef_1065 l) l hc)) (h4 _ _)

theorem aux_lem_920 (h1 : auxDef_9069) (h2 : auxDef_12046) (h3 : auxDef_7841) (h4 : auxDef_11722) (h5 : auxDef_3448) : computableDef_193 :=
  ⟨aux_decl_149, auxDef_1065, auxDef_11609, computable_lem_408, computable_lem_271, aux_lem_24755 h1 h2 h3 h4 h5⟩

end aux_sym_5167.E.AuxNs306
