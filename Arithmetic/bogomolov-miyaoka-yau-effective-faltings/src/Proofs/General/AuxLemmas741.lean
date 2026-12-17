import Proofs.Computability.Computable30
import Proofs.General.Sum7

namespace aux_sym_5167.AuxNs105.AuxNs2938.AuxNs3168
open aux_sym_5167.V.aux_sym_7037 aux_sym_5167.V.AuxNs1934 aux_sym_5167.AuxNs105.AuxNs2938.AuxNs2937

theorem aux_lem_20474 : auxDef_13743 := by
  intro A hA G' hG
  obtain ⟨h, -, loc, free⟩ := hA
  have l := loc _ fun _ => le_rfl
  have top : ∀ b, (aux_sym_1727^[3] A)^[99 ^ (0 + 1)] b ≤ G' b := fun b => by
    refine ((h.aux_sym_9103 3).aux_sym_1554 (by norm_num) b).trans ?_
    have := hG b
    rwa [Function.iterate_succ_apply'] at this
  exact aux_lem_8265.pole aux_lem_7616.mono aux_sym_6007.ext aux_sym_6007.aux_sym_7738 aux_lem_7616.level _ _ _ _ (aux_decl_543 h 0 top)
    l.1.1 l.2.1 (free _ fun _ => le_rfl) (aux_lem_7759 aux_lem_8265 h loc)

end aux_sym_5167.AuxNs105.AuxNs2938.AuxNs3168
