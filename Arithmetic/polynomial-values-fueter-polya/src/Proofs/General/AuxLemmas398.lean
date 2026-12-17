import Proofs.General.AuxLemmas296

namespace aux_sym_5167.E.aux_sym_96.aux_sym_8188.AuxNs3095
open aux_sym_5167.E aux_sym_5167.E.aux_sym_96

theorem aux_sym_8057 : AuxNs3095 := by
  intro A d n S σ _ _ a
  refine ⟨fun P hP E g hU => (S.aux_sym_9699 P hP).aux_sym_2144 E a g hU, fun P hP E g hU => ?_⟩
  obtain ⟨κ₁, l, hz⟩ := (S.exact P hP).zeta
  exact hz.aux_sym_2144 E a g hU

theorem aux_lem_18796 : auxDef_13643 := fun _ _ => aux_sym_8057

end aux_sym_5167.E.aux_sym_96.aux_sym_8188.AuxNs3095
