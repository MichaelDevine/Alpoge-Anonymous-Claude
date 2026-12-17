import Proofs.IntermediateField.IntermediateFieldMvpolyComplex3
import Proofs.IntermediateField.IntermediateFieldMvpolyIdeal12
set_option autoImplicit false

theorem AuxNs2186.AuxNs2015.aux_lem_1923 (aux_sym_3549 : aux_sym_4033.aux_sym_7037.computableDef_20) : AuxNs2186.auxDef_5321 := fun cmp aux_sym_3790 μ aux_sym_1713 => by
  obtain ⟨G, cG, h⟩ := AuxNs2186.AuxNs2488.aux_lem_30253 aux_sym_3549 cmp aux_sym_3790 aux_sym_1713
  refine ⟨G, cG, fun k _ _ _ σ N l t ht K hK X aux_sym_8599 => ?_⟩
  obtain ⟨𝒵, aux_sym_7014, aux_sym_619, aux_sym_2634⟩ := h k σ N l t ht K hK X aux_sym_8599
  exact ⟨𝒵, aux_sym_7014, aux_sym_619, fun Z m => ⟨(aux_sym_2634 Z m).1, (aux_sym_2634 Z m).2.imp fun _ q => ⟨q.2.1, q.1, q.2.2⟩⟩⟩
