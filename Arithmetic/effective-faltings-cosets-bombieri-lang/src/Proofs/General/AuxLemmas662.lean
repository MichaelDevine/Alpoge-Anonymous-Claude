module
public import Proofs.General.AuxLemmas232
public import Proofs.NumberField.NumberFieldMvpolyFinrankLe16
public import Proofs.General.AuxLeLemmas21
public import Proofs.NumberField.NumberFieldMvpolyPolyLe18

@[expose] public section

namespace aux_sym_5167.AuxNs105.AuxNs2938.AuxNs3168
open aux_sym_5167.V.aux_sym_7037

theorem aux_lem_15002 : auxDef_8793 := by
  intro G hG _ H hH
  have hK : aux_sym_8606 (aux_sym_1727^[7] G) := hG.aux_sym_9103 7
  have hM : Lift (aux_sym_1727^[7] G) (aux_sym_1727^[7] G)^[99] := ⟨hK, fun _ => le_rfl⟩
  refine aux_sym_5167.V.aux_sym_388.AuxNs3439.aux_sym_7185 _ H ⟨hK.iterate (by norm_num), fun b => ?_⟩ (aux_lem_5177 _ _ hM)
  rw [← Function.iterate_mul]
  refine (hK.aux_sym_1554 (i := 2) (by norm_num) b).trans ?_
  have h_step_21241 : aux_sym_1727^[8] G b = aux_sym_1727 (aux_sym_1727^[7] G) b := by rw [Function.iterate_succ_apply']
  exact h_step_21241 ▸ hH b

end aux_sym_5167.AuxNs105.AuxNs2938.AuxNs3168
