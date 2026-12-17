import Proofs.WittVector.WittNumberFieldMvpoly9

namespace aux_sym_5167.aux_sym_10058.AuxStruct12
open aux_sym_10514

theorem aux_lem_10423 : auxDef_4213 := by
  intro ι κ _ _ n s k x r hr
  obtain ⟨i, -, rfl⟩ := List.mem_map.1 hr
  exact (List.length_map _).trans_le <| (List.length_filter_le _ _).trans <| by simp

end aux_sym_5167.aux_sym_10058.AuxStruct12
