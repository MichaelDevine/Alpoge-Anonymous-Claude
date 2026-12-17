import Proofs.IntermediateField.IntermediateFieldSubmoduleRingHom2
import Proofs.IntermediateField.IntermediateFieldValuationMvpoly29
set_option autoImplicit false

namespace aux_sym_9017.AuxNs1453

theorem aux_lem_15456 : aux_sym_9017.auxDef_10771 := fun aux_sym_1466 sub down lift _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ φ _ fg aux_sym_3823 aux_sym_3308 sj lo c r gt =>
  aux_sym_3262 φ sj c aux_sym_1466 sub down lift fg aux_sym_3823 aux_sym_3308 lo r gt
theorem aux_lem_5298 : aux_sym_9017.auxDef_2205 := by
  intro sub aux_sym_3262 k Ω R _ _ _ _ _ _ _ _ fg tr O S _ _ φ sj lo c ⟨t, ht⟩ aux_sym_7125 gt
  obtain ⟨-, n, w, -, -, -, aux_sym_2567, -⟩ := id gt
  obtain ⟨u, y, bu, aux_sym_3308⟩ := alg_hom_exists_lem_4 φ sj c lo tr ht aux_sym_7125 aux_sym_2567
  exact aux_sym_3262 k Ω R S Unit (Fin n) u y () O φ (fun j => (j.2 rfl).elim) fg bu aux_sym_3308 sj lo c (fun j => (j.2 rfl).elim) (ext sub _ gt)

end aux_sym_9017.AuxNs1453
