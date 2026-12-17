import Proofs.WittVector.WittMvpolyMatrix4

noncomputable section
namespace aux_sym_5167.AuxNs1036
open aux_sym_4249.AuxNs4096.aux_sym_9450 aux_sym_5167.V aux_sym_5167.V.AuxNs391

theorem aux_lem_797 : primeDef_176 := by
  intro p _ m K ι _ _ Q D k k' e ε N hk hQ
  obtain ⟨R, hR, aux_sym_4336⟩ := hQ
  refine ⟨R, aux_sym_6919.2 fun a ha => (aux_sym_6919.1 hR a ha).trans (by exact_mod_cast hk), aux_sym_4336⟩

end aux_sym_5167.AuxNs1036
