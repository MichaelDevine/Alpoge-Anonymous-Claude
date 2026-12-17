module
public import Proofs.Topology.PrimeTendstoNhds3

@[expose] public section

namespace aux_sym_5167.AuxNs3164

theorem aux_lem_2767 : auxDef_14267 := by
  intro m t hm h_step_51110
  obtain ⟨p, hp, hmp, hp2⟩ := Nat.exists_prime_lt_and_le_two_mul m (by omega)
  by_contra hle
  have hsq := h_step_51110 (p - m) (by omega) (by omega)
  rw [show m + (p - m) = p by omega] at hsq
  exact hsq hp.squarefree

end aux_sym_5167.AuxNs3164
