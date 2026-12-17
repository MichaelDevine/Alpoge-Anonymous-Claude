module
public import Proofs.Topology.TendstoNhdsFilter16

public section

namespace aux_sym_5167.AuxNs3164.AuxNs3439

theorem aux_lem_2462 : auxDef_12182 := by
  intro h_step_51110 m hm
  obtain ⟨i, hi, aux_sym_6739, hsq⟩ : ∃ i, 1 ≤ i ∧ i ≤ m ∧ Squarefree (m + i) := by
    by_contra h
    push Not at h
    exact lt_irrefl m (h_step_51110 m m hm h)
  have hmem : i ∈ {g : ℕ | 1 ≤ g ∧ Squarefree (m + g)} := ⟨hi, hsq⟩
  unfold auxDef_9466
  exact ⟨(Nat.sInf_mem ⟨i, hmem⟩).1, (Nat.sInf_le hmem).trans aux_sym_6739⟩

end aux_sym_5167.AuxNs3164.AuxNs3439
