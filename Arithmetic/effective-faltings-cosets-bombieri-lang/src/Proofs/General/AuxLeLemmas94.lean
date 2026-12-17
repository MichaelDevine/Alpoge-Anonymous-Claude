module
public import Proofs.Topology.PrimeTendstoNhds3

@[expose] public section

namespace aux_sym_5167.AuxNs3164

namespace AuxNs6030

theorem aux_le_lem_1527 (m : ℕ) : {g : ℕ | 1 ≤ g ∧ Squarefree (m + g)}.Nonempty := by
  obtain ⟨p, hmp, hp⟩ := Nat.exists_infinite_primes (m + 1)
  refine ⟨p - m, by omega, ?_⟩
  rw [Nat.add_sub_cancel' (by omega)]
  exact hp.squarefree

theorem aux_le_lem_386 (m : ℕ) : 1 ≤ auxDef_9466 m ∧ Squarefree (m + auxDef_9466 m) :=
  Nat.sInf_mem (aux_le_lem_1527 m)

end AuxNs6030

open AuxNs6030 in
theorem aux_lem_5665 : AuxNs6030 := by
  intro m g hg
  constructor
  · rintro rfl
    refine ⟨(aux_le_lem_386 m).2, fun i hi hig hsq => ?_⟩
    have hle : auxDef_9466 m ≤ i := Nat.sInf_le ⟨hi, hsq⟩
    omega
  · rintro ⟨hsq, hnot⟩
    apply le_antisymm
    · exact Nat.sInf_le (⟨hg, hsq⟩ : g ∈ {g : ℕ | 1 ≤ g ∧ Squarefree (m + g)})
    · by_contra hlt
      rw [not_le] at hlt
      exact hnot _ (aux_le_lem_386 m).1 hlt (aux_le_lem_386 m).2

end aux_sym_5167.AuxNs3164
