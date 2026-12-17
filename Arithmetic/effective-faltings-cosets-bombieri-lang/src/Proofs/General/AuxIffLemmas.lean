module
public import Proofs.General.Sqrt3

@[expose] public section

namespace aux_sym_5167.AuxNs3164.AuxNs3439

private theorem aux_iff_lem_378 (z n : ℕ) :
    primeDef_179 z (n + z.factorial ^ 2) ↔ primeDef_179 z n := by
  unfold primeDef_179
  refine forall_congr' fun p => forall_congr' fun hp => forall_congr' fun hpz => ?_
  have h : p ^ 2 ∣ z.factorial ^ 2 := pow_dvd_pow_of_dvd (Nat.dvd_factorial hp.pos hpz) 2
  rw [Nat.dvd_add_left h]

theorem aux_lem_9429 : auxDef_8196 := by
  intro z g m
  have e : ∀ i, m + z.factorial ^ 2 + i = m + i + z.factorial ^ 2 := fun i => by ring
  simp only [auxDef_7945, e, aux_iff_lem_378]

end aux_sym_5167.AuxNs3164.AuxNs3439
