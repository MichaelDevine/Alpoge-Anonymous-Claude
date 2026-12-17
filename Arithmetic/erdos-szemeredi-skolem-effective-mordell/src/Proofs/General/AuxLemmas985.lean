import Proofs.Finset.FinsetSum21

namespace aux_sym_5167.AuxNs191.AuxNs380

theorem skolemZerosPeriodic_explicit_internal : SkolemZerosPeriodicInternal skolemPeriod_2 skolemExplicitInternal := fun N M c u0 hc hu => by
  obtain ⟨h0, h⟩ := aux_lem_7030 auxDef_6289 auxDef_9329 aux_lem_15960 aux_lem_19024
    N M c u0 hc hu
  have h1 := AuxNs2861.aux_le_lem_4620 N M
  unfold auxDef_10030 at h1
  have hB : finsetSumDef_49 auxDef_6289 auxDef_9329 N M ≤ skolemExplicitInternal N M :=
    (Nat.le_add_right _ _).trans h1
  exact ⟨h0, fun k k' hk hk' => h k k' (hB.trans_lt hk) (hB.trans_lt hk')⟩

end aux_sym_5167.AuxNs191.AuxNs380
