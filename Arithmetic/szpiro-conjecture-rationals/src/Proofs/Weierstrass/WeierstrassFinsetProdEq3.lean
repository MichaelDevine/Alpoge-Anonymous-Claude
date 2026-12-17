module
public import Proofs.General.AuxLemmas1289

@[expose] public section

namespace AuxNs3019

private theorem prod_eq_of_weierstrass_lem_4 (W : WeierstrassCurve ℤ)
    (h : IsCoprime W.Δ W.c₄) : aux_sym_5228 W = ∏ q ∈ W.Δ.natAbs.primeFactors, q := by
  unfold aux_sym_5228 prodDef_40
  refine Finset.prod_congr rfl fun q hq => ?_
  obtain ⟨hprime, hdvd, -⟩ := Nat.mem_primeFactors.mp hq
  have hnot : ¬ (q : ℤ) ∣ W.c₄ := fun hc => by
    have hunit : IsUnit (q : ℤ) := h.isUnit_of_dvd' (Int.natCast_dvd.mpr hdvd) hc
    have aux_sym_3753 : q = 1 := by simpa using Int.isUnit_iff_natAbs_eq.mp hunit
    exact hprime.one_lt.ne' aux_sym_3753
  simp [hnot]

theorem aux_lem_20771 : auxDef_6531 := by
  intro h_step_39660 K hK h_step_10543 W p hΔ hcop hN hp h_step_39048
  have h_step_28198 : 3 ^ 350 * K ^ 7 ≤ aux_sym_5228 W := by
    rwa [prod_eq_of_weierstrass_lem_4 W hcop]
  obtain ⟨e, ⟨hinj, hrange⟩, h_step_43967⟩ := h_step_39660.2 K hK h_step_10543 W p hΔ hcop h_step_28198 hp h_step_39048
  refine ⟨e, hinj, hrange, fun g => ?_⟩
  obtain ⟨σ, hσ⟩ := h_step_43967 g
  refine ⟨σ.toRingEquiv, fun v => ?_⟩
  rw [← hσ v]
  rfl

end AuxNs3019
