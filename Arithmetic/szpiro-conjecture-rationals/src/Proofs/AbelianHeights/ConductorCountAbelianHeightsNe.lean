module

public import Proofs.WittSubspace.ConductorCountAbelianHeightsNs274

@[expose] public section

namespace Corollaries.ConductorCount

open WeierstrassCurve

private theorem abelian_heights_ne_zero_of_prime_lem_2 {p : ℕ} [Fact p.Prime] {E : WeierstrassCurve ℚ_[p]}
    {W : WeierstrassCurve ℤ_[p]} (hE : E.Δ ≠ 0) (hW : IsModelOf W E) : W.Δ ≠ 0 := by
  obtain ⟨C, hC⟩ := hW
  have h := congrArg WeierstrassCurve.Δ hC
  rw [variableChange_Δ, baseChange, map_Δ] at h
  intro h0
  rw [h0, map_zero] at h
  exact mul_ne_zero (pow_ne_zero _ (Units.ne_zero _)) hE h

theorem abelian_heights_eq_lem_1130 : IsWittSubspaceEqPred750 := by
  intro h_step_hyp_4038 h_step_hyp_44092 p _ E hE W κ hW hκ
  have hbound := h_step_hyp_44092 p W κ (abelian_heights_ne_zero_of_prime_lem_2 hE hW) hκ
  have h_step_hyp_18382 : oggValues E = {W.Δ.valuation + 1 - κ.IsPrimeAbsPropPred4} := by
    ext f
    refine ⟨?_, fun hf => ⟨W, κ, hW, hκ, by rw [Set.mem_singleton_iff.mp hf]; omega⟩⟩
    rintro ⟨W', κ', hW', hκ', hf⟩
    obtain ⟨rfl, core_arithmetic_eq_lem_15176⟩ := h_step_hyp_4038 p E hE W W' κ κ' hW hW' hκ hκ'
    rw [Set.mem_singleton_iff]
    omega
  rw [conductorExponent, h_step_hyp_18382, csInf_singleton]
  omega

end Corollaries.ConductorCount
