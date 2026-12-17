module

public import Proofs.Weierstrass.WeierstrassPrime3

@[expose] public section

namespace AuxNs3019.AuxNs531

open WeierstrassCurve

private theorem ne_zero_of_weierstrass_prime_lem_2 {p : ℕ} [Fact p.Prime] {E : WeierstrassCurve ℚ_[p]}
    {W : WeierstrassCurve ℤ_[p]} (hE : E.Δ ≠ 0) (hW : IsModelOfInternal W E) : W.Δ ≠ 0 := by
  obtain ⟨C, hC⟩ := hW
  have h := congrArg WeierstrassCurve.Δ hC
  rw [variableChange_Δ, baseChange, map_Δ] at h
  intro h0
  rw [h0, map_zero] at h
  exact mul_ne_zero (pow_ne_zero _ (Units.ne_zero _)) hE h

theorem aux_lem_11509 : auxDef_6453 := by
  intro h_step_3556 h_step_38945 p _ E hE W κ hW hκ
  have hbound := h_step_38945 p W κ (ne_zero_of_weierstrass_prime_lem_2 hE hW) hκ
  have h_step_16246 : oggValues_2 E = {W.Δ.valuation + 1 - κ.auxDef_7558} := by
    ext f
    refine ⟨?_, fun hf => ⟨W, κ, hW, hκ, by rw [Set.mem_singleton_iff.mp hf]; omega⟩⟩
    rintro ⟨W', κ', hW', hκ', hf⟩
    obtain ⟨rfl, aux_sym_6589⟩ := h_step_3556 p E hE W W' κ κ' hW hW' hκ hκ'
    rw [Set.mem_singleton_iff]
    omega
  rw [conductorExponentInternal, h_step_16246, csInf_singleton]
  omega

end AuxNs3019.AuxNs531
