module
public import Proofs.Polynomial.PolyZmodPrime3

public section

namespace AuxNs3019

open aux_sym_4157

theorem aux_lem_20958 : auxDef_3588 := by
  intro h_step_3470
  refine ⟨fun H ε hε => ?_, fun H ε hε => ?_⟩
  · obtain ⟨K, hK⟩ := H ε hε
    refine ⟨K, fun a b c ha hb hc hab => ?_⟩
    rw [← h_step_3470]
    exact hK a b c ha hb hab hc
  · obtain ⟨K, hK⟩ := H ε hε
    refine ⟨K, fun a b c ha hb hab hc => ?_⟩
    rw [h_step_3470]
    exact hK a b c ha hb hc hab

end AuxNs3019
