module
public import Proofs.Weierstrass.WeierstrassPolyPowerSeries6

public section

namespace AuxNs3019

open aux_sym_4157

theorem aux_lem_5869 : auxDef_6234 := by
  intro h_step_48755 h_step_54407 W p hp
  have : Fact p.Prime := ⟨hp⟩
  exact ⟨fun h => (h_step_48755 W p h).1, fun h => (h_step_54407 W p h).1⟩

end AuxNs3019
