module
public import Proofs.AbelianHeights.CorollariesAbelianHeightsEqPart81

public section

namespace Corollaries

open AbcStatement

theorem prime_eq_lem_44 : IsAbelianHeightsEqPred538 := by
  intro h_step_hyp_55074 h_step_hyp_61488 W p hp
  have : Fact p.Prime := ⟨hp⟩
  exact ⟨fun h => (h_step_hyp_55074 W p h).1, fun h => (h_step_hyp_61488 W p h).1⟩

end Corollaries
