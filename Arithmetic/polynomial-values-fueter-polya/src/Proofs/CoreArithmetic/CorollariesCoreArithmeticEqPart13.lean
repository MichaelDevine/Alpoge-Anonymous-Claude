module
public import Proofs.AbelianHeights.CorollariesAbelianHeights192Part2
public import Proofs.CoreArithmetic.ModularFormProd140

@[expose] public section

namespace Corollaries

open UpperHalfPlane Real Complex Filter Topology
open scoped MatrixGroups

theorem core_arithmetic_eq_lem_14348 : IsAbelianHeightsExistsPred18 := by
  obtain ⟨c, hc0, -, hc⟩ := ModularForm.has_sum_prop_lem
  refine ⟨c, hc0, ?_, fun τ => ?_⟩
  · exact ((ModularFormClass.holo ModularForm.E₄).pow 3).div CuspForm.discriminant.holo'
      ModularForm.discriminant_ne_zero
  · simpa [pow_one, discrMatrixDef, ModularForm.discrDef_10] using hc τ

end Corollaries
