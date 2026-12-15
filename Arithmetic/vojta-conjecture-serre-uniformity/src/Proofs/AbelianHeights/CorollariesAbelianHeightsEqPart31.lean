module

public import Proofs.AbelianHeights.CorollariesAbelianHeights466

@[expose] public section

namespace Corollaries

open WeierstrassCurve

theorem abelian_heights_eq_lem_970 : IsAbelianHeightsEqPred562 := by
  classical
  intro h_step_hyp_26678 h_step_hyp_4726 L _ _ W p T hΔ hp hp3 hT
  let f := Algebra.ofId L (AlgebraicClosure L)
  have hT' : addOrderOf (Affine.Point.map (W' := W) f T) = p :=
    (addOrderOf_injective _ (Affine.Point.map_injective (W' := W) f) T).trans hT
  exact h_step_hyp_4726 L W p _ (abelianHeightsDef_502 W p T) hΔ hp hp3 hT' (h_step_hyp_26678 L L _ W f p T).symm

end Corollaries
