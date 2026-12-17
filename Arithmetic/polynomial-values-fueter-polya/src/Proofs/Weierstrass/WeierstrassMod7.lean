module

public import Proofs.Weierstrass.WeierstrassNumberFieldAlgHom

@[expose] public section

namespace AuxNs3019

open WeierstrassCurve

theorem aux_lem_9682 : auxDef_6529 := by
  classical
  intro h_step_23605 h_step_4143 L _ _ W p T hΔ hp hp3 hT
  let f := Algebra.ofId L (AlgebraicClosure L)
  have hT' : addOrderOf (Affine.Point.map (W' := W) f T) = p :=
    (addOrderOf_injective _ (Affine.Point.map_injective (W' := W) f) T).trans hT
  exact h_step_4143 L W p _ (weierstrassFinsetProdDef W p T) hΔ hp hp3 hT' (h_step_23605 L L _ W f p T).symm

end AuxNs3019
