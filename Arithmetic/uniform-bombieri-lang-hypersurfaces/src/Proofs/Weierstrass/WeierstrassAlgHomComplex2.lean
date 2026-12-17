module

public import Proofs.Weierstrass.WeierstrassGaloisIntermediateField15

@[expose] public section

namespace AuxNs3019

open WeierstrassCurve

theorem aux_lem_9867 : auxDef_9196 := by
  classical
  rintro aux_sym_5060 ⟨C, hC⟩
  refine ⟨C, fun F _ _ W p T ρ hΔ hp hp3 hT hρ σ => ?_⟩
  let := σ.toAlgebra
  let ι : AlgebraicClosure F →ₐ[F] ℂ := IsAlgClosed.lift
  have hT' : addOrderOf (Affine.Point.map (W' := W) ι T) = p := by
    rw [addOrderOf_injective _ (Affine.Point.map_injective (W' := W) (f := ι)), hT]
  have h_step_49070 : (W.baseChange ℂ).Δ ≠ 0 := by
    rw [baseChange, map_Δ]
    exact (map_ne_zero_iff _ σ.injective).2 hΔ
  have h_step_28292 : weierstrassFinsetProdDef (W.baseChange ℂ) p (Affine.Point.map (W' := W) ι T) = σ ρ := by
    rw [aux_sym_5060 F (AlgebraicClosure F) ℂ W ι p T, ← hρ, ι.commutes]
    rfl
  have hj : (W.baseChange ℂ).c₄ ^ 3 / (W.baseChange ℂ).Δ = σ (aux_sym_4971 W) := by
    rw [baseChange, map_c₄, map_Δ, aux_sym_4971, map_div₀, map_pow]
    rfl
  have := hC (W.baseChange ℂ) p _ h_step_49070 hp hp3 hT'
  rwa [hj, h_step_28292] at this

end AuxNs3019
