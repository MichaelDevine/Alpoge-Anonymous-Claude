module

public import Proofs.ArtinGalois.AbelianHeightsNs352ArtinGalois574

@[expose] public section

namespace Corollaries.AbelianHeightsNs352

open WeierstrassCurve

theorem abelian_heights_eq_lem_1094 : IsArtinGaloisEqPred248 := by
  classical
  intro mvpoly_poly_coeff_eq_lem_106 C hC F _ _ W p T ρ hΔ hp hp3 hT hρ σ
  let := σ.toAlgebra
  let ι : AlgebraicClosure F →ₐ[F] ℂ := IsAlgClosed.lift
  have hT' : addOrderOf (Affine.Point.map (W' := W) ι T) = p := by
    rw [addOrderOf_injective _ (Affine.Point.map_injective (W' := W) (f := ι)), hT]
  have h_step_hyp_55418 : (W.baseChange ℂ).Δ ≠ 0 := by
    rw [baseChange, map_Δ]
    exact (map_ne_zero_iff _ σ.injective).2 hΔ
  have h_eq_hyp_4880 : abelianHeightsDef_502 (W.baseChange ℂ) p (Affine.Point.map (W' := W) ι T) = σ ρ := by
    rw [mvpoly_poly_coeff_eq_lem_106 F (AlgebraicClosure F) ℂ W ι p T, ← hρ, ι.commutes]
    rfl
  have hj : (W.baseChange ℂ).c₄ ^ 3 / (W.baseChange ℂ).Δ = σ (jInv W) := by
    rw [baseChange, map_c₄, map_Δ, jInv, map_div₀, map_pow]
    rfl
  have := hC (W.baseChange ℂ) p _ h_step_hyp_55418 hp hp3 hT'
  rwa [hj, h_eq_hyp_4880] at this

end Corollaries.AbelianHeightsNs352
