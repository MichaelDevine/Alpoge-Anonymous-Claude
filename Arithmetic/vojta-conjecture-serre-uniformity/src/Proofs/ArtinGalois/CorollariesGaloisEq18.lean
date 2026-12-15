module

public import Proofs.AbelianHeights.CorollariesAbelianHeightsStruct68

@[expose] public section

namespace Corollaries

open WeierstrassCurve

theorem galois_eq_lem_18 : IsAbelianHeightsEqPred492 := by
  classical
  intro mvpoly_poly_coeff_eq_lem_106 h_step_hyp_6248 F _ _ W p T hp hT hstab
  have : IsGalois F (AlgebraicClosure F) := IsAlgClosure.isGalois F (AlgebraicClosure F)
  have hfix : ∀ σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F,
      σ (abelianHeightsDef_502 (W.baseChange (AlgebraicClosure F)) p T) =
        abelianHeightsDef_502 (W.baseChange (AlgebraicClosure F)) p T := by
    intro σ
    have h_step_hyp_30152 : addOrderOf (schemesCurvesDef_452 W σ T) = p := by
      rw [addOrderOf_injective _ (Affine.Point.map_injective _) T, hT]
    exact (mvpoly_poly_coeff_eq_lem_106 F _ _ W σ.toAlgHom p T).symm.trans (h_step_hyp_6248 _ _ p _ _ hp hT h_step_hyp_30152 (hstab σ))
  exact IntermediateField.mem_bot.mp ((InfiniteGalois.mem_bot_iff_fixed _).mpr hfix)

end Corollaries
