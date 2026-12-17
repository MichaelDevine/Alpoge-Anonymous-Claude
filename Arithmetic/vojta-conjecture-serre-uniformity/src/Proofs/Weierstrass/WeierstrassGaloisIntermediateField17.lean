module

public import Proofs.Weierstrass.WeierstrassGaloisIntermediateField15

@[expose] public section

namespace AuxNs3019

open WeierstrassCurve

theorem aux_lem_30688 : auxDef_5691 := by
  classical
  intro aux_sym_5060 h_step_5457 F _ _ W p T hp hT hstab
  have : IsGalois F (AlgebraicClosure F) := IsAlgClosure.isGalois F (AlgebraicClosure F)
  have hfix : ∀ σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F,
      σ (weierstrassFinsetProdDef (W.baseChange (AlgebraicClosure F)) p T) =
        weierstrassFinsetProdDef (W.baseChange (AlgebraicClosure F)) p T := by
    intro σ
    have h_step_26621 : addOrderOf (aux_sym_5431 W σ T) = p := by
      rw [addOrderOf_injective _ (Affine.Point.map_injective _) T, hT]
    exact (aux_sym_5060 F _ _ W σ.toAlgHom p T).symm.trans (h_step_5457 _ _ p _ _ hp hT h_step_26621 (hstab σ))
  exact IntermediateField.mem_bot.mp ((InfiniteGalois.mem_bot_iff_fixed _).mpr hfix)

end AuxNs3019
