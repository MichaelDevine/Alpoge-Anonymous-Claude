module

public import Proofs.Weierstrass.WeierstrassGaloisIntermediateField15

@[expose] public section

namespace AuxNs3019

open WeierstrassCurve

variable {F : Type} [Field F] {W : WeierstrassCurve F}

open Classical in
private theorem aux_sym_2009 (T : auxDef_4766 W) : aux_sym_5431 W 1 T = T := by
  cases T <;> rfl

open Classical in
private theorem eq_of_alg_hom_lem_199 (σ τ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F)
    (T : auxDef_4766 W) : aux_sym_5431 W (σ * τ) T = aux_sym_5431 W σ (aux_sym_5431 W τ T) := by
  cases T <;> rfl

open Classical in
private theorem mem_of_alg_hom_zmod_lem {p : ℕ} {e : (Fin 2 → ZMod p) →+ auxDef_4766 W}
    (he : weierstrassZmodDef_3 W p e) (σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F)
    (v : Fin 2 → ZMod p) : aux_sym_5431 W σ (e v) ∈ e.range := by
  refine he.2 _ ?_
  have aux_sym_6589 : p • v = 0 := by
    ext i
    simp
  rw [← map_nsmul, ← map_nsmul, aux_sym_6589, map_zero, map_zero]

theorem aux_lem_28867 : weierstrassNumberFieldMatrixDef_6 := by
  classical
  intro F _ _ W p _ e he
  choose a ha using mem_of_alg_hom_zmod_lem he
  have hmul (σ τ) (v) : a (σ * τ) v = a σ (a τ v) :=
    he.1 (by rw [ha, eq_of_alg_hom_lem_199, ← ha τ, ← ha σ])
  have aux_sym_3753 (v) : a 1 v = v := he.1 (by rw [ha, aux_sym_2009])
  have aux_sym_1264 (σ) (v w) : a σ (v + w) = a σ v + a σ w :=
    he.1 (by rw [map_add, ha, ha, ha, map_add, map_add])
  let l σ : (Fin 2 → ZMod p) →ₗ[ZMod p] Fin 2 → ZMod p :=
    (AddMonoidHom.mk' (a σ) (aux_sym_1264 σ)).toZModLinearMap p
  let m : (AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) →* Matrix (Fin 2) (Fin 2) (ZMod p) :=
    { toFun σ := LinearMap.toMatrix' (l σ)
      map_one' := by
        rw [← LinearMap.toMatrix'_id]
        exact congrArg _ (LinearMap.ext aux_sym_3753)
      map_mul' σ τ := by
        rw [← LinearMap.toMatrix'_comp]
        exact congrArg _ (LinearMap.ext (hmul σ τ)) }
  refine ⟨m.toHomUnits, fun σ v => ?_⟩
  change _ = e ((LinearMap.toMatrix' (l σ)).mulVec v)
  rw [LinearMap.toMatrix'_mulVec]
  exact (ha σ v).symm

end AuxNs3019
