module

public import Proofs.AbelianHeights.CorollariesAbelianHeightsStruct68

@[expose] public section

namespace Corollaries

open WeierstrassCurve

variable {F : Type} [Field F] {W : WeierstrassCurve F}

open Classical in
private theorem abelian_heights_lt_lem_26 (T : SchemesCurvesStruct92 W) : schemesCurvesDef_452 W 1 T = T := by
  cases T <;> rfl

open Classical in
private theorem abelian_heights_eq_lem_2160 (σ τ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F)
    (T : SchemesCurvesStruct92 W) : schemesCurvesDef_452 W (σ * τ) T = schemesCurvesDef_452 W σ (schemesCurvesDef_452 W τ T) := by
  cases T <;> rfl

open Classical in
private theorem abelian_heights_mem_of_zmod_lem_4 {p : ℕ} {e : (Fin 2 → ZMod p) →+ SchemesCurvesStruct92 W}
    (he : IsInjZmodEqZeroPred W p e) (σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F)
    (v : Fin 2 → ZMod p) : schemesCurvesDef_452 W σ (e v) ∈ e.range := by
  refine he.2 _ ?_
  have core_arithmetic_eq_lem_15176 : p • v = 0 := by
    ext i
    simp
  rw [← map_nsmul, ← map_nsmul, core_arithmetic_eq_lem_15176, map_zero, map_zero]

theorem abelian_heights_eq_lem_2798 : MatrixPrimeZmodStruct4 := by
  classical
  intro F _ _ W p _ e he
  choose a ha using abelian_heights_mem_of_zmod_lem_4 he
  have hmul (σ τ) (v) : a (σ * τ) v = a σ (a τ v) :=
    he.1 (by rw [ha, abelian_heights_eq_lem_2160, ← ha τ, ← ha σ])
  have matrix_linear_le_lem_796 (v) : a 1 v = v := he.1 (by rw [ha, abelian_heights_lt_lem_26])
  have matrix_linear_le_lem_250 (σ) (v w) : a σ (v + w) = a σ v + a σ w :=
    he.1 (by rw [map_add, ha, ha, ha, map_add, map_add])
  let l σ : (Fin 2 → ZMod p) →ₗ[ZMod p] Fin 2 → ZMod p :=
    (AddMonoidHom.mk' (a σ) (matrix_linear_le_lem_250 σ)).toZModLinearMap p
  let m : (AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) →* Matrix (Fin 2) (Fin 2) (ZMod p) :=
    { toFun σ := LinearMap.toMatrix' (l σ)
      map_one' := by
        rw [← LinearMap.toMatrix'_id]
        exact congrArg _ (LinearMap.ext matrix_linear_le_lem_796)
      map_mul' σ τ := by
        rw [← LinearMap.toMatrix'_comp]
        exact congrArg _ (LinearMap.ext (hmul σ τ)) }
  refine ⟨m.toHomUnits, fun σ v => ?_⟩
  change _ = e ((LinearMap.toMatrix' (l σ)).mulVec v)
  rw [LinearMap.toMatrix'_mulVec]
  exact (ha σ v).symm

end Corollaries
