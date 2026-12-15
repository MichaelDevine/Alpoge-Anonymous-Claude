module
public import Proofs.ArtinGalois.ConvexMeasureNs62FinrankPrimeStruct12

@[expose] public section

namespace Corollaries.ConvexMeasureNs62

open Corollaries AbcStatement NumberField Module Matrix
open scoped MatrixGroups Classical

variable {F : Type} [Field F] {p : ℕ} [Fact p.Prime] {W : WeierstrassCurve F}
  {e : (Fin 2 → ZMod p) →+ SchemesCurvesStruct92 W}

lemma abelian_heights_eq_zero_of_zmod_lem (v : Fin 2 → ZMod p) : p • v = 0 := by
  ext i
  simp [nsmul_eq_mul]

lemma abelian_heights_lt_lem_34 (P : SchemesCurvesStruct92 W) : schemesCurvesDef_452 W 1 P = P := by
  cases P <;> rfl

lemma abelian_heights_eq_lem_1180 (σ τ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) (P : SchemesCurvesStruct92 W) :
    schemesCurvesDef_452 W (σ * τ) P = schemesCurvesDef_452 W σ (schemesCurvesDef_452 W τ P) := by
  cases P <;> rfl

lemma abelian_heights_mem_of_zmod_lem_4 (he : IsInjZmodEqZeroPred W p e)
    (σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) (v : Fin 2 → ZMod p) :
    schemesCurvesDef_452 W σ (e v) ∈ e.range :=
  he.2 _ (by rw [← map_nsmul, ← map_nsmul, abelian_heights_eq_zero_of_zmod_lem, map_zero, map_zero])

noncomputable def matrixLinearDef_220 (he : IsInjZmodEqZeroPred W p e)
    (σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) (v : Fin 2 → ZMod p) : Fin 2 → ZMod p :=
  (AddMonoidHom.mem_range.mp (abelian_heights_mem_of_zmod_lem_4 he σ v)).choose

lemma abelian_heights_eq_of_zmod_lem_40 (he : IsInjZmodEqZeroPred W p e)
    (σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) (v : Fin 2 → ZMod p) :
    e (matrixLinearDef_220 he σ v) = schemesCurvesDef_452 W σ (e v) :=
  (AddMonoidHom.mem_range.mp (abelian_heights_mem_of_zmod_lem_4 he σ v)).choose_spec

noncomputable def zmodDef_294 (he : IsInjZmodEqZeroPred W p e)
    (σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) : (Fin 2 → ZMod p) →+ (Fin 2 → ZMod p) where
  toFun := matrixLinearDef_220 he σ
  map_zero' := he.1 (by simp [abelian_heights_eq_of_zmod_lem_40])
  map_add' v w := he.1 (by simp [abelian_heights_eq_of_zmod_lem_40])

noncomputable def matrixZmodDef_22 (he : IsInjZmodEqZeroPred W p e)
    (σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) : Matrix (Fin 2) (Fin 2) (ZMod p) :=
  LinearMap.toMatrix' ((zmodDef_294 he σ).toZModLinearMap p)

lemma abelian_heights_eq_of_zmod_lem_38 (he : IsInjZmodEqZeroPred W p e)
    (σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) (v : Fin 2 → ZMod p) :
    schemesCurvesDef_452 W σ (e v) = e (matrixZmodDef_22 he σ *ᵥ v) := by
  rw [matrixZmodDef_22, LinearMap.toMatrix'_mulVec]
  exact (abelian_heights_eq_of_zmod_lem_40 he σ v).symm

lemma abelian_heights_eq_of_matrix_zmod_lem_4 (he : IsInjZmodEqZeroPred W p e)
    {σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F} {A : Matrix (Fin 2) (Fin 2) (ZMod p)}
    (h : ∀ v, schemesCurvesDef_452 W σ (e v) = e (A *ᵥ v)) : matrixZmodDef_22 he σ = A :=
  Matrix.toLin'.injective <| LinearMap.ext fun v => by
    rw [Matrix.toLin'_apply, Matrix.toLin'_apply]
    exact he.1 (by rw [← abelian_heights_eq_of_zmod_lem_38, h])

noncomputable def matrixZmodDef_14 (he : IsInjZmodEqZeroPred W p e) :
    (AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) →* Matrix (Fin 2) (Fin 2) (ZMod p) where
  toFun := matrixZmodDef_22 he
  map_one' := abelian_heights_eq_of_matrix_zmod_lem_4 he fun v => by rw [abelian_heights_lt_lem_34, Matrix.one_mulVec]
  map_mul' σ τ := abelian_heights_eq_of_matrix_zmod_lem_4 he fun v => by
    rw [abelian_heights_eq_lem_1180, abelian_heights_eq_of_zmod_lem_38 he τ, abelian_heights_eq_of_zmod_lem_38 he σ, Matrix.mulVec_mulVec]

noncomputable def matrixZmodDef_40 (he : IsInjZmodEqZeroPred W p e) : (AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) →* GL (Fin 2) (ZMod p) :=
  (matrixZmodDef_14 he).toHomUnits

theorem matrix_zmod_eq_lem_22 (he : IsInjZmodEqZeroPred W p e) (σ : (AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F))
    (v : Fin 2 → ZMod p) :
    schemesCurvesDef_452 W σ (e v) = e ((matrixZmodDef_40 he σ : Matrix (Fin 2) (Fin 2) (ZMod p)) *ᵥ v) :=
  abelian_heights_eq_of_zmod_lem_38 he σ v

theorem abelian_heights_eq_of_matrix_zmod_lem_16 (he : IsInjZmodEqZeroPred W p e) {σ : (AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F)}
    {g : GL (Fin 2) (ZMod p)} (h : ∀ v, schemesCurvesDef_452 W σ (e v) = e ((g : Matrix (Fin 2) (Fin 2) (ZMod p)) *ᵥ v)) :
    matrixZmodDef_40 he σ = g :=
  Units.ext (abelian_heights_eq_of_matrix_zmod_lem_4 he h)

theorem abelian_heights_prop_of_zmod_lem_14 (he : IsInjZmodEqZeroPred W p e)
    (h : ∀ g : SL(2, ZMod p), (g : GL (Fin 2) (ZMod p)) ∈ (matrixZmodDef_40 he).range) : IsMatrixZmodExistsPred4 W p := by
  refine ⟨e, he, fun g => ?_⟩
  obtain ⟨σ, hσ⟩ := MonoidHom.mem_range.mp (h g)
  exact ⟨σ, fun v => by rw [matrix_zmod_eq_lem_22 he, hσ]; rfl⟩

end Corollaries.ConvexMeasureNs62
