module
public import Proofs.AbelianHeights.ConvexMeasureNs62AbelianHeightsEqPart4

@[expose] public section

namespace Corollaries.ConvexMeasureNs62

open Corollaries AbcStatement NumberField Module Matrix
open scoped MatrixGroups Classical

theorem abelian_heights_prop_of_matrix_det_lem {F : Type} [Field F] {p : ℕ} [Fact p.Prime]
    {W : WeierstrassCurve F} {e : (Fin 2 → ZMod p) →+ SchemesCurvesStruct92 W} (he : IsInjZmodEqZeroPred W p e)
    {J : Matrix (Fin 2) (Fin 2) (ZMod p)} (matrix_linear_mem_lem_1702 : J.trace = 0) (matrix_eq_zero_lem_168 : ∀ a : ZMod p, a ^ 2 + J.det ≠ 0)
    (h : ∀ g ∈ (matrixZmodDef_40 he).range, (g : Matrix (Fin 2) (Fin 2) (ZMod p)) * J = J * g ∨ (g : Matrix (Fin 2) (Fin 2) (ZMod p)) * J = -(J * g)) :
    IsAbelianHeightsExistsPred46 W p := by
  refine ⟨e, Jᵀ, he, ⟨by rw [trace_transpose]; exact matrix_linear_mem_lem_1702, fun a => by rw [det_transpose]; exact matrix_eq_zero_lem_168 a⟩,
    fun σ => ?_⟩
  have key : ∀ a b, schemesCurvesDef_452 W σ (e a) = e b →
      b = (matrixZmodDef_40 he σ : Matrix (Fin 2) (Fin 2) (ZMod p)) *ᵥ a := fun a b hab =>
    he.1 (hab.symm.trans (matrix_zmod_eq_lem_22 he σ a))
  rcases h _ (MonoidHom.mem_range.mpr ⟨σ, rfl⟩) with hc | hc
  · refine ⟨1, fun a b hab => ?_⟩
    rw [key a b hab, vecMul_transpose, vecMul_transpose, matrix_zmod_eq_lem_22 he, mulVec_mulVec, hc,
      ← mulVec_mulVec]
    simp
  · refine ⟨-1, fun a b hab => ?_⟩
    rw [key a b hab, vecMul_transpose, vecMul_transpose, matrix_zmod_eq_lem_22 he, mulVec_mulVec, hc,
      neg_mulVec, ← mulVec_mulVec, map_neg]
    simp

end Corollaries.ConvexMeasureNs62
