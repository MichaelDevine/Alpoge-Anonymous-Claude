module
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618IntegrableLe2
public import Proofs.MatrixLinear.PlacedTensorLiouvilleRingPolynomialRingsEqPart2
public import Proofs.MatrixLinear.PlacedTensorLiouvilleMatrixLinearEqPart8

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section
open scoped BigOperators NumberField
namespace AnalyticZeroFree.Field
open PlacedTensorLiouville
namespace ArtinGaloisNs260
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : ConvexMeasureReductionNs L)

theorem artin_galois_eq_lem_5286 {k : ℕ} (E : h.ArtinGaloisNs1830 k) {x : L} (hp : E.MatrixLinearNs2764 (x, 1)) (j : ℕ) :
    E.polynomialRingsDef_1168 (j + 1) ⊓ (⊥ : h.W.M.Sub Unit).tensorLiouvilleDef_10 (ConvexMeasureNs2026.matrixDef_770 (x, (1 : L)) (j + 1)) =
      (E.polynomialRingsDef_1168 j).map (ConvexMeasureNs2026.matrixDef_328 (1 : L) (-x) j) := by
  have hp0 : ((x, (1 : L)) : L × L) ≠ 0 := by
    intro h0
    exact one_ne_zero (congrArg Prod.snd h0)
  have det_exists_lem_30 := ConvexMeasureNs2026.matrix_linear_prop_lem_1500 (M := h.W.M) hp0 j
  have zmodZmodDef_144 : E.MatrixLinearNs2764 (-x, -(1 : L)) := by
    refine ⟨fun h0 => one_ne_zero (neg_eq_zero.mp (congrArg Prod.snd h0)), fun v => ?_⟩
    have := hp.2 v
    simp only [ConvexMeasureNs2026.Data2.matrix_linear_prop_of_mvpoly_poly_lem_16, mul_neg, mul_one] at this ⊢
    rw [← neg_add]
    exact neg_ne_zero.mpr this
  have h_step_hyp_57348 := E.toData2.det_eq_lem_368 (α := (1 : L)) (β := -x) (by simpa using zmodZmodDef_144) j
  rw [det_exists_lem_30, ← h_step_hyp_57348]
  apply Subtype.ext
  change (E.polynomialRingsDef_1168 (j + 1)).1 ⊓ Submodule.map _ ⊤ =
    Submodule.map _ (Submodule.comap _ (E.polynomialRingsDef_1168 (j + 1)).1)
  rw [Submodule.map_comap_eq, Submodule.map_top, inf_comm]

end ArtinGaloisNs260
end AnalyticZeroFree.Field
