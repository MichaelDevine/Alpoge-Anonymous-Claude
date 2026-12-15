import Proofs.CoreArithmetic.Bounded2CoreArithmeticEqPart22
import Proofs.CoreArithmetic.CoreArithmeticNs3364CoreArithmetic3032

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.CoreArithmeticNs2854.Bounded2
open Arithmetic2.E.CoreArithmeticNs3364 (IsWittSubspaceLePred124 matrix_linear_exists_lem_20)
open Arithmetic2.E (convexMeasureDef_52 MatrixLinearNs2764 convexMeasureDef_90)
open PlacedTensorLiouville PlacedTensorLiouville.Heights

private theorem combinatorics_graph_eq_lem_2310 {σ : Type} [Fintype σ] (Z : σ → convexMeasureDef_52) : MatrixLinearNs2764 Z Z 0 := by
  simp [MatrixLinearNs2764, MatrixLinearNs370.card_abs_prod_le_lem]

private theorem core_arithmetic_prop_lem_404 {σ τ : Type} [Fintype σ] (φ : (σ → ℤ) → τ → ℤ) (Z : σ → convexMeasureDef_52)
    (IsConvexMeasureExistsPred82 : ∀ α, MatrixLinearNs370.Loc (Z α)) (β : τ) : MatrixLinearNs370.Loc (matrix_linear_exists_lem_20 φ Z β) :=
  (MatrixLinearNs370.Loc.coreArithmeticDef_34 IsConvexMeasureExistsPred82).comp fun v => φ v β

theorem core_arithmetic_eq_lem_7398 : IsCoreArithmeticEqPred218 := by
  intro X _ _ _ σ _ Z pt IsConvexMeasureExistsPred82
  obtain ⟨-, -, -, -, h_step_hyp_26678, -, -, -, -, h_step_hyp_61678, hComp, -, -, -, -, -, -, -, -, -, -, -, -, h_step_hyp_38768, h_step_hyp_54214,
    -, -, -, -, -⟩ := E.CoreArithmeticNs3364.core_arithmetic_prop_lem_3032.var
  refine ⟨⟨1, ?_, by simp⟩, ?_, ?_, ?_⟩
  · exact combinatorics_graph_eq_lem_2310 Z
  · rintro φ p δ p' δ' ⟨g, hg, hd⟩ hp hδ
    exact ⟨g, le_trans hg hp, hd.trans hδ⟩
  · rintro φ φ' p δ p' δ' ⟨g, hg, hd⟩ ⟨g', hg', hd'⟩
    refine ⟨g * g', ?_, ?_⟩
    · have h1 : MatrixLinearNs2764 (convexMeasureDef_90 g (convexMeasureDef_90 g' Z)) (convexMeasureDef_90 g (matrix_linear_exists_lem_20 φ' Z)) p' :=
        h_step_hyp_61678 _ _ _ g (fun α => (IsConvexMeasureExistsPred82 α).convex_measure_eq_lem_1760 g') (core_arithmetic_prop_lem_404 φ' Z IsConvexMeasureExistsPred82) hg'
      have h2 : MatrixLinearNs2764 (matrix_linear_exists_lem_20 φ' (convexMeasureDef_90 g Z)) (matrix_linear_exists_lem_20 φ' (matrix_linear_exists_lem_20 φ Z)) p :=
        h_step_hyp_26678 (convexMeasureDef_90 g Z) (matrix_linear_exists_lem_20 φ Z) p hg fun β v => φ' v β
      rw [hComp, add_comm]
      exact h_step_hyp_54214 _ _ _ _ _ h1 h2
    · calc dist ((g * g') • pt) pt ≤ dist (g • g' • pt) (g • pt) + dist (g • pt) pt := by
            rw [mul_smul]; exact dist_triangle _ _ _
        _ = dist (g' • pt) pt + dist (g • pt) pt := by rw [_root_.dist_smul]
        _ ≤ δ + δ' := by linarith
  · rintro φ p δ mvpoly_poly_eq_zero_lem_82 ⟨g, hg, hd⟩
    refine ⟨g, hg, ?_⟩
    calc dist (g • mvpoly_poly_eq_zero_lem_82) mvpoly_poly_eq_zero_lem_82 ≤ dist (g • mvpoly_poly_eq_zero_lem_82) (g • pt) + (dist (g • pt) pt + dist pt mvpoly_poly_eq_zero_lem_82) :=
          (dist_triangle _ _ _).trans (by gcongr; exact dist_triangle _ _ _)
      _ = dist mvpoly_poly_eq_zero_lem_82 pt + (dist (g • pt) pt + dist pt mvpoly_poly_eq_zero_lem_82) := by rw [_root_.dist_smul]
      _ ≤ δ + 2 * dist pt mvpoly_poly_eq_zero_lem_82 := by rw [dist_comm mvpoly_poly_eq_zero_lem_82 pt]; linarith

end Arithmetic2.AllDegreesForm.CoreArithmeticNs2854.Bounded2
