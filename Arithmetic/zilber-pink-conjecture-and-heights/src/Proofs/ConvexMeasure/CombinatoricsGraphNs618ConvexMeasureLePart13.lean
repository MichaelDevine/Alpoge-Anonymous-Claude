module
public import Proofs.ConvexMeasure.ConvexMeasureConeNs2ConvexMeasureEq
import Proofs.ConvexMeasure.CombinatoricsGraphNs618WittSubspace10

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section
open scoped NNReal
noncomputable section
namespace PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs1650
open _root_.PlacedTensorLiouville
open CoreArithmeticNs3666 MatrixLinearNs370
variable {p : ℕ} [Fact p.Prime] {W : primeZmodDef_40 p} {j : ℕ} {D : ConvexMeasureNs90 W} {η l η' l' : ℝ} {G : ConvexMeasureNs1340 W j}

private theorem convex_measure_le_lem_3772 {q y : ConvexMeasureNs1340 W (j + 1)} (hq : Eqv q) (hy : Eqv y)
    {E₁ E₂ : towerBound → ZMod (p ^ (j + 1))} (hE : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 E₁ E₂)) (σ : convexMeasureDef_312) :
    convexMeasureDef_462 q y (convex_measure_eq_lem_1760 σ E₁) (convex_measure_eq_lem_1760 σ E₂) = fun s => σ • convexMeasureDef_462 q y E₁ E₂ s := by
  funext s
  rw [eq_comm, convexMeasureDef_462, convex_measure_eq_lem_3814, hq σ _ (matrix_linear_prop_of_zmod_lem_22 hE s).1.computable_eq_lem_10, hy σ _ (matrix_linear_prop_of_zmod_lem_22 hE s).1.snd]
  cases s <;> rfl

theorem zmod_exists_of_measurable_lem_4 [W.IsDense] (O : ConvexMeasureNs1798 D η l G) (h : MatrixLinearNs370.ConvexMeasureNs1122 p η l)
    (hG : CoreArithmeticNs3170 D η l j G) (h' : MatrixLinearNs370.ConvexMeasureNs1122 p η' l') {S : Set ℝ} (hS : MeasurableSet S)
    (hA : coreArithmeticDef_804 η' l' ⊆ S) {x : ConvexMeasureNs1340 W (j + 1)}
    (hx : O.Lift l'.toNNReal (S.indicator fun _ => l'.toNNReal) x) :
    ∃ q, O.Lift (PolynomialRingsNs1156 η' l') (IsSuppAbsLePred η' l') q ∧ ∀ E₁ E₂, MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 E₁ E₂) →
      core_arithmetic_prop_lem_2 W (matrixLinearDef_20 η' l')
              (zmodDef_6 p (zmodDef_28 p) (convexMeasureDef_462 x (fun E => l'.toNNReal • G.up (j + 1) E) E₁ E₂) (6 : ZMod p)) =
        convexMeasureDef_462 q (fun E => PolynomialRingsNs1156 η' l' • G.up (j + 1) E) E₁ E₂ (6 : ZMod p) := by
  obtain ⟨g, hg⟩ := ConvexMeasureNs878.polynomial_rings_exists_lem_776 (j := j) h
  obtain ⟨h_step_hyp_14298, h_step_hyp_30060, hb⟩ := ConvexMeasureNs878.convex_measure_exists_lem_450 h'
  have hu := ConvexMeasureNs864.polynomial_rings_mem_of_has_deriv_deriv_lem h hG hb hS hx hg
  obtain ⟨Φ, hΦ⟩ := ConvexMeasureNs864.tendsto_eq_lem_416 h hG h' hb hS hA hu
  have hq := hΦ.lift h hG h' hu
  refine ⟨_, hq, fun E₁ E₂ hE => ?_⟩
  have pl := ConvexMeasureNs878.matrix_linear_eq_lem_14012 g zero_ne_one
  obtain ⟨σ, rfl, rfl⟩ := pl.combinatorics_graph_eq_lem_380 hE
  rw [convex_measure_le_lem_3772 hx.convex_measure_eq_lem_1910.eqv (ConvexMeasureNs1798.matrix_linear_le_lem_282 h hG O _).convex_measure_eq_lem_1910.eqv pl, ← abs_mem_of_zmod_lem_2,
    convex_measure_le_lem_3772 hq.convex_measure_eq_lem_1910.eqv (ConvexMeasureNs1798.matrix_linear_le_lem_282 h hG O _).convex_measure_eq_lem_1910.eqv pl,
    ← convex_measure_eq_lem_7094 σ (hu.fix.convex_measure_eq_lem_7594 ConvexMeasureNs878.matrix_linear_ne_lem_4.computable_eq_lem_10.1), hΦ.cut (hΦ.polynomial_rings_exists_lem h hG)]
  beta_reduce; congr 1
  rw [← hq.matrix_linear_eq_of_matrix_abs_lem h hG pl (ConvexMeasureNs878.matrixZmodPrimeDef_2 p j) (ConvexMeasureNs878.matrix_det_eq_lem_96 h) ((6 : ZMod p) : OnePoint _)
    (by simp only [ConvexMeasureNs878.matrixZmodPrimeDef_2, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_fin_one, Matrix.empty_val', ConvexMeasureNs878.zmod_eq_lem_246, mul_one]
        exact ConvexMeasureNs878.zmod_eq_lem_748 6)]
  simp only [MatrixLinearNs1332.matrix_linear_eq_lem_2770, ConvexMeasureNs878.matrixZmodPrimeDef_2, Matrix.of_apply, Matrix.cons_val', one_mul,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one,
    ← hg.zmod_eq_lem_146, ← hg.zmod_eq_lem_1090]
  have matrix_linear_exists_lem_470 : IsConvexMeasureIffPred24 (ConvexMeasureNs878.zmodDef_278 p j 0) (absDef_484 (ConvexMeasureNs878.zmodDef_278 p j 0) Φ) (ConvexMeasureNs878.zmodDef_278 p j 0) = absDef_484 _ Φ :=
    (convex_measure_eq_lem_4758 (MatrixLinearNs1332.matrix_linear_eq_lem_8334 0) (convex_measure_le_of_closed_lem (closed_abs_eq_lem_2 _).1 (closed_abs_eq_lem_2 _).2 Φ).1).2
  rw [matrix_linear_exists_lem_470, convex_measure_eq_lem_5090]
  exact hΦ.split h hG

end PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs1650
