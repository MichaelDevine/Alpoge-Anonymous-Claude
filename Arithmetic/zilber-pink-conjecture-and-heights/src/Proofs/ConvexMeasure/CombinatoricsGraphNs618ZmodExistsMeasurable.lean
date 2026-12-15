module

public import Proofs.ConvexMeasure.ConvexMeasureConeNs2ConvexMeasureEq

import Proofs.ConvexMeasure.ConvexMeasureNs878ConvexMeasureEqPart3
import Proofs.MatrixLinear.CombinatoricsGraphNs104BijZmodEq

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open Filter Topology MeasureTheory

open scoped NNReal BigOperators

noncomputable section

namespace PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370
open _root_.PlacedTensorLiouville _root_.PlacedTensorLiouville.MatrixLinearNs370

open CoreArithmeticNs3666 CoreArithmeticNs176

variable {p : ℕ} [Fact p.Prime] {W : primeZmodDef_40 p} {j : ℕ} {D : ConvexMeasureNs90 W} {η l : ℝ} {G : ConvexMeasureNs1340 W j}
  [W.IsDense]

theorem ConvexMeasureNs1798.zmod_exists_of_measurable_lem (O : ConvexMeasureNs1798 D η l G) (h : ConvexMeasureNs1122 p η l) (hG : CoreArithmeticNs3170 D η l j G)
    {S : Set ℝ} (hS : MeasurableSet S) (hA : coreArithmeticDef_804 η l ⊆ S) {x : ConvexMeasureNs1340 W (j + 1)}
    (hx : O.Lift l.toNNReal (S.indicator fun _ => l.toNNReal) x) :
    ∃ q, O.Lift (PolynomialRingsNs1156 η l) (IsSuppAbsLePred η l) q ∧ ∀ E₁ E₂, MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 E₁ E₂) →
      core_arithmetic_prop_lem_2 W (matrixLinearDef_20 η l)
              (zmodDef_6 p (zmodDef_28 p) (convexMeasureDef_462 x (fun E => l.toNNReal • G.up (j + 1) E) E₁ E₂) (6 : ZMod p)) =
        convexMeasureDef_462 q (fun E => PolynomialRingsNs1156 η l • G.up (j + 1) E) E₁ E₂ (6 : ZMod p) := by
  obtain ⟨h_step_hyp_14298, h_step_hyp_30060, hb⟩ := ConvexMeasureNs878.convex_measure_exists_lem_450 h
  obtain ⟨g, hg⟩ := ConvexMeasureNs878.polynomial_rings_exists_lem_776 (j := j) h
  have hu := ConvexMeasureNs878.polynomial_rings_mem_of_has_deriv_deriv_lem h hG hb hS hx hg
  obtain ⟨Φ, hΦ⟩ := ConvexMeasureNs878.tendsto_eq_lem_416 h hG hb hS hA hu
  have hq := hΦ.lift h hG hu
  refine ⟨_, hq, fun E₁ E₂ hE => ?_⟩
  have h₀ := ConvexMeasureNs878.matrix_linear_eq_lem_14012 g (a := 0) (b := 1) (by decide)
  obtain ⟨σ, rfl, rfl⟩ := MatrixLinearNs1134.combinatorics_graph_eq_lem_380 h₀ hE
  have hG' := (ConvexMeasureNs878.convex_measure_ne_lem_26 h hG).eqv.smul
  have hF : ConvexMeasureConeNs2 (ConvexMeasureNs878.zmodDef_278 p j 0) (absDef_484 (ConvexMeasureNs878.zmodDef_278 p j 0) Φ) :=
    CoreArithmeticNs176.abelian_heights_mem_of_submodule_lem_2 ((closed_abs_eq_lem_2 _).1.convex_measure_eq_of_closed_lem (closed_abs_eq_lem_2 _).2) Φ
  have hl := hq.matrix_linear_eq_of_matrix_abs_lem h hG h₀ _ (ConvexMeasureNs878.matrix_det_eq_lem_96 h) (6 : ZMod p)
    (show zmodZmodDef_58 p 0 (ConvexMeasureNs878.IsNormLePred22 j (6 : ZMod p)) = 6 * zmodZmodDef_58 p 0 1 by
      rw [ConvexMeasureNs878.zmod_eq_lem_246, mul_one]; exact ConvexMeasureNs878.zmod_eq_lem_748 6)
  rw [← ConvexMeasureNs450.matrix_linear_eq_of_zmod_lem_132 hq.convex_measure_eq_lem_1910.eqv (hG' _) h₀, ← hl, hg.schemes_curves_eq_zero_of_submodule_lem, hg.polynomial_rings_eq_lem_2424,
    (convex_measure_eq_lem_4758 (convex_measure_iff_lem_102.1 (convex_measure_iff_lem_102.1 ConvexMeasureNs878.matrix_linear_ne_lem_4).1).1 hF).2]
  rw [show convexMeasureDef_462 x _ (convex_measure_eq_lem_1760 σ _) (convex_measure_eq_lem_1760 σ _) = fun v => σ • convexMeasureDef_462 x _ _ _ v from
    funext fun v => (ConvexMeasureNs450.matrix_linear_eq_of_zmod_lem_132 hx.convex_measure_eq_lem_1910.eqv (hG' _) h₀ σ v).symm, ← abs_mem_of_zmod_lem_2,
    ← convex_measure_eq_lem_7094 _ (ConvexMeasureConeNs2.convex_measure_eq_lem_7594 hu.fix (convex_measure_iff_lem_102.1 ConvexMeasureNs878.matrix_linear_ne_lem_4).1.1),
    hΦ.cut (hΦ.polynomial_rings_exists_lem h hG), CoreArithmeticNs3666.convex_measure_eq_lem_5090, ← hΦ.split h hG]

end PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370
