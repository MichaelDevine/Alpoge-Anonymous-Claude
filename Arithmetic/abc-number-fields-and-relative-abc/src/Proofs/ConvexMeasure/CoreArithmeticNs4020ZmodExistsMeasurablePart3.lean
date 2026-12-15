import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureEqPart17
import Proofs.ConvexMeasure.CutOutInWeightWittSubspace10Part3

section
open scoped NNReal
noncomputable section
namespace Arithmetic2.E.CoreArithmeticNs4020
open PlacedTensorLiouville CoreArithmeticNs3666 MatrixLinearNs370
variable {p : ℕ} [Fact p.Prime] {W : primeZmodDef_40 p} {j : ℕ} {D : ConvexMeasureNs90 W} {η l η' l' : ℝ} {G : ConvexMeasureNs1340 W j}
  [W.IsDense]

theorem zmod_exists_of_measurable_lem_2 (O : ConvexMeasureNs1798 D η l G) (h : MatrixLinearNs370.ConvexMeasureNs1122 p η l) (hG : CoreArithmeticNs3170 D η l j G)
    (h' : MatrixLinearNs370.ConvexMeasureNs1122 p η' l') {S : Set ℝ}
    (hS : MeasurableSet S) {x : ConvexMeasureNs1340 W (j + 1)}
    (hx : O.Lift l'.toNNReal (S.indicator fun _ => l'.toNNReal) x) :
    ∃ q, O.Lift (PolynomialRingsNs1156 η' l') (S.indicator (IsSuppAbsLePred η' l')) q ∧ ∀ E₁ E₂, MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 E₁ E₂) →
      core_arithmetic_prop_lem_2 W (matrixLinearDef_20 η' l') (zmodDef_6 p (zmodDef_28 p) (convexMeasureDef_462 x (fun E => l'.toNNReal • G.up (j + 1) E) E₁ E₂)
              (6 : ZMod p)) =
        convexMeasureDef_462 q (fun E => PolynomialRingsNs1156 η' l' • G.up (j + 1) E) E₁ E₂ (6 : ZMod p) := by
  obtain ⟨h_step_hyp_14298, h_step_hyp_30060, hb⟩ := MatrixLinearNs370.ConvexMeasureNs878.convex_measure_exists_lem_450 h'
  obtain ⟨g, hg⟩ := MatrixLinearNs370.ConvexMeasureNs878.polynomial_rings_exists_lem_776 (j := j) h
  let K : CutOutInWeight.MeasurableTypeclass := ⟨S, hS⟩
  have hu := MatrixLinearNs1650.ConvexMeasureNs864.polynomial_rings_mem_of_has_deriv_deriv_lem h hG hb hS hx hg
  obtain ⟨Φ, hΦ⟩ := CutOutInWeight.tendsto_eq_lem_416 (K := K) h hG h' hb hu
  have hq := hΦ.lift h hG h' hu
  refine ⟨_, hq, fun E₁ E₂ hE => ?_⟩
  have h_step_hyp_40588 := MatrixLinearNs370.ConvexMeasureNs878.matrix_linear_eq_lem_14012 g zero_ne_one
  have base := hq.matrix_linear_eq_of_matrix_abs_lem h hG h_step_hyp_40588 _ (MatrixLinearNs370.ConvexMeasureNs878.matrix_det_eq_lem_96 h) (6 : ZMod p)
    ((MatrixLinearNs370.ConvexMeasureNs878.zmod_eq_lem_748 6).trans
        ((mul_one _).symm.trans (congrArg _ MatrixLinearNs370.ConvexMeasureNs878.zmod_eq_lem_246.symm)))
  have fix : ConvexMeasureConeNs2 (MatrixLinearNs370.ConvexMeasureNs878.zmodDef_278 p j 0) (absDef_484 (MatrixLinearNs370.ConvexMeasureNs878.zmodDef_278 p j 0) Φ) :=
      (convex_measure_le_of_closed_lem (closed_abs_eq_lem_2 _).1 (closed_abs_eq_lem_2 _).2 Φ).1
  rw [hg.schemes_curves_eq_zero_of_submodule_lem, hg.polynomial_rings_eq_lem_2424, (convex_measure_eq_lem_4758 (MatrixLinearNs370.ConvexMeasureNs878.convex_measure_eq_lem_2302 0).deriv_norm_eventually_lem fix).2, convex_measure_eq_lem_5090,
      ← hΦ.split h hG] at base
  obtain ⟨σ, hσ⟩ := MatrixLinearNs370.ConvexMeasureNs878.convex_measure_eq_lem_6604 h_step_hyp_40588 hE
  obtain rfl : convex_measure_eq_lem_1760 σ (artinGaloisDef_1418 (matrix_linear_exists_lem g 0)) = E₁ := funext fun ω => congrArg Prod.fst (congrFun hσ ω)
  obtain rfl : convex_measure_eq_lem_1760 σ (artinGaloisDef_1418 (matrix_linear_exists_lem g 1)) = E₂ := funext fun ω => congrArg Prod.snd (congrFun hσ ω)
  have move : ∀ {x : ConvexMeasureNs1340 W (j + 1)} (c : ℝ≥0), Eqv x → ∀ s : OnePoint (ZMod p),
      σ • convexMeasureDef_462 x (fun E => c • G.up (j + 1) E) (artinGaloisDef_1418 (matrix_linear_exists_lem g 0)) (artinGaloisDef_1418 (matrix_linear_exists_lem g 1)) s =
        convexMeasureDef_462 x (fun E => c • G.up (j + 1) E) (convex_measure_eq_lem_1760 σ (artinGaloisDef_1418 (matrix_linear_exists_lem g 0))) (convex_measure_eq_lem_1760 σ (artinGaloisDef_1418 (matrix_linear_exists_lem g 1))) s :=
                fun c hx s => by
    obtain ⟨u, u', -⟩ := convex_measure_iff_lem_102.1 (matrix_linear_prop_of_zmod_lem_22 h_step_hyp_40588 s).1
    rw [convexMeasureDef_462, convex_measure_eq_lem_3814, hx σ _ u, (MatrixLinearNs370.ConvexMeasureNs878.core_arithmetic_eq_lem_6528
        (MatrixLinearNs370.ConvexMeasureNs878.convex_measure_ne_lem_26 h hG) c).eqv σ _ u']
    cases s <;> rfl
  rw [← move _ hq.convex_measure_eq_lem_1910.eqv, ← (hΦ.cut (hΦ.polynomial_rings_exists_lem h hG)).trans base,
    convex_measure_eq_lem_7094 σ (hu.fix.convex_measure_eq_lem_7594 (MatrixLinearNs370.ConvexMeasureNs878.prime_disjoint_ne_lem_2 zero_ne_one).deriv_norm_eventually_lem.1), abs_mem_of_zmod_lem_2]
  simp only [move _ hx.convex_measure_eq_lem_1910.eqv]

end Arithmetic2.E.CoreArithmeticNs4020
