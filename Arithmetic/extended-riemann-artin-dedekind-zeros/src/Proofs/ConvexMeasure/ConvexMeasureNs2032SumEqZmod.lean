module
public import Proofs.ConvexMeasure.ConvexMeasureNs188ConvexMeasureEq
public import Proofs.ConvexMeasure.ConvexMeasureNs188ConvexMeasureEqPart4
public import Proofs.WittSubspace.WittSubspaceNs408AbstractWittSubspace1002
public import Proofs.ConvexMeasure.ConeConvexMeasureEqPart8
public import Proofs.ConvexMeasure.MatrixLinearNs370FramesSurjectivePart2
public import Proofs.ConvexMeasure.MatrixLinearNs370DiscrMeasurableEqPart2

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArtinDedekindLSeries.ConvexMeasureNs188.ConvexMeasureNs2032
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.MatrixLinearNs1650 CoreArithmeticNs3666 Matrix ArtinDedekindLSeries.WittSubspaceNs408

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : primeZmodDef_40 p} [W.IsDense] {D : ConvexMeasureNs90 W} (S : WittSubspaceNs1120 D)

theorem sum_eq_of_zmod_lem_28 {σ Δ : Type} [Fintype σ] [DecidableEq σ] {n : ℕ} {A : σ → ℕ → ℝ → ℝ≥0}
    (hA : ∀ α, AnalyticZeroFree.ConvexMeasureNs1910 n (A α)) {E : towerBound → σ → ZMod (p ^ n)} (hE : MatrixLinearNs1134 E) {Y : towerBound → Δ} (hY : Indep E Y) :
    tensorLiouvilleDef_126 (IsMvpolyPolyIdealEqZeroPred12 W (mvpoly_poly_eq_lem_28 E Y)) (AnalyticZeroFree.Cone.ideal_mem_of_mvpoly_poly_lem S n A E) = ∑ α, AnalyticZeroFree.Cone.mass_2 p n (A α) := by
  have h_exp_le_hyp_114 := (convex_measure_iff_lem_316 (E := fun α ω => E ω α)).1 hE
  have key := sum_eq_lem_2354 (Z := fun α ω => E ω α) (Z' := Y) h_exp_le_hyp_114.2 hY
    (fun α => (S.abs_prop_lem_10 (h_exp_le_hyp_114.1 α)).1.abs_mem_lem_326) (fun α x hx => (S.abs_prop_lem_10 (h_exp_le_hyp_114.1 α)).2 x hx)
    (x := fun α => IsMvpolyPolyIdealEqZeroPred12 W fun ω => E ω α) (x' := fun α => AnalyticZeroFree.primeZmodDef_20 S n (A α) fun ω => E ω α)
    (fun α => Cone.gen (Or.inr (Or.inr rfl))) (fun α => AnalyticZeroFree.Cone.abs_mem_lem_258 S (hA α))
    (convex_measure_eq_lem_6708 hY.2.1) ((closed_abs_eq_lem_2 Y).1.zero)
  have h_step_hyp_45158 : IsMvpolyPolyIdealEqZeroPred12 W E = core_arithmetic_prop_lem_1546 Finset.univ fun α => IsMvpolyPolyIdealEqZeroPred12 W fun ω => E ω α :=
    convex_measure_eq_lem_6542 (e := fun α ω => E ω α) hE Finset.univ fun ω ω' => by
      simp only [Finset.mem_univ, true_implies]
      exact funext_iff
  have hsum := key.2.2.1
  rw [convex_measure_eq_lem_2852, convex_measure_eq_zero_lem_128, add_zero] at hsum
  rw [(convex_measure_eq_zero_lem_1022 hY).1, h_step_hyp_45158, AnalyticZeroFree.Cone.ideal_mem_of_mvpoly_poly_lem, hsum]
  exact Finset.sum_congr rfl fun α _ => AnalyticZeroFree.Cone.convex_measure_eq_lem_4676 S (hA α) (h_exp_le_hyp_114.1 α)

end ArtinDedekindLSeries.ConvexMeasureNs188.ConvexMeasureNs2032
