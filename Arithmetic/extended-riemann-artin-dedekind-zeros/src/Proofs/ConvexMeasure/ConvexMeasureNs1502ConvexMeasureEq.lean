module
public import Proofs.ConvexMeasure.FullLinearRecurrenceExists
public import Proofs.CombinatoricsGraph.MatrixLinearNs370ConjPart2
public import Proofs.ConvexMeasure.MatrixLinearNs370DiscrMeasurableEqPart2

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArtinDedekindLSeries.Full.ConvexMeasureNs1502
open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.MatrixLinearNs370.CombinatoricsGraphNs104 CoreArithmeticNs3666

theorem convex_measure_eq_lem_792 {Γ : Type} [Fintype Γ] [AddCommGroup Γ] {E E' : towerBound → Γ} (h : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 E E')) :
    MatrixLinearNs1134 fun ω => E ω + E' ω := by
  let e : Γ × Γ ≃ Γ × Γ :=
    { toFun := fun p => (p.1 + p.2, p.2)
      invFun := fun p => (p.1 - p.2, p.2)
      left_inv := fun p => by simp
      right_inv := fun p => by simp }
  have h2 : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (fun ω => E ω + E' ω) E') := convex_measure_eq_lem_4042 h e
  exact convex_measure_eq_lem_6298 h2

theorem convex_measure_prop_lem_944 {K : Type} [Field K] {W : ConvexMeasureNs210 K} {Γ : Type} [Fintype Γ] [AddCommGroup Γ]
    {x y : (towerBound → Γ) → W.M.F} (hx : Eqv x) (hy : Eqv y) {E₀ h_step_hyp_24462 : towerBound → Γ} (h₀ : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 E₀ h_step_hyp_24462))
    {δ : ℝ} (hd : dist (x (fun ω => E₀ ω + h_step_hyp_24462 ω) ⊞₂ y h_step_hyp_24462) (x E₀ ⊞₂ y h_step_hyp_24462) ≤ δ) : IsConvexMeasureLePred118 δ x y := by
  intro E E' hE
  obtain ⟨g, hg, hg'⟩ := combinatorics_graph_eq_lem_380 h₀.1 hE.1 (core_arithmetic_eq_lem_17486 h₀ hE)
  subst hg hg'
  have e1 : x (fun ω => convex_measure_eq_lem_1760 g E₀ ω + convex_measure_eq_lem_1760 g h_step_hyp_24462 ω) = g • x (fun ω => E₀ ω + h_step_hyp_24462 ω) := by
    rw [hx g _ (convex_measure_eq_lem_792 h₀)]
    rfl
  rw [e1, ← hx g E₀ (convex_measure_eq_lem_6298 h₀), ← hy g h_step_hyp_24462 (convex_measure_eq_lem_7358 h₀)]
  simp only [ConvexMeasureNs210.convex_measure_eq_lem_14, ← ConvexMeasureNs210.convex_measure_eq_lem_4974, (W.convex_measure_eq_lem_2734 g).dist_eq]
  exact hd

end ArtinDedekindLSeries.Full.ConvexMeasureNs1502
