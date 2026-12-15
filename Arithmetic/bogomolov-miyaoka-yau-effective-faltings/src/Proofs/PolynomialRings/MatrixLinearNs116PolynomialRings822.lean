import Proofs.ConvexMeasure.ConvexMeasureNs464MvpolyPolyCard
import Proofs.ConvexMeasure.ConvexMeasureNs464ConvexMeasureEventually

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace Arithmetic2.MilnorWood.MatrixLinearNs116
open Hyperbolic (Space2 matrixNormSumDef)

namespace ConvexMeasureNs464

variable {X : Type} [TopologicalSpace X] {n : ℕ} {U : MatrixLinearNs626 X n}

theorem polynomial_rings_prop_lem_822 (hU : U.IsMvpolyPolyAbsNeZeroPred2) {x : X} (hx : x ∈ U.Ω) :
    MatrixLinearNs626.IsMatrixLinearEqPred1430 ⟨connectedComponentIn U.Ω x, U.p, U.Δ⟩ := by
  have hK := connectedComponentIn_subset U.Ω x
  refine ⟨polynomial_rings_prop_of_mvpoly_poly_lem_564 hU.1 (fun y hy => hU.2.1 y (hK hy)) ((cont_eq_lem_4 hU).mono hK) fun ξ hξ => ?_,
    isConnected_connectedComponentIn_iff.2 hx⟩
  obtain ⟨r, hr, σ, -, hσ, hb⟩ := mvpoly_poly_ne_zero_lem_114 hU hξ
  have key : ∀ i, ∀ ζ ∈ ball ξ r, ∀ ζ' ∈ ball ξ r, σ i ζ ∈ connectedComponentIn U.Ω x →
      σ i ζ' ∈ connectedComponentIn U.Ω x := fun i ζ hζ ζ' hζ' h => by
    rw [connectedComponentIn_eq h]
    refine ((convex_ball ξ r).isPreconnected.image _ (hσ i).1.2.1).subset_connectedComponentIn
      (mem_image_of_mem _ hζ) ?_ (mem_image_of_mem _ hζ')
    rintro _ ⟨z, hz, rfl⟩
    exact ((hσ i).1.2.2 z hz).1
  have := (hU.2.2.2 ξ).to_subtype
  refine ⟨{i : U.abs_le_lem_6 ξ // σ i ξ ∈ connectedComponentIn U.Ω x}, inferInstance, ball ξ r, fun i => σ i, isOpen_ball,
    mem_ball_self hr, fun i => ⟨isOpen_ball, (hσ i).1.2.1, fun ζ hζ =>
      ⟨key i ξ (mem_ball_self hr) ζ hζ i.2, ((hσ i).1.2.2 ζ hζ).2⟩⟩,
    fun i ζ hζ => (polynomial_rings_eventually_lem_38 hU (hσ i).1 hζ).filter_mono (nhdsWithin_mono _ hK),
    fun ζ hζ => ⟨fun i _ => ⟨key i ξ (mem_ball_self hr) ζ hζ i.2, ((hσ i).1.2.2 ζ hζ).2⟩,
      fun i _ j _ h => Subtype.ext ((hb ζ hζ).injOn (mem_univ _) (mem_univ _) h), fun y hy => ?_⟩⟩
  obtain ⟨i, -, rfl⟩ := (hb ζ hζ).surjOn (show y ∈ U.abs_le_lem_6 ζ from ⟨hK hy.1, hy.2⟩)
  exact ⟨⟨i, key i ζ hζ ξ (mem_ball_self hr) hy.1⟩, mem_univ _, rfl⟩

end ConvexMeasureNs464

theorem complex_analytic_eq_lem_834 : IsPolynomialRingsEqPred500 := by
  intro IsSchemesCurvesNeZeroPred10 n X _ U hU
  have hc : IsPreconnected {ξ : Space2 n | MvPolynomial.eval ξ U.Δ ≠ 0} := by
    obtain ⟨ξ, hξ⟩ := polynomial_rings_ne_zero_of_mvpoly_poly_lem_10 hU.1
    simpa using (IsSchemesCurvesNeZeroPred10 n univ _ isOpen_univ isPreconnected_univ (mvpoly_poly_eq_lem_712 U.Δ).differentiableOn
      ⟨ξ, mem_univ _, hξ⟩).2.2
  have hd := fun ξ => ConvexMeasureNs464.ncard_eq_of_mvpoly_poly_lem_2 hU hc (ξ := ξ)
  refine ⟨ConvexMeasureNs464.cont_eq_lem_4 hU, hd, fun O => ConvexMeasureNs464.convex_measure_mem_of_mvpoly_poly_lem hU hd,
    fun O σ h ξ => ConvexMeasureNs464.polynomial_rings_eventually_lem_38 hU h, ConvexMeasureNs464.diff_on_diff_iff_lem hU,
    fun f => ConvexMeasureNs464.cont_eq_lem_382 hU, fun h_step_hyp_61992 f hf coeff_ne_zero_of_val_lem => ?_,
    fun x => ConvexMeasureNs464.polynomial_rings_prop_lem_822 hU⟩
  have h := ConvexMeasureNs464.abs_ne_zero_lem_20 IsSchemesCurvesNeZeroPred10 hU h_step_hyp_61992 hf coeff_ne_zero_of_val_lem
  exact ⟨h, ConvexMeasureNs464.abs_eq_zero_lem_376 IsSchemesCurvesNeZeroPred10 hU hf h⟩

end Arithmetic2.MilnorWood.MatrixLinearNs116
