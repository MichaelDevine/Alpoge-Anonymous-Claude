import Proofs.ConvexMeasure.MatrixLinearNs116SumMem1240
import Proofs.PolynomialRings.MatrixLinearNs116SplittingPolynomialRingsSplitting
import Proofs.PolynomialRings.MatrixLinearNs116MatrixLinear2

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace Arithmetic2.MilnorWood.MatrixLinearNs116
open Hyperbolic (Space2 matrixNormSumDef)

namespace PolynomialRingsNs560

variable {X : Type} [TopologicalSpace X] {n : ℕ} {U : MatrixLinearNs626 X (n + 1)} {a : Space2 (n + 1)}

theorem polynomial_rings_ne_zero_lem_110 (IsSchemesCurvesNeZeroPred10 : SchemesCurvesNs708) (hU : U.IsMvpolyPolyAbsNeZeroPred2) : ∀ᵐ a : Space2 (n + 1), (U.slice a).Δ ≠ 0 := by
  obtain ⟨ξ, hξ⟩ := polynomial_rings_ne_zero_of_mvpoly_poly_lem_10 hU.1
  have hd : Differentiable ℂ fun a : Space2 (n + 1) => MvPolynomial.eval (matrix_linear_prop_lem_2 a (Fin.tail ξ)) U.Δ :=
    (mvpoly_poly_eq_lem_712 U.Δ).comp (polynomial_rings_eq_of_diff_lem _)
  have h0 := (IsSchemesCurvesNeZeroPred10 (n + 1) univ _ isOpen_univ isPreconnected_univ hd.differentiableOn
    ⟨Pi.single 0 (ξ 0), mem_univ _, by rwa [sum_eq_lem_1644]⟩).2.1
  refine measure_mono_null (fun a ha => ?_) h0
  have ha' : (U.slice a).Δ = 0 := not_not.1 ha
  refine ⟨mem_univ _, ?_⟩
  rw [← mvpoly_poly_sum_eq_lem_36, ha', map_zero]

theorem polynomial_rings_eq_lem_936 (sh : IsMvpolyPolyDerivNeZeroPred) (hU : U.IsMvpolyPolyAbsNeZeroPred2) (ha : (U.slice a).Δ ≠ 0) : (U.slice a).IsMvpolyPolyAbsNeZeroPred2 := by
  obtain ⟨hp, -, -, hloc, -⟩ := sh _ X U hU
  have hsub : (U.slice a).Ω ⊆ U.Ω := fun x hx => hx.1
  have hg : Continuous (matrix_linear_prop_lem_2 a) := (diff_eq_lem_8 a).continuous
  refine polynomial_rings_prop_of_mvpoly_poly_lem_564 ha (fun x hx => ?_) ?_ fun z hz => ?_
  · rw [mvpoly_poly_sum_eq_lem_36, ((polynomial_rings_iff_lem_272 U a x).1 hx).2]
    exact hU.2.1 x hx.1
  · exact continuousOn_pi.2 fun i => (continuousOn_pi.1 hp i.succ).mono hsub
  · rw [mvpoly_poly_sum_eq_lem_36] at hz
    obtain ⟨r, hr, σ, -, hσ, hb⟩ := mvpoly_poly_ne_zero_lem_212 sh hU hz
    refine ⟨Fin U.deg_ne_lem, inferInstance, matrix_linear_prop_lem_2 a ⁻¹' ball (matrix_linear_prop_lem_2 a z) r, fun i => σ i ∘ matrix_linear_prop_lem_2 a,
      isOpen_ball.preimage hg, mem_ball_self hr, fun i => polynomial_rings_prop_lem_938 U a (hσ i), fun i ζ hζ => ?_,
      fun ζ hζ => ?_⟩
    · filter_upwards [nhdsWithin_mono _ hsub (hloc _ _ (hσ i) _ hζ), self_mem_nhdsWithin] with x hx hx'
      rw [Function.comp_apply, ((polynomial_rings_iff_lem_272 U a x).1 hx').2, hx]
    · rw [polynomial_rings_eq_lem_830]
      exact hb _ hζ

theorem polynomial_rings_eq_lem_864 (sh : IsMvpolyPolyDerivNeZeroPred) (hU : U.IsMvpolyPolyAbsNeZeroPred2) (ha : (U.slice a).Δ ≠ 0) : (U.slice a).deg_ne_lem = U.deg_ne_lem := by
  obtain ⟨z, hz⟩ := polynomial_rings_ne_zero_of_mvpoly_poly_lem_10 ha
  rw [← (sh _ X _ (polynomial_rings_eq_lem_936 sh hU ha)).2.1 z hz, polynomial_rings_eq_lem_830]
  exact (sh _ X U hU).2.1 _ (by rwa [mvpoly_poly_sum_eq_lem_36] at hz)

end PolynomialRingsNs560

end Arithmetic2.MilnorWood.MatrixLinearNs116
