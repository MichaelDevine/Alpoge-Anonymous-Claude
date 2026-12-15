import Proofs.ConvexMeasure.MatrixLinearNs116SumMem1240
import Proofs.MatrixLinear.MatrixLinearNs116SubmoduleExists84

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace Arithmetic2.MilnorWood.MatrixLinearNs116
open Hyperbolic (Space2 matrixNormSumDef)

theorem convex_measure_eq_lem_274 : IsPolynomialRingsEqPred572 := by
  intro combinatoricsGraphDef_234 sh n μ X _ U A ξ hU hξ hA
  obtain ⟨r, hr, σ, -, hσ, hbij⟩ := mvpoly_poly_ne_zero_lem_212 sh hU hξ
  obtain ⟨l, hl⟩ := MatrixLinearNs1508.matrix_det_eq_lem_10 n μ ξ
  refine ⟨LinearMap.pi fun k => LinearMap.proj (finProdFinEquiv.symm k).2 ∘ₗ l ∘ₗ
    LinearMap.funLeft ℂ ℂ (σ (finProdFinEquiv.symm k).1) ∘ₗ A.subtype, fun f hf => ?_⟩
  have h (i : Fin U.deg_ne_lem) : ∃ C : ℝ, ∀ᶠ ζ in 𝓝 ξ, ‖f.1 (σ i ζ)‖ ≤ C * ‖ζ - ξ‖ ^ μ := by
    refine hl (f.1 ∘ σ i) (((combinatoricsGraphDef_234.coreArithmeticDef_1122 n _ isOpen_ball).1 _ (hA f.1 f.2 _ _ (hσ i))).1 ξ (mem_ball_self hr))
      (funext fun j => ?_)
    have := congrFun hf (finProdFinEquiv (i, j))
    rw [LinearMap.pi_apply, Equiv.symm_apply_apply] at this
    exact this
  choose C hC using h
  obtain ⟨B, hB⟩ := (finite_range C).bddAbove
  refine ⟨B, ?_⟩
  filter_upwards [eventually_all.2 hC, ball_mem_nhds ξ hr] with ζ hζ hb x hx
  obtain ⟨i, -, rfl⟩ := (hbij ζ hb).surjOn hx
  exact (hζ i).trans (mul_le_mul_of_nonneg_right (hB ⟨i, rfl⟩) (by positivity))

end Arithmetic2.MilnorWood.MatrixLinearNs116
