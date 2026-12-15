import Proofs.CoreArithmetic.HyperbolicCoreArithmeticEqPart4
import Proofs.ConvexMeasure.ConvexMeasureNs1722ConvexMeasureEq

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff

namespace Arithmetic2.Hyperbolic.ComplexAnalyticNs54

theorem complex_analytic_le_of_analytic_lem (hL : IsMatrixExistsPred148) (hG : IsLogNormIntegralMemPred) (h_eq_hyp_4872 : CoreArithmeticStruct482) {N : ℕ} {X : ℂ → Space2 N}
    (hX : AnalyticOnNhd ℂ X (closedBall 0 1)) (h0 : ∀ z ∈ closedBall (0 : ℂ) 1, X z ≠ 0)
    (h1 : ∀ z ∈ sphere (0 : ℂ) 1, matrixNormSumDef (X z) = 1) : ∀ z ∈ closedBall (0 : ℂ) 1, matrixNormSumDef (X z) ≤ 1 := by
  have hpos : ∀ y : Space2 N, y ≠ 0 → 0 < matrixNormSumDef y := by
    intro y hy
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hy
    exact lt_of_lt_of_le (pow_pos (norm_pos_iff.mpr hi) 2)
      (Finset.single_le_sum (f := fun j => ‖y j‖ ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_univ i))
  have diff_on_diff_exists_lem_8 : ∀ y : Space2 N, y ≠ 0 → ContDiffAt ℝ 2 (fun w : Space2 N => Real.log (matrixNormSumDef w)) y := by
    intro y hy
    have hn : ContDiff ℝ 2 (matrixNormSumDef : Space2 N → ℝ) := by
      unfold matrixNormSumDef
      exact ContDiff.sum fun i _ => (contDiff_norm_sq ℝ).comp (contDiff_apply ℝ ℂ i)
    exact (Real.contDiffAt_log.mpr (hpos y hy).ne').comp y hn.contDiffAt
  have hu : ∀ z ∈ closedBall (0 : ℂ) 1, ContDiffAt ℝ 2 (fun t => Real.log (matrixNormSumDef (X t))) z := by
    intro z hz
    exact (diff_on_diff_exists_lem_8 (X z) (h0 z hz)).comp z ((hX z hz).restrictScalars.contDiffAt)
  have h_le_hyp_790 : ∀ z ∈ ball (0 : ℂ) 1, 0 ≤ derivDef_60 (fun t => Real.log (matrixNormSumDef (X t))) z 1 := by
    intro z hz
    have hz' := ball_subset_closedBall hz
    have h := hL.2.1 ℂ (Space2 N) (fun w => Real.log (matrixNormSumDef w)) X z 1 (diff_on_diff_exists_lem_8 (X z) (h0 z hz')) (hX z hz')
    rw [show (fun t => Real.log (matrixNormSumDef (X t))) = (fun w => Real.log (matrixNormSumDef w)) ∘ X from rfl, h]
    have hg := ((h_eq_hyp_4872 N 0).2 (X z) (h0 z hz')).2 (fderiv ℂ X z 1)
    rw [hg.1]
    exact hg.2.1
  have hM : ∀ z ∈ sphere (0 : ℂ) 1, Real.log (matrixNormSumDef (X z)) ≤ 0 := by
    intro z hz
    rw [h1 z hz, Real.log_one]
  intro z hz
  have h := ConvexMeasureNs1722.convex_measure_le_lem_2356 hL hG hu h_le_hyp_790 hM z hz
  by_contra hc
  exact absurd h (not_le.mpr (Real.log_pos (not_le.mp hc)))

end Arithmetic2.Hyperbolic.ComplexAnalyticNs54
