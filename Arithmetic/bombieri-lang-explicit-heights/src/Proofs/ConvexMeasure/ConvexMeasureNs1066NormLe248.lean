import Proofs.CoreArithmetic.HyperbolicCoreArithmeticEqPart4

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff

namespace Arithmetic2.Hyperbolic.ConvexMeasureNs1066

variable {N n : ℕ}

theorem norm_le_lem_248 {C : Cone N n} {T : ℝ} {X : ℂ → Space2 N} {B : ℂ → Fin n → Space2 N}
    {L : ℂ → Fin (n + 1) → Space2 N} (h : C.IsMatrixLinearEqPred736 T X B L) {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1) :
    1 ≤ N * T * ‖X z‖ := by
  have h_sum_hyp_218 := (h.1 z hz).2 0 0
  simp only [Fin.cons_zero, ite_true] at h_sum_hyp_218
  have h_le_hyp_4022 : ‖L z 0‖ ≤ T := (norm_le_pi_norm (L z) 0).trans (h.2.2.2.2.1 z hz)
  have key : (1 : ℝ) ≤ ∑ i, ‖L z 0 i‖ * ‖X z i‖ := by
    calc (1 : ℝ) = ‖∑ i, L z 0 i * X z i‖ := by
          rw [show (∑ i, L z 0 i * X z i) = L z 0 ⬝ᵥ X z from rfl, h_sum_hyp_218]; simp
      _ ≤ ∑ i, ‖L z 0 i * X z i‖ := norm_sum_le _ _
      _ = ∑ i, ‖L z 0 i‖ * ‖X z i‖ := by simp
  calc (1 : ℝ) ≤ ∑ i, ‖L z 0 i‖ * ‖X z i‖ := key
    _ ≤ ∑ _i : Fin N, T * ‖X z‖ := by
        apply Finset.sum_le_sum
        intro i _
        exact mul_le_mul ((norm_le_pi_norm _ i).trans h_le_hyp_4022) (norm_le_pi_norm _ i) (norm_nonneg _)
          ((norm_nonneg _).trans h_le_hyp_4022)
    _ = N * T * ‖X z‖ := by simp [Finset.sum_const]; ring

theorem convex_measure_le_lem_1926 {C : Cone N n} {T : ℝ} {X : ℂ → Space2 N} {B : ℂ → Fin n → Space2 N}
    {L : ℂ → Fin (n + 1) → Space2 N} (h : C.IsMatrixLinearEqPred736 T X B L) {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1) :
    1 ≤ (N * T) ^ 2 * matrixNormSumDef (X z) := by
  have h1 := norm_le_lem_248 h hz
  have hn : 0 ≤ matrixNormSumDef (X z) := Finset.sum_nonneg fun i _ => by positivity
  have h2 : ‖X z‖ ≤ Real.sqrt (matrixNormSumDef (X z)) := by
    refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun i => ?_
    rw [Real.le_sqrt (norm_nonneg _) hn]
    exact Finset.single_le_sum (f := fun j => ‖X z j‖ ^ 2) (fun j _ => by positivity) (Finset.mem_univ i)
  have h3 : ‖X z‖ ^ 2 ≤ matrixNormSumDef (X z) := by
    calc ‖X z‖ ^ 2 ≤ Real.sqrt (matrixNormSumDef (X z)) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h2 2
      _ = matrixNormSumDef (X z) := Real.sq_sqrt hn
  calc (1 : ℝ) ≤ (N * T * ‖X z‖) ^ 2 := by nlinarith
    _ = (N * T) ^ 2 * ‖X z‖ ^ 2 := by ring
    _ ≤ (N * T) ^ 2 * matrixNormSumDef (X z) := mul_le_mul_of_nonneg_left h3 (sq_nonneg _)

end Arithmetic2.Hyperbolic.ConvexMeasureNs1066
