import Proofs.ConvexMeasure.HyperbolicMatrixNormSum

noncomputable section

open MeasureTheory Metric Set

namespace Arithmetic2.Hyperbolic.ConvexMeasureNs1032.ConvexMeasureNs312.ConvexMeasureNs1164

open Arithmetic2.Hyperbolic

private theorem norm_le_lem_1186 {n : ℕ} (y : Space2 n) : ‖y‖ ^ 2 ≤ matrixNormSumDef y := by
  have h0 : 0 ≤ matrixNormSumDef y := Finset.sum_nonneg fun j _ => sq_nonneg _
  have hle : ‖y‖ ≤ Real.sqrt (matrixNormSumDef y) := by
    refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun j => ?_
    apply Real.le_sqrt_of_sq_le
    exact Finset.single_le_sum (f := fun i => ‖y i‖ ^ 2) (fun i _ => sq_nonneg _) (Finset.mem_univ j)
  calc ‖y‖ ^ 2 ≤ Real.sqrt (matrixNormSumDef y) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hle 2
    _ = matrixNormSumDef y := Real.sq_sqrt h0

private theorem finrank_integral_le_lem (n : ℕ) : Module.finrank ℝ (Space2 n) = 2 * n := by
  rw [Module.finrank_pi_fintype]
  simp [Complex.finrank_real_complex, mul_comm]

theorem integral_lt_lem_14 {n : ℕ} {s : ℝ} (hs0 : 0 ≤ s) (hs : s < n) :
    ∫⁻ y in ball (0 : Space2 n) 1, ENNReal.ofReal (matrixNormSumDef y ^ (-s)) < ⊤ := by
  have hn : 1 ≤ n := by
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h; simp at hs; linarith
    · exact h
  have hd : 1 ≤ Module.finrank ℝ (Space2 n) := by rw [finrank_integral_le_lem]; omega
  have hα : 2 * s < (Module.finrank ℝ (Space2 n) : ℝ) := by
    rw [finrank_integral_le_lem]; push_cast; linarith
  have hcont : Continuous fun y : Space2 n => matrixNormSumDef y := by
    unfold matrixNormSumDef; fun_prop
  have hmeas : AEStronglyMeasurable (fun y : Space2 n => matrixNormSumDef y ^ (-s)) volume :=
    (hcont.measurable.pow_const (-s)).aestronglyMeasurable
  have hbound : ∀ᵐ x ∂(volume.restrict (ball (0 : Space2 n) 1)),
      ‖matrixNormSumDef x ^ (-s)‖ ≤ 1 * ‖x‖ ^ (-(2 * s)) := by
    refine Filter.Eventually.of_forall fun x => ?_
    have h0 : 0 ≤ matrixNormSumDef x := Finset.sum_nonneg fun j _ => sq_nonneg _
    rw [Real.norm_of_nonneg (Real.rpow_nonneg h0 _), one_mul]
    rcases eq_or_lt_of_le (norm_nonneg x) with hx | hx
    · have hx0 : x = 0 := norm_eq_zero.1 hx.symm
      subst hx0
      have : matrixNormSumDef (0 : Space2 n) = 0 := by simp [matrixNormSumDef]
      rw [this, norm_zero]
      rcases eq_or_lt_of_le hs0 with h | h
      · subst h; simp
      · rw [Real.zero_rpow (by linarith), Real.zero_rpow (by linarith)]
    · have h2 : ‖x‖ ^ (-(2 * s)) = (‖x‖ ^ 2) ^ (-s) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _)]
        congr 1; push_cast; ring
      rw [h2]
      exact Real.rpow_le_rpow_of_nonpos (by positivity) (norm_le_lem_1186 x) (by linarith)
  have hint : IntegrableOn (fun y : Space2 n => matrixNormSumDef y ^ (-s)) (ball 0 1) volume :=
    integrableOn_ball_of_norm_le_rpow hd hα hbound hmeas
  exact hint.lintegral_lt_top

end Arithmetic2.Hyperbolic.ConvexMeasureNs1032.ConvexMeasureNs312.ConvexMeasureNs1164
