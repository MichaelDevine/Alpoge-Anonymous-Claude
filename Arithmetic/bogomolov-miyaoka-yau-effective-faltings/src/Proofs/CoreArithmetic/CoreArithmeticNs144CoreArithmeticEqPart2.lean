import Proofs.CoreArithmetic.CoreArithmeticNs144ArtinGaloisNs206

noncomputable section

namespace Arithmetic2.MilnorWood.CoreArithmeticNs144

open Hyperbolic (IsMatrixExistsPred148 ConvexMeasureNs814 IsNormSumIntegralEqZeroPred IsDiffOnDiffIntegrableExistsPred2)

theorem core_arithmetic_eq_lem_24352 : IsCoreArithmeticEqPred2402 := by
  intro matrix_linear_eq_lem_7804 n s y v L hs hs0
  set χ : ℝ → ℝ := fun x => 3 - x - Real.exp x with hχ
  have h_diff_hyp_24 : deriv χ = fun x => -1 - Real.exp x := by
    funext x
    have h : HasDerivAt χ (0 - 1 - Real.exp x) x :=
      (((hasDerivAt_const x (3 : ℝ)).sub (hasDerivAt_id x)).sub (Real.hasDerivAt_exp x))
    rw [h.deriv]; ring
  have h_deriv_hyp : deriv (deriv χ) = fun x => -Real.exp x := by
    rw [h_diff_hyp_24]
    funext x
    have h : HasDerivAt (fun x => -1 - Real.exp x) (0 - Real.exp x) x :=
      (hasDerivAt_const x (-1 : ℝ)).sub (Real.hasDerivAt_exp x)
    rw [h.deriv]; ring
  have hχs : ContDiff ℝ 2 χ := (contDiff_const.sub contDiff_id).sub Real.contDiff_exp
  have artin_galois_eq_lem_3870 : DifferentiableAt ℝ s y := hs.differentiableAt (by norm_num)
  have h_le_hyp_790 : Hyperbolic.derivDef_60 (fun z => 3 - s z - Real.exp (s z)) y v =
      (-1 - Real.exp (s y)) * Hyperbolic.derivDef_60 s y v + (-Real.exp (s y)) * ‖diffDerivDef s y v‖ ^ 2 := by
    have h := matrix_linear_eq_lem_7804.derivDef_60.2.2.1 (Hyperbolic.Space2 n) χ s y v hs hχs.contDiffAt
    rw [h_deriv_hyp, h_diff_hyp_24] at h
    exact h
  have h_step_hyp_49516 : diffDerivDef (fun z => 3 - s z - Real.exp (s z)) y v =
      ((-1 - Real.exp (s y) : ℝ) : ℂ) * diffDerivDef s y v := by
    have h := matrix_linear_eq_lem_7804.first.real n χ s y v artin_galois_eq_lem_3870 (hχs.differentiable (by norm_num) _)
    rw [h_diff_hyp_24] at h
    exact h
  set σ := s y with hσ
  set E := Real.exp σ with hE
  have h_step_hyp_4904 : 0 < E := Real.exp_pos σ
  have val_fld_2826 : E ≤ 1 := Real.exp_le_one_iff.mpr hs0
  have hinv : Real.exp (-σ) = E⁻¹ := Real.exp_neg σ
  have hmul : E * Real.exp (-σ) = 1 := by rw [hinv]; exact mul_inv_cancel₀ h_step_hyp_4904.ne'
  have h_le_hyp_566 : -σ * E ≤ 1 - E := by
    have h1 := Real.add_one_le_exp (-σ)
    have h2 := mul_le_mul_of_nonneg_left h1 h_step_hyp_4904.le
    nlinarith [hmul]
  refine ⟨?_, ?_⟩
  · have : E * (3 - σ - E + 4 * Real.exp (-σ)) = 3 * E + (-σ * E) - E ^ 2 + 4 := by
      have := hmul; ring_nf; ring_nf at this; linarith
    rw [this]; nlinarith
  · intro hL h_le_hyp_1048
    rw [h_le_hyp_790, h_step_hyp_49516, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs, hinv]
    set t := ‖diffDerivDef s y v‖ ^ 2 with ht
    have matrix_linear_exists_lem_1318 : 0 ≤ t := sq_nonneg _
    have log_height_le_lem_26 : (-1 - E) ^ 2 * t / (4 * E⁻¹) = (1 + E) ^ 2 * t * E / 4 := by
      field_simp; ring
    rw [log_height_le_lem_26]
    have hq : 0 ≤ E * t * (1 - (1 + E) ^ 2 / 4) := by
      apply mul_nonneg (mul_nonneg h_step_hyp_4904.le matrix_linear_exists_lem_1318); nlinarith
    have h_le_hyp_11494 : 0 ≤ -σ := by linarith
    nlinarith [mul_nonneg (show 0 ≤ 2 - σ - 2 * E by linarith) hL, mul_nonneg h_step_hyp_4904.le h_le_hyp_1048]

end Arithmetic2.MilnorWood.CoreArithmeticNs144
