import Proofs.General.AuxDefs27

noncomputable section

namespace aux_sym_5167.aux_sym_7962.AuxNs289

open AuxNs5459 (matrixComplexAnalyticDef_2 AuxNs2591 integralComplexNormDef measureIntegralComplexDef_2)

theorem aux_lem_31484 : auxDef_11291 := by
  intro aux_sym_6199 n s y v L hs hs0
  set χ : ℝ → ℝ := fun x => 3 - x - Real.exp x with hχ
  have h_step_9146 : deriv χ = fun x => -1 - Real.exp x := by
    funext x
    have h : HasDerivAt χ (0 - 1 - Real.exp x) x :=
      (((hasDerivAt_const x (3 : ℝ)).sub (hasDerivAt_id x)).sub (Real.hasDerivAt_exp x))
    rw [h.deriv]; ring
  have h_step_8081 : deriv (deriv χ) = fun x => -Real.exp x := by
    rw [h_step_9146]
    funext x
    have h : HasDerivAt (fun x => -1 - Real.exp x) (0 - Real.exp x) x :=
      (hasDerivAt_const x (-1 : ℝ)).sub (Real.hasDerivAt_exp x)
    rw [h.deriv]; ring
  have hχs : ContDiff ℝ 2 χ := (contDiff_const.sub contDiff_id).sub Real.contDiff_exp
  have aux_sym_4289 : DifferentiableAt ℝ s y := hs.differentiableAt (by norm_num)
  have h_step_2902 : AuxNs5459.aux_sym_3547 (fun z => 3 - s z - Real.exp (s z)) y v =
      (-1 - Real.exp (s y)) * AuxNs5459.aux_sym_3547 s y v + (-Real.exp (s y)) * ‖complexDef_197 s y v‖ ^ 2 := by
    have h := aux_sym_6199.aux_sym_3547.2.2.1 (AuxNs5459.AuxStruct22 n) χ s y v hs hχs.contDiffAt
    rw [h_step_8081, h_step_9146] at h
    exact h
  have h_step_43835 : complexDef_197 (fun z => 3 - s z - Real.exp (s z)) y v =
      ((-1 - Real.exp (s y) : ℝ) : ℂ) * complexDef_197 s y v := by
    have h := aux_sym_6199.first.real n χ s y v aux_sym_4289 (hχs.differentiable (by norm_num) _)
    rw [h_step_9146] at h
    exact h
  set σ := s y with hσ
  set E := Real.exp σ with hE
  have h_step_4308 : 0 < E := Real.exp_pos σ
  have aux_sym_4735 : E ≤ 1 := Real.exp_le_one_iff.mpr hs0
  have hinv : Real.exp (-σ) = E⁻¹ := Real.exp_neg σ
  have hmul : E * Real.exp (-σ) = 1 := by rw [hinv]; exact mul_inv_cancel₀ h_step_4308.ne'
  have h_step_2048 : -σ * E ≤ 1 - E := by
    have h1 := Real.add_one_le_exp (-σ)
    have h2 := mul_le_mul_of_nonneg_left h1 h_step_4308.le
    nlinarith [hmul]
  refine ⟨?_, ?_⟩
  · have : E * (3 - σ - E + 4 * Real.exp (-σ)) = 3 * E + (-σ * E) - E ^ 2 + 4 := by
      have := hmul; ring_nf; ring_nf at this; linarith
    rw [this]; nlinarith
  · intro hL h_step_3799
    rw [h_step_2902, h_step_43835, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs, hinv]
    set t := ‖complexDef_197 s y v‖ ^ 2 with ht
    have aux_sym_9449 : 0 ≤ t := sq_nonneg _
    have aux_sym_2075 : (-1 - E) ^ 2 * t / (4 * E⁻¹) = (1 + E) ^ 2 * t * E / 4 := by
      field_simp; ring
    rw [aux_sym_2075]
    have hq : 0 ≤ E * t * (1 - (1 + E) ^ 2 / 4) := by
      apply mul_nonneg (mul_nonneg h_step_4308.le aux_sym_9449); nlinarith
    have h_step_41279 : 0 ≤ -σ := by linarith
    nlinarith [mul_nonneg (show 0 ≤ 2 - σ - 2 * E by linarith) hL, mul_nonneg h_step_4308.le h_step_3799]

end aux_sym_5167.aux_sym_7962.AuxNs289
