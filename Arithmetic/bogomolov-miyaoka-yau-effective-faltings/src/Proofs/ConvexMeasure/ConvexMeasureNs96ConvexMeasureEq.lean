import Proofs.CoreArithmetic.HyperbolicCoreArithmeticEqPart4

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff

namespace Arithmetic2.Hyperbolic.ConvexMeasureNs96

variable {n : ℕ}

private theorem convex_measure_eq_of_diff_on_diff_lem_12 {Ω : Set (Space2 n)} (h_step_hyp_61992 : IsOpen Ω) {h : Space2 n → ℂ}
    (hh : DifferentiableOn ℂ h Ω) (c : ℂ) : IsConvexMeasureLePred104 Ω (fun z => (c * h z).re) := by
  have hcont : ContinuousOn (fun z => (c * h z).re) Ω :=
    continuous_re.comp_continuousOn (continuousOn_const.mul hh.continuousOn)
  refine ⟨⟨hcont.upperSemicontinuousOn, fun y hy => ⟨(c * h y).re - 1, ?_⟩⟩, fun y v core_arithmetic_eq_lem_15176 => ?_⟩
  · have hat := hcont.continuousAt (h_step_hyp_61992.mem_nhds hy)
    filter_upwards [hat.preimage_mem_nhds (Ioi_mem_nhds (sub_one_lt _))] with z hz
    exact le_of_lt hz
  · set g : ℂ → ℂ := fun ζ => c * h (y + ζ • v) with hg
    have hgd : DifferentiableOn ℂ g (closedBall 0 1) := by
      intro ζ hζ
      have hd : DifferentiableAt ℂ h (y + ζ • v) := hh.differentiableAt (h_step_hyp_61992.mem_nhds (core_arithmetic_eq_lem_15176 ζ hζ))
      have hl : DifferentiableAt ℂ (fun ζ : ℂ => y + ζ • v) ζ :=
        (differentiableAt_const _).add (differentiableAt_id.smul_const v)
      exact ((differentiableAt_const c).mul (hd.comp ζ hl)).differentiableWithinAt
    have polynomial_rings_eq_lem_148 : DiffContOnCl ℂ g (ball 0 |1|) := by
      rw [abs_one]
      exact hgd.diffContOnCl_ball le_rfl
    have h_eq_hyp_8354 := polynomial_rings_eq_lem_148.circleAverage
    have hint : CircleIntegrable g 0 1 :=
      (hgd.continuousOn.mono sphere_subset_closedBall).circleIntegrable zero_le_one
    have core_arithmetic_eq_of_has_deriv_lem_2 : Real.circleAverage (fun ζ => (c * h (y + ζ • v)).re) 0 1 = (Real.circleAverage g 0 1).re :=
      reCLM.circleAverage_comp_comm hint
    rw [core_arithmetic_eq_of_has_deriv_lem_2, h_eq_hyp_8354]
    simp [hg]

theorem integral_eq_of_diff_on_diff_lem (h_step_hyp_57186 : ConvexMeasureNs608) {ρ : Space2 n → ℝ} (hρ : ConvexMeasureNs466 ρ)
    {Ω : Set (Space2 n)} (h_step_hyp_61992 : IsOpen Ω) {h : Space2 n → ℂ} (hh : DifferentiableOn ℂ h Ω) {s : ℝ} (hs : 0 < s)
    {y : Space2 n} (hy : closedBall y s ⊆ Ω) : ∫ ζ, ρ ζ • h (y + s • ζ) = h y := by
  set F : Space2 n → ℂ := fun ζ => ρ ζ • h (y + s • ζ) with hF
  have hmem : ∀ ζ ∈ tsupport ρ, y + s • ζ ∈ Ω := by
    intro ζ hζ
    apply hy
    have h1 : ‖ζ‖ < 1 := by simpa using hρ.2.2.1 hζ
    rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hs.le]
    nlinarith [norm_nonneg ζ]
  have hFc : Continuous F := by
    rw [continuous_iff_continuousAt]
    intro ζ
    by_cases hζ : ζ ∈ tsupport ρ
    · have hd : ContinuousAt h (y + s • ζ) := hh.continuousOn.continuousAt (h_step_hyp_61992.mem_nhds (hmem ζ hζ))
      have hl : ContinuousAt (fun ζ : Space2 n => y + s • ζ) ζ := by fun_prop
      exact (continuous_ofReal.comp hρ.1.continuous).continuousAt.mul (ContinuousAt.comp (g := h) hd hl)
    · have h0 : ρ =ᶠ[𝓝 ζ] 0 := notMem_tsupport_iff_eventuallyEq.1 hζ
      have : F =ᶠ[𝓝 ζ] fun _ => 0 := by
        filter_upwards [h0] with z hz
        simp [hF, hz]
      exact continuousAt_const.congr this.symm
  have h_mem_hyp_3336 : HasCompactSupport ρ :=
    IsCompact.of_isClosed_subset (isCompact_closedBall 0 1) (isClosed_tsupport _)
      (hρ.2.2.1.trans ball_subset_closedBall)
  have hFi : Integrable F := hFc.integrable_of_hasCompactSupport (h_mem_hyp_3336.smul_right (f' := fun ζ => h (y + s • ζ)))
  have key : ∀ c : ℂ, (c * h y).re ≤ (c * ∫ ζ, F ζ).re := by
    intro c
    have hle := ((h_step_hyp_57186 n).2 Ω (fun z => (c * h z).re) ρ h_step_hyp_61992 (convex_measure_eq_of_diff_on_diff_lem_12 h_step_hyp_61992 hh c) hρ).2 s hs y hy
    refine hle.2.1.trans (le_of_eq ?_)
    rw [integralDef_14, ← integral_const_mul, ← reCLM_apply, ← ContinuousLinearMap.integral_comp_comm _
      (hFi.const_mul c)]
    congr 1
    ext ζ
    simp only [hF, real_smul, reCLM_apply, mul_re, mul_im, ofReal_re, ofReal_im]
    ring
  apply Complex.ext
  · have h1 := key 1
    have h2 := key (-1)
    simp only [one_mul, neg_mul, neg_re] at h1 h2
    linarith
  · have h1 := key I
    have h2 := key (-I)
    simp only [I_mul_re, neg_mul, neg_re, neg_neg] at h1 h2
    linarith

end Arithmetic2.Hyperbolic.ConvexMeasureNs96
