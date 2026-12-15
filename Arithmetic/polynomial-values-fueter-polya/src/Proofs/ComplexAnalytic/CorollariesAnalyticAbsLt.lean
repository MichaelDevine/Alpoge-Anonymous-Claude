module
public import Proofs.CoreArithmetic.CorollariesCoreArithmeticMemPart5
public import Proofs.CoreArithmetic.CorollariesDerivEq2
public import Proofs.CoreArithmetic.CorollariesCoreArithmeticLePart6

@[expose] public section

namespace Corollaries

open UpperHalfPlane Real Complex Filter Topology
open scoped MatrixGroups

private lemma analytic_abs_lt_lem_2 (τ : ℍ) : discrMatrixDef (ofComplex (τ : ℂ)) = discrMatrixDef τ := by
  rw [ofComplex_apply]

private lemma analytic_abs_lt_lem :
    AnalyticOnNhd ℂ (fun z : ℂ => discrMatrixDef (ofComplex z)) {z : ℂ | 0 < z.im} := by
  refine DifferentiableOn.analyticOnNhd (fun z hz => ?_) isOpen_upperHalfPlaneSet
  exact (discr_has_deriv_eq_lem ⟨z, hz⟩).differentiableAt.differentiableWithinAt

private lemma norm_lt_lem_66 (r : ℝ) : ∃ τ : ℍ, r < log⁺ ‖discrMatrixDef τ‖ := by
  set t : ℝ := max 1 (|r| + 101) with ht
  have core_arithmetic_eq_lem_1284 : 1 ≤ t := le_max_left _ _
  have polynomial_rings_eq_lem_2624 : |r| + 101 ≤ t := le_max_right _ _
  have hpos : 0 < (Complex.I * t).im := by simp; linarith
  let τ : ℍ := ⟨Complex.I * t, hpos⟩
  have hfd : τ ∈ ModularGroup.fd := by
    refine ⟨?_, ?_⟩
    · change 1 ≤ normSq (Complex.I * t)
      rw [normSq_mul, normSq_I, normSq_ofReal]
      nlinarith
    · change |(Complex.I * t).re| ≤ 1 / 2
      simp
  have core_arithmetic_eq_of_has_deriv_lem : τ.im = t := by
    change (Complex.I * t).im = t
    simp
  have h := core_arithmetic_eq_lem_15726 τ hfd
  rw [core_arithmetic_eq_of_has_deriv_lem] at h
  have hπ : 1 ≤ 2 * π := by linarith [pi_gt_three]
  refine ⟨τ, ?_⟩
  have h1 := (abs_le.1 h).1
  have h2 : t ≤ 2 * π * t := by nlinarith
  linarith [le_abs_self r]

private lemma abs_lt_lem_372 : IsOpen (Set.range discrMatrixDef) := by
  have hU : IsPreconnected {z : ℂ | 0 < z.im} :=
    (convex_halfSpace_im_gt 0).isPreconnected
  rcases analytic_abs_lt_lem.is_constant_or_isOpen hU with ⟨w, hw⟩ | h
  · exfalso
    obtain ⟨τ, hτ⟩ := norm_lt_lem_66 (log⁺ ‖w‖)
    have := hw τ τ.im_pos
    rw [analytic_abs_lt_lem_2] at this
    rw [this] at hτ
    exact lt_irrefl _ hτ
  · have himage : (fun z : ℂ => discrMatrixDef (ofComplex z)) '' {z : ℂ | 0 < z.im} = Set.range discrMatrixDef := by
      ext w
      constructor
      · rintro ⟨z, -, rfl⟩
        exact ⟨_, rfl⟩
      · rintro ⟨τ, rfl⟩
        exact ⟨τ, τ.im_pos, analytic_abs_lt_lem_2 τ⟩
    rw [← himage]
    exact h _ subset_rfl isOpen_upperHalfPlaneSet
private lemma closed_eq_lem_20 : IsClosed (Set.range discrMatrixDef) := by
  refine isClosed_of_closure_subset fun w hw => ?_
  obtain ⟨x, hxS, hxw⟩ := mem_closure_iff_seq_limit.1 hw
  choose τ hτ using hxS
  choose g hg using fun n => ModularGroup.exists_smul_mem_fd (τ n)
  set σ : ℕ → ℍ := fun n => g n • τ n with hσ
  have h_step_hyp_32424 : ∀ n, discrMatrixDef (σ n) = x n := fun n => by rw [hσ, core_arithmetic_mem_lem_484, hτ]
  obtain ⟨B, hB⟩ := hxw.norm.bddAbove_range
  have hxB : ∀ n, ‖x n‖ ≤ B := fun n => hB ⟨n, rfl⟩
  set C : ℝ := log⁺ B + 100 with hC
  have val_fld_5594 : 0 ≤ C := by have := posLog_nonneg (x := B); linarith
  have hπ : 1 ≤ 2 * π := by linarith [pi_gt_three]
  have him_le : ∀ n, (σ n).im ≤ C := fun n => by
    have h := (abs_le.1 (core_arithmetic_eq_lem_15726 (σ n) (hg n))).1
    have diff_on_diff_exists_lem_8 : log⁺ ‖discrMatrixDef (σ n)‖ ≤ log⁺ B := by
      rw [h_step_hyp_32424]
      exact posLog_le_posLog (by linarith [norm_nonneg (x n)]) (hxB n)
    have hpos := (σ n).im_pos
    have h2 : (σ n).im ≤ 2 * π * (σ n).im := by nlinarith
    linarith
  have him_ge : ∀ n, 1 / 2 ≤ (σ n).im := fun n => by
    have h := ModularGroup.three_le_four_mul_im_sq_of_mem_fd (hg n)
    have hpos := (σ n).im_pos
    nlinarith
  have hmem : ∀ n, (σ n : ℂ) ∈ Metric.closedBall (0 : ℂ) (1 / 2 + C) := fun n => by
    rw [mem_closedBall_zero_iff]
    refine (norm_le_abs_re_add_abs_im _).trans ?_
    have core_arithmetic_eq_of_has_deriv_lem_2 := (hg n).2
    have h_cont_hyp_12 : |(σ n : ℂ).re| ≤ 1 / 2 := core_arithmetic_eq_of_has_deriv_lem_2
    have h_cont_hyp_250 : |(σ n : ℂ).im| ≤ C := by
      change |(σ n).im| ≤ C
      rw [abs_of_pos (σ n).im_pos]
      exact him_le n
    linarith
  obtain ⟨a, -, φ, hφ, hlim⟩ := tendsto_subseq_of_bounded Metric.isBounded_closedBall hmem
  have ha : 1 / 2 ≤ a.im :=
    ge_of_tendsto ((Complex.continuous_im.tendsto a).comp hlim)
      (Eventually.of_forall fun n => him_ge (φ n))
  let τ₀ : ℍ := ⟨a, by linarith⟩
  have h₁ : Tendsto (fun n => discrMatrixDef (σ (φ n))) atTop (𝓝 (discrMatrixDef τ₀)) := by
    have hc := (discr_has_deriv_eq_lem τ₀).continuousAt.tendsto.comp hlim
    simpa only [Function.comp_def, analytic_abs_lt_lem_2] using hc
  have h₂ : Tendsto (fun n => discrMatrixDef (σ (φ n))) atTop (𝓝 w) := by
    simpa only [Function.comp_def, h_step_hyp_32424] using hxw.comp hφ.tendsto_atTop
  exact ⟨τ₀, tendsto_nhds_unique h₁ h₂⟩

theorem surj_eq_lem_12 : Function.Surjective discrMatrixDef :=
  Set.range_eq_univ.1 (IsClopen.eq_univ ⟨closed_eq_lem_20, abs_lt_lem_372⟩
    (Set.range_nonempty discrMatrixDef))

end Corollaries
