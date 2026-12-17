module
public import Proofs.Topology.ComplexFilterEq3
public import Proofs.Calculus.ComplexDerivEventually12
public import Proofs.Topology.ComplexFilterNormLe

@[expose] public section

namespace AuxNs3019

open UpperHalfPlane Real Complex Filter Topology
open scoped MatrixGroups

private lemma complex_eq_lem_595 (τ : ℍ) : aux_sym_10519 (ofComplex (τ : ℂ)) = aux_sym_10519 τ := by
  rw [ofComplex_apply]

private lemma aux_sym_8655 :
    AnalyticOnNhd ℂ (fun z : ℂ => aux_sym_10519 (ofComplex z)) {z : ℂ | 0 < z.im} := by
  refine DifferentiableOn.analyticOnNhd (fun z hz => ?_) isOpen_upperHalfPlaneSet
  exact (complex_deriv_lem_27 ⟨z, hz⟩).differentiableAt.differentiableWithinAt

private lemma norm_log_lt_lem (r : ℝ) : ∃ τ : ℍ, r < log⁺ ‖aux_sym_10519 τ‖ := by
  set t : ℝ := max 1 (|r| + 101) with ht
  have aux_sym_799 : 1 ≤ t := le_max_left _ _
  have aux_sym_4050 : |r| + 101 ≤ t := le_max_right _ _
  have hpos : 0 < (Complex.I * t).im := by simp; linarith
  let τ : ℍ := ⟨Complex.I * t, hpos⟩
  have hfd : τ ∈ ModularGroup.fd := by
    refine ⟨?_, ?_⟩
    · change 1 ≤ normSq (Complex.I * t)
      rw [normSq_mul, normSq_I, normSq_ofReal]
      nlinarith
    · change |(Complex.I * t).re| ≤ 1 / 2
      simp
  have aux_sym_6739 : τ.im = t := by
    change (Complex.I * t).im = t
    simp
  have h := aux_lem_20320 τ hfd
  rw [aux_sym_6739] at h
  have hπ : 1 ≤ 2 * π := by linarith [pi_gt_three]
  refine ⟨τ, ?_⟩
  have h1 := (abs_le.1 h).1
  have h2 : t ≤ 2 * π * t := by nlinarith
  linarith [le_abs_self r]

private lemma aux_lem_22981 : IsOpen (Set.range aux_sym_10519) := by
  have hU : IsPreconnected {z : ℂ | 0 < z.im} :=
    (convex_halfSpace_im_gt 0).isPreconnected
  rcases aux_sym_8655.is_constant_or_isOpen hU with ⟨w, hw⟩ | h
  · exfalso
    obtain ⟨τ, hτ⟩ := norm_log_lt_lem (log⁺ ‖w‖)
    have := hw τ τ.im_pos
    rw [complex_eq_lem_595] at this
    rw [this] at hτ
    exact lt_irrefl _ hτ
  · have himage : (fun z : ℂ => aux_sym_10519 (ofComplex z)) '' {z : ℂ | 0 < z.im} = Set.range aux_sym_10519 := by
      ext w
      constructor
      · rintro ⟨z, -, rfl⟩
        exact ⟨_, rfl⟩
      · rintro ⟨τ, rfl⟩
        exact ⟨τ, τ.im_pos, complex_eq_lem_595 τ⟩
    rw [← himage]
    exact h _ subset_rfl isOpen_upperHalfPlaneSet
private lemma aux_lem_20853 : IsClosed (Set.range aux_sym_10519) := by
  refine isClosed_of_closure_subset fun w hw => ?_
  obtain ⟨x, hxS, hxw⟩ := mem_closure_iff_seq_limit.1 hw
  choose τ hτ using hxS
  choose g hg using fun n => ModularGroup.exists_smul_mem_fd (τ n)
  set σ : ℕ → ℍ := fun n => g n • τ n with hσ
  have h_step_28580 : ∀ n, aux_sym_10519 (σ n) = x n := fun n => by rw [hσ, aux_eq_lem_5892, hτ]
  obtain ⟨B, hB⟩ := hxw.norm.bddAbove_range
  have hxB : ∀ n, ‖x n‖ ≤ B := fun n => hB ⟨n, rfl⟩
  set C : ℝ := log⁺ B + 100 with hC
  have aux_sym_9176 : 0 ≤ C := by have := posLog_nonneg (x := B); linarith
  have hπ : 1 ≤ 2 * π := by linarith [pi_gt_three]
  have him_le : ∀ n, (σ n).im ≤ C := fun n => by
    have h := (abs_le.1 (aux_lem_20320 (σ n) (hg n))).1
    have aux_sym_5417 : log⁺ ‖aux_sym_10519 (σ n)‖ ≤ log⁺ B := by
      rw [h_step_28580]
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
    have aux_sym_8919 := (hg n).2
    have h_step_2675 : |(σ n : ℂ).re| ≤ 1 / 2 := aux_sym_8919
    have h_step_48710 : |(σ n : ℂ).im| ≤ C := by
      change |(σ n).im| ≤ C
      rw [abs_of_pos (σ n).im_pos]
      exact him_le n
    linarith
  obtain ⟨a, -, φ, hφ, hlim⟩ := tendsto_subseq_of_bounded Metric.isBounded_closedBall hmem
  have ha : 1 / 2 ≤ a.im :=
    ge_of_tendsto ((Complex.continuous_im.tendsto a).comp hlim)
      (Eventually.of_forall fun n => him_ge (φ n))
  let τ₀ : ℍ := ⟨a, by linarith⟩
  have h₁ : Tendsto (fun n => aux_sym_10519 (σ (φ n))) atTop (𝓝 (aux_sym_10519 τ₀)) := by
    have hc := (complex_deriv_lem_27 τ₀).continuousAt.tendsto.comp hlim
    simpa only [Function.comp_def, complex_eq_lem_595] using hc
  have h₂ : Tendsto (fun n => aux_sym_10519 (σ (φ n))) atTop (𝓝 w) := by
    simpa only [Function.comp_def, h_step_28580] using hxw.comp hφ.tendsto_atTop
  exact ⟨τ₀, tendsto_nhds_unique h₁ h₂⟩

theorem aux_surjective_lem_14 : Function.Surjective aux_sym_10519 :=
  Set.range_eq_univ.1 (IsClopen.eq_univ ⟨aux_lem_20853, aux_lem_22981⟩
    (Set.range_nonempty aux_sym_10519))

end AuxNs3019
