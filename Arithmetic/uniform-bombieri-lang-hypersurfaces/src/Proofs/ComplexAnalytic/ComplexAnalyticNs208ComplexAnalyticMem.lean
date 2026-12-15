import Proofs.MatrixLinear.Log2SchemesCurves8

noncomputable section

open Metric Set Filter Topology

namespace Arithmetic2.Hyperbolic.Log2.ComplexAnalyticNs208

variable {M : ℕ}

theorem complex_analytic_mem_lem_130 {S : Set (Space2 M)} (hS0 : (0 : Space2 M) ∉ S)
    (h_mem_hyp_4196 : ∀ y ∈ S, ∀ c : ℂ, c ≠ 0 → c • y ∈ S) {u v : Space2 M} (hu : u ∈ S) (core_arithmetic_eq_lem_15176 : v ≠ 0)
    (huv : ∀ i j, u i * v j = u j * v i) : v ∈ S := by
  have hu0 : u ≠ 0 := fun h => hS0 (h ▸ hu)
  obtain ⟨i, hi⟩ : ∃ i, u i ≠ 0 := by
    by_contra core_arithmetic_eq_lem_7230
    exact hu0 (funext fun i => not_not.1 fun h => core_arithmetic_eq_lem_7230 ⟨i, h⟩)
  have h_eq_hyp_7176 : v i ≠ 0 := by
    intro h_eq_hyp_7176
    apply core_arithmetic_eq_lem_15176
    funext j
    have h := huv i j
    rw [h_eq_hyp_7176, mul_zero] at h
    exact (mul_eq_zero.1 h).resolve_left hi
  have heq : v = (v i / u i) • u := by
    funext j
    have h := huv i j
    simp only [Pi.smul_apply, smul_eq_mul]
    field_simp
    linear_combination h
  rw [heq]
  exact h_mem_hyp_4196 u hu _ (div_ne_zero h_eq_hyp_7176 hi)

theorem complex_analytic_ne_zero_of_diff_on_diff_lem {S : Set (Space2 M)} (hS0 : (0 : Space2 M) ∉ S)
    (h_mem_hyp_4196 : ∀ y ∈ S, ∀ c : ℂ, c ≠ 0 → c • y ∈ S) {F : ℂ → Space2 M}
    (hF : DifferentiableOn ℂ F (ball 0 1)) (h_mem_hyp_3848 : ∀ z ∈ ball (0 : ℂ) 1, F z ∈ insert 0 S)
    (hloc : ∀ z ∈ ball (0 : ℂ) 1, ∃ E : ℂ → Space2 M, ContinuousAt E z ∧ E z ∈ S ∧
      ∀ᶠ ζ in 𝓝 z, ∀ i j, E ζ i * F ζ j = E ζ j * F ζ i) (h0 : F 0 ≠ 0)
    {r : ℝ} (hr1 : r < 1) :
    ∃ G : ℂ → Space2 M, DifferentiableOn ℂ G (ball 0 r) ∧ (∀ z ∈ ball (0 : ℂ) r, G z ∈ S) ∧
      ∀ z ∈ ball (0 : ℂ) r, F z ≠ 0 → ∃ c : ℂ, c ≠ 0 ∧ G z = c • F z := by
  have hFa : AnalyticOnNhd ℂ F (ball 0 1) := hF.analyticOnNhd isOpen_ball
  have hsub : closedBall (0 : ℂ) r ⊆ ball 0 1 := closedBall_subset_ball hr1
  have hnz : ∀ u ∈ ball (0 : ℂ) 1, ∀ᶠ z in 𝓝[≠] u, F z ≠ 0 := by
    intro u hu
    refine (hFa u hu).eventually_eq_zero_or_eventually_ne_zero.resolve_left fun matrix_linear_eq_of_mvpoly_poly_lem_12 => h0 ?_
    exact hFa.eqOn_zero_of_preconnected_of_eventuallyEq_zero (convex_ball 0 1).isPreconnected hu matrix_linear_eq_of_mvpoly_poly_lem_12
      (mem_ball_self one_pos)
  have h_step_hyp_58956 : MeromorphicOn F (closedBall 0 r) := fun z hz => (hFa z (hsub hz)).meromorphicAt
  have htop : ∀ u : closedBall (0 : ℂ) r, meromorphicOrderAt F u ≠ ⊤ := by
    intro u htop
    rw [meromorphicOrderAt_eq_top_iff] at htop
    obtain ⟨z, hz⟩ := (htop.and (hnz u (hsub u.2))).exists
    exact hz.2 hz.1
  obtain ⟨g, hga, hgne, h_norm_hyp_92⟩ := h_step_hyp_58956.extract_zeros_poles htop
    ((MeromorphicOn.divisor F (closedBall 0 r)).finiteSupport (isCompact_closedBall 0 r))
  set P : ℂ → ℂ := ∏ᶠ u, (fun x => x - u) ^ MeromorphicOn.divisor F (closedBall (0 : ℂ) r) u
  have h_step_hyp_32146 : ∀ z ∈ ball (0 : ℂ) r,
      ∀ᶠ z' in 𝓝[≠] z, F z' = P z' • g z' ∧ F z' ≠ 0 ∧ F z' ∈ insert 0 S := by
    intro z hz
    have h_mem_hyp_1992 := ball_subset_closedBall hz
    have h1 := (mem_codiscreteWithin.1 h_norm_hyp_92) z h_mem_hyp_1992
    rw [disjoint_principal_right] at h1
    have h2 : ∀ᶠ z' in 𝓝[≠] z, z' ∈ ball (0 : ℂ) r := nhdsWithin_le_nhds (isOpen_ball.mem_nhds hz)
    filter_upwards [h1, h2, hnz z (hsub h_mem_hyp_1992)] with z' h_eq_hyp_8490 h2' h_eq_hyp_9622
    refine ⟨?_, h_eq_hyp_9622, h_mem_hyp_3848 z' (hsub (ball_subset_closedBall h2'))⟩
    by_contra coeff_ne_zero_of_val_lem
    exact h_eq_hyp_8490 ⟨ball_subset_closedBall h2', coeff_ne_zero_of_val_lem⟩
  refine ⟨g, fun z hz =>
    (hga z (ball_subset_closedBall hz)).differentiableAt.differentiableWithinAt, ?_, ?_⟩
  · intro z hz
    have h_mem_hyp_1992 : z ∈ closedBall (0 : ℂ) r := ball_subset_closedBall hz
    obtain ⟨E, h_closed_hyp_24, h_log_sum_mem_hyp_16, h_step_hyp_17878⟩ := hloc z (hsub h_mem_hyp_1992)
    have matrix_linear_mem_lem_2216 : ContinuousAt g z := (hga z h_mem_hyp_1992).continuousAt
    have matrix_linear_eq_of_mvpoly_poly_lem_12 : ∀ i j, ∀ᶠ z' in 𝓝[≠] z, E z' i * g z' j - E z' j * g z' i = 0 := by
      intro i j
      filter_upwards [h_step_hyp_32146 z hz, nhdsWithin_le_nhds h_step_hyp_17878] with z' hz' hrel
      obtain ⟨he, coeff_ne_zero_of_val_lem, -⟩ := hz'
      have hP : P z' ≠ 0 := fun hP => coeff_ne_zero_of_val_lem (by rw [he, hP, zero_smul])
      have h1 := hrel i j
      rw [he] at h1
      simp only [Pi.smul_apply, smul_eq_mul] at h1
      have h2 : P z' * (E z' i * g z' j - E z' j * g z' i) = 0 := by linear_combination h1
      exact (mul_eq_zero.1 h2).resolve_left hP
    refine complex_analytic_mem_lem_130 hS0 h_mem_hyp_4196 h_log_sum_mem_hyp_16 (hgne ⟨z, h_mem_hyp_1992⟩) fun i j => ?_
    have hc : ContinuousAt (fun z' => E z' i * g z' j - E z' j * g z' i) z := by
      have h_lt_hyp_2190 : ContinuousAt (fun z' => E z' i) z := (continuous_apply i).continuousAt.comp h_closed_hyp_24
      have h_coeff_hyp_8 : ContinuousAt (fun z' => E z' j) z := (continuous_apply j).continuousAt.comp h_closed_hyp_24
      have hgi : ContinuousAt (fun z' => g z' i) z := (continuous_apply i).continuousAt.comp matrix_linear_mem_lem_2216
      have h_ne_zero_hyp_298 : ContinuousAt (fun z' => g z' j) z := (continuous_apply j).continuousAt.comp matrix_linear_mem_lem_2216
      exact (h_lt_hyp_2190.mul h_ne_zero_hyp_298).sub (h_coeff_hyp_8.mul hgi)
    have hT : Tendsto (fun z' => E z' i * g z' j - E z' j * g z' i) (𝓝[≠] z) (𝓝 0) :=
      tendsto_const_nhds.congr' (EventuallyEq.symm (matrix_linear_eq_of_mvpoly_poly_lem_12 i j))
    have := tendsto_nhds_unique (hc.tendsto.mono_left nhdsWithin_le_nhds) hT
    exact sub_eq_zero.1 this
  · intro z hz h_step_hyp_10432
    have h_mem_hyp_1992 : z ∈ closedBall (0 : ℂ) r := ball_subset_closedBall hz
    obtain ⟨i, hi⟩ : ∃ i, g z i ≠ 0 := by
      by_contra core_arithmetic_eq_lem_7230
      exact hgne ⟨z, h_mem_hyp_1992⟩ (funext fun i => not_not.1 fun h => core_arithmetic_eq_lem_7230 ⟨i, h⟩)
    have matrix_linear_mem_lem_2216 : ContinuousAt g z := (hga z h_mem_hyp_1992).continuousAt
    have hFc : ContinuousAt F z := (hFa z (hsub h_mem_hyp_1992)).continuousAt
    have h_cont_hyp_130 : ContinuousAt (fun z' => g z' i) z := (continuous_apply i).continuousAt.comp matrix_linear_mem_lem_2216
    have h_cont_hyp_4 : ContinuousAt (fun z' => F z' i) z := (continuous_apply i).continuousAt.comp hFc
    have hgi : ∀ᶠ z' in 𝓝[≠] z, g z' i ≠ 0 := nhdsWithin_le_nhds (h_cont_hyp_130.eventually_ne hi)
    set μ : ℂ := F z i / g z i with h_step_hyp_50600
    have hT : Tendsto (fun z' => (F z' i / g z' i) • g z') (𝓝[≠] z) (𝓝 (μ • g z)) :=
      ((h_cont_hyp_4.div h_cont_hyp_130 hi).smul matrix_linear_mem_lem_2216).tendsto.mono_left nhdsWithin_le_nhds
    have hT' : Tendsto F (𝓝[≠] z) (𝓝 (μ • g z)) := by
      refine Tendsto.congr' ?_ hT
      filter_upwards [h_step_hyp_32146 z hz, hgi] with z' hz' h_step_hyp_49606
      have he := hz'.1
      have h1 : F z' i = P z' * g z' i := by rw [he]; rfl
      show (F z' i / g z' i) • g z' = F z'
      rw [h1, mul_div_assoc, div_self h_step_hyp_49606, mul_one, he]
    have h_norm_lt_hyp_86 : F z = μ • g z :=
      tendsto_nhds_unique (hFc.tendsto.mono_left nhdsWithin_le_nhds) hT'
    have hμ : μ ≠ 0 := by
      intro hμ
      apply h_step_hyp_10432
      rw [h_norm_lt_hyp_86, hμ, zero_smul]
    exact ⟨μ⁻¹, inv_ne_zero hμ, by rw [h_norm_lt_hyp_86, smul_smul, inv_mul_cancel₀ hμ, one_smul]⟩

end Arithmetic2.Hyperbolic.Log2.ComplexAnalyticNs208
