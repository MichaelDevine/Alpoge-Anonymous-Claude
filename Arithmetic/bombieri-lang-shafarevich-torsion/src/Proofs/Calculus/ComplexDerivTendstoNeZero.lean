import Proofs.MvPolynomial.MvpolyComplexDerivNeZero

noncomputable section

open Metric Set Filter Topology

namespace aux_sym_5167.AuxNs5459.AuxNs2580

variable {N M : ℕ}

theorem complex_deriv_ne_zero_lem_13 {S : Set (AuxStruct22 M)} (hS : complexDef_118 S) {F : ℂ → AuxStruct22 M}
    (hF : DifferentiableOn ℂ F (ball 0 1)) (h_step_49295 : ∀ z ∈ ball (0 : ℂ) 1, F z ∈ insert 0 S) (h0 : F 0 ≠ 0)
    {r : ℝ} (hr1 : r < 1) :
    ∃ G : ℂ → AuxStruct22 M, DifferentiableOn ℂ G (ball 0 r) ∧ (∀ z ∈ ball (0 : ℂ) r, G z ∈ S) ∧
      ∀ z ∈ ball (0 : ℂ) r, F z ≠ 0 → ∃ c : ℂ, c ≠ 0 ∧ G z = c • F z := by
  have hFa : AnalyticOnNhd ℂ F (ball 0 1) := hF.analyticOnNhd isOpen_ball
  have hsub : closedBall (0 : ℂ) r ⊆ ball 0 1 := closedBall_subset_ball hr1
  have hnz : ∀ u ∈ ball (0 : ℂ) 1, ∀ᶠ z in 𝓝[≠] u, F z ≠ 0 := by
    intro u hu
    refine (hFa u hu).eventually_eq_zero_or_eventually_ne_zero.resolve_left fun aux_sym_398 => h0 ?_
    exact hFa.eqOn_zero_of_preconnected_of_eventuallyEq_zero (convex_ball 0 1).isPreconnected hu aux_sym_398
      (mem_ball_self one_pos)
  have h_step_52181 : MeromorphicOn F (closedBall 0 r) := fun z hz => (hFa z (hsub hz)).meromorphicAt
  have htop : ∀ u : closedBall (0 : ℂ) r, meromorphicOrderAt F u ≠ ⊤ := by
    intro u htop
    rw [meromorphicOrderAt_eq_top_iff] at htop
    obtain ⟨z, hz⟩ := (htop.and (hnz u (hsub u.2))).exists
    exact hz.2 hz.1
  obtain ⟨g, hga, hgne, h_step_31969⟩ := h_step_52181.extract_zeros_poles htop
    ((MeromorphicOn.divisor F (closedBall 0 r)).finiteSupport (isCompact_closedBall 0 r))
  set P : ℂ → ℂ := ∏ᶠ u, (fun x => x - u) ^ MeromorphicOn.divisor F (closedBall (0 : ℂ) r) u
  have hloc : ∀ z ∈ ball (0 : ℂ) r,
      ∀ᶠ z' in 𝓝[≠] z, F z' = P z' • g z' ∧ F z' ≠ 0 ∧ F z' ∈ insert 0 S := by
    intro z hz
    have h_step_25586 := ball_subset_closedBall hz
    have h1 := (mem_codiscreteWithin.1 h_step_31969) z h_step_25586
    rw [disjoint_principal_right] at h1
    have h2 : ∀ᶠ z' in 𝓝[≠] z, z' ∈ ball (0 : ℂ) r := nhdsWithin_le_nhds (isOpen_ball.mem_nhds hz)
    filter_upwards [h1, h2, hnz z (hsub h_step_25586)] with z' h_step_48525 h2' h_step_54981
    refine ⟨?_, h_step_54981, h_step_49295 z' (hsub (ball_subset_closedBall h2'))⟩
    by_contra aux_sym_8036
    exact h_step_48525 ⟨ball_subset_closedBall h2', aux_sym_8036⟩
  refine ⟨g, fun z hz =>
    (hga z (ball_subset_closedBall hz)).differentiableAt.differentiableWithinAt, ?_, ?_⟩
  · intro z hz
    have aux_sym_398 : ∀ᶠ z' in 𝓝[≠] z, g z' ∈ insert 0 S := by
      filter_upwards [hloc z hz] with z' hz'
      obtain ⟨he, aux_sym_8036, aux_sym_7472⟩ := hz'
      have hP : P z' ≠ 0 := fun hP => aux_sym_8036 (by rw [he, hP, zero_smul])
      have := hS.2.2 _ (aux_sym_7472.resolve_left aux_sym_8036) (P z')⁻¹ (inv_ne_zero hP)
      rw [he, smul_smul, inv_mul_cancel₀ hP, one_smul] at this
      exact Or.inr this
    have aux_sym_446 : g z ∈ insert 0 S := hS.2.1.mem_of_tendsto
      ((hga z (ball_subset_closedBall hz)).continuousAt.tendsto.mono_left nhdsWithin_le_nhds) aux_sym_398
    exact aux_sym_446.resolve_left (hgne ⟨z, ball_subset_closedBall hz⟩)
  · intro z hz h_step_9177
    have h_step_25586 : z ∈ closedBall (0 : ℂ) r := ball_subset_closedBall hz
    obtain ⟨i, hi⟩ : ∃ i, g z i ≠ 0 := by
      by_contra aux_sym_3246
      exact hgne ⟨z, h_step_25586⟩ (funext fun i => not_not.1 fun h => aux_sym_3246 ⟨i, h⟩)
    have aux_sym_8786 : ContinuousAt g z := (hga z h_step_25586).continuousAt
    have hFc : ContinuousAt F z := (hFa z (hsub h_step_25586)).continuousAt
    have h_step_28074 : ContinuousAt (fun z' => g z' i) z := (continuous_apply i).continuousAt.comp aux_sym_8786
    have h_step_1817 : ContinuousAt (fun z' => F z' i) z := (continuous_apply i).continuousAt.comp hFc
    have hgi : ∀ᶠ z' in 𝓝[≠] z, g z' i ≠ 0 := nhdsWithin_le_nhds (h_step_28074.eventually_ne hi)
    set μ : ℂ := F z i / g z i with h_step_44800
    have hT : Tendsto (fun z' => (F z' i / g z' i) • g z') (𝓝[≠] z) (𝓝 (μ • g z)) :=
      ((h_step_1817.div h_step_28074 hi).smul aux_sym_8786).tendsto.mono_left nhdsWithin_le_nhds
    have hT' : Tendsto F (𝓝[≠] z) (𝓝 (μ • g z)) := by
      refine Tendsto.congr' ?_ hT
      filter_upwards [hloc z hz, hgi] with z' hz' h_step_43908
      have he := hz'.1
      have h1 : F z' i = P z' * g z' i := by rw [he]; rfl
      show (F z' i / g z' i) • g z' = F z'
      rw [h1, mul_div_assoc, div_self h_step_43908, mul_one, he]
    have h_step_47360 : F z = μ • g z :=
      tendsto_nhds_unique (hFc.tendsto.mono_left nhdsWithin_le_nhds) hT'
    have hμ : μ ≠ 0 := by
      intro hμ
      apply h_step_9177
      rw [h_step_47360, hμ, zero_smul]
    exact ⟨μ⁻¹, inv_ne_zero hμ, by rw [h_step_47360, smul_smul, inv_mul_cancel₀ hμ, one_smul]⟩

end aux_sym_5167.AuxNs5459.AuxNs2580
