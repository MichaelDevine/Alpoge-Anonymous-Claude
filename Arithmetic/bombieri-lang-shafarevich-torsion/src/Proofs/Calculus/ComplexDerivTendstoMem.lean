import Proofs.Measure.MeasureIntegrableIntegral24

noncomputable section

open Metric Set Filter Topology

namespace aux_sym_5167.AuxNs5459.AuxNs376.ComplexDerivNs24

variable {M : ℕ}

theorem mem_of_complex_lem_162 {S : Set (AuxStruct22 M)} (hS0 : (0 : AuxStruct22 M) ∉ S)
    (h_step_54115 : ∀ y ∈ S, ∀ c : ℂ, c ≠ 0 → c • y ∈ S) {u v : AuxStruct22 M} (hu : u ∈ S) (aux_sym_6589 : v ≠ 0)
    (huv : ∀ i j, u i * v j = u j * v i) : v ∈ S := by
  have hu0 : u ≠ 0 := fun h => hS0 (h ▸ hu)
  obtain ⟨i, hi⟩ : ∃ i, u i ≠ 0 := by
    by_contra aux_sym_3246
    exact hu0 (funext fun i => not_not.1 fun h => aux_sym_3246 ⟨i, h⟩)
  have h_step_41242 : v i ≠ 0 := by
    intro h_step_41242
    apply aux_sym_6589
    funext j
    have h := huv i j
    rw [h_step_41242, mul_zero] at h
    exact (mul_eq_zero.1 h).resolve_left hi
  have heq : v = (v i / u i) • u := by
    funext j
    have h := huv i j
    simp only [Pi.smul_apply, smul_eq_mul]
    field_simp
    linear_combination h
  rw [heq]
  exact h_step_54115 u hu _ (div_ne_zero h_step_41242 hi)

theorem complex_deriv_ne_zero_lem_13 {S : Set (AuxStruct22 M)} (hS0 : (0 : AuxStruct22 M) ∉ S)
    (h_step_54115 : ∀ y ∈ S, ∀ c : ℂ, c ≠ 0 → c • y ∈ S) {F : ℂ → AuxStruct22 M}
    (hF : DifferentiableOn ℂ F (ball 0 1)) (h_step_49295 : ∀ z ∈ ball (0 : ℂ) 1, F z ∈ insert 0 S)
    (hloc : ∀ z ∈ ball (0 : ℂ) 1, ∃ E : ℂ → AuxStruct22 M, ContinuousAt E z ∧ E z ∈ S ∧
      ∀ᶠ ζ in 𝓝 z, ∀ i j, E ζ i * F ζ j = E ζ j * F ζ i) (h0 : F 0 ≠ 0)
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
  have h_step_28353 : ∀ z ∈ ball (0 : ℂ) r,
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
    have h_step_25586 : z ∈ closedBall (0 : ℂ) r := ball_subset_closedBall hz
    obtain ⟨E, h_step_7328, h_step_39188, h_step_15780⟩ := hloc z (hsub h_step_25586)
    have aux_sym_8786 : ContinuousAt g z := (hga z h_step_25586).continuousAt
    have aux_sym_398 : ∀ i j, ∀ᶠ z' in 𝓝[≠] z, E z' i * g z' j - E z' j * g z' i = 0 := by
      intro i j
      filter_upwards [h_step_28353 z hz, nhdsWithin_le_nhds h_step_15780] with z' hz' hrel
      obtain ⟨he, aux_sym_8036, -⟩ := hz'
      have hP : P z' ≠ 0 := fun hP => aux_sym_8036 (by rw [he, hP, zero_smul])
      have h1 := hrel i j
      rw [he] at h1
      simp only [Pi.smul_apply, smul_eq_mul] at h1
      have h2 : P z' * (E z' i * g z' j - E z' j * g z' i) = 0 := by linear_combination h1
      exact (mul_eq_zero.1 h2).resolve_left hP
    refine mem_of_complex_lem_162 hS0 h_step_54115 h_step_39188 (hgne ⟨z, h_step_25586⟩) fun i j => ?_
    have hc : ContinuousAt (fun z' => E z' i * g z' j - E z' j * g z' i) z := by
      have h_step_53596 : ContinuousAt (fun z' => E z' i) z := (continuous_apply i).continuousAt.comp h_step_7328
      have h_step_4186 : ContinuousAt (fun z' => E z' j) z := (continuous_apply j).continuousAt.comp h_step_7328
      have hgi : ContinuousAt (fun z' => g z' i) z := (continuous_apply i).continuousAt.comp aux_sym_8786
      have h_step_9107 : ContinuousAt (fun z' => g z' j) z := (continuous_apply j).continuousAt.comp aux_sym_8786
      exact (h_step_53596.mul h_step_9107).sub (h_step_4186.mul hgi)
    have hT : Tendsto (fun z' => E z' i * g z' j - E z' j * g z' i) (𝓝[≠] z) (𝓝 0) :=
      tendsto_const_nhds.congr' (EventuallyEq.symm (aux_sym_398 i j))
    have := tendsto_nhds_unique (hc.tendsto.mono_left nhdsWithin_le_nhds) hT
    exact sub_eq_zero.1 this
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
      filter_upwards [h_step_28353 z hz, hgi] with z' hz' h_step_43908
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

end aux_sym_5167.AuxNs5459.AuxNs376.ComplexDerivNs24
