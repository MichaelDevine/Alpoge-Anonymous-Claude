import Mathlib

namespace Arithmetic2.Roth.Positivity

open Filter Topology

theorem core_arithmetic_eventually_of_cont_lem_2 {μ : ℝ → ℝ} {P : ℝ → ℝ → ℂ} {x₀ : ℝ}
    (hμ : ContinuousAt μ x₀) (hP : ContinuousAt (Function.uncurry P) (x₀, 0))
    (hP0 : P x₀ 0 ≠ 0) (witt_subspace_prop_of_mvpoly_poly_lem_138 : ∀ᶠ x in 𝓝 x₀, μ x = 0 ∨ P x (μ x) = 0) (h0 : μ x₀ = 0) :
    ∀ᶠ x in 𝓝 x₀, μ x = 0 := by
  have h1 : ∀ᶠ q in 𝓝 (x₀, (0 : ℝ)), Function.uncurry P q ≠ 0 := hP.eventually_ne hP0
  have h2 : ContinuousAt (fun x => (x, μ x)) x₀ := continuousAt_id.prodMk hμ
  have h3 : Tendsto (fun x => (x, μ x)) (𝓝 x₀) (𝓝 (x₀, 0)) := by
    simpa [h0] using h2.tendsto
  filter_upwards [h3.eventually h1, witt_subspace_prop_of_mvpoly_poly_lem_138] with x hx hr
  exact hr.resolve_right hx

theorem core_arithmetic_le_of_cont_lem_4 {μ : ℝ → ℝ} {P : ℝ → ℝ → ℂ} {X : ℝ}
    (hμ : ContinuousOn μ (Set.Ioi X))
    (hP : ∀ x, X < x → ContinuousAt (Function.uncurry P) (x, 0))
    (hP0 : ∀ x, X < x → P x 0 ≠ 0) (witt_subspace_prop_of_mvpoly_poly_lem_138 : ∀ x, X < x → μ x = 0 ∨ P x (μ x) = 0)
    (matrix_linear_eq_of_mvpoly_poly_lem_12 : ∀ᶠ x in atTop, 0 ≤ μ x) {x : ℝ} (hx : X < x) : 0 ≤ μ x := by
  by_contra hneg
  push_neg at hneg
  obtain ⟨b₀, hb₀⟩ := eventually_atTop.1 matrix_linear_eq_of_mvpoly_poly_lem_12
  set b := max b₀ x with h_step_hyp_47810
  have hxb : x ≤ b := le_max_right _ _
  set S : Set ℝ := Set.Icc x b ∩ μ ⁻¹' Set.Ici 0 with h_step_hyp_29150
  have hsub : Set.Icc x b ⊆ Set.Ioi X := fun y hy => lt_of_lt_of_le hx hy.1
  have hS_closed : IsClosed S :=
    (hμ.mono hsub).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
  have h_le_hyp_6578 : b ∈ S := ⟨⟨hxb, le_rfl⟩, hb₀ b (le_max_left _ _)⟩
  have hbdd : BddBelow S := ⟨x, fun y hy => hy.1.1⟩
  have hz : sInf S ∈ S := hS_closed.csInf_mem ⟨b, h_le_hyp_6578⟩ hbdd
  set z := sInf S with h_step_hyp_18292
  have hxz : x < z := by
    rcases hz.1.1.eq_or_lt with h | h
    · exfalso
      have : 0 ≤ μ z := hz.2
      rw [← h] at this
      linarith
    · exact h
  have hlt : ∀ y, x ≤ y → y < z → μ y < 0 := by
    intro y hxy hyz
    by_contra hy
    push_neg at hy
    have hyS : y ∈ S := ⟨⟨hxy, hyz.le.trans hz.1.2⟩, hy⟩
    exact absurd (csInf_le hbdd hyS) (not_le.2 hyz)
  have h_eq_hyp_8498 : X < z := hx.trans hxz
  have hnhds : Set.Ioi X ∈ 𝓝 z := isOpen_Ioi.mem_nhds h_eq_hyp_8498
  have h_step_hyp_42264 : ContinuousAt μ z := hμ.continuousAt hnhds
  have h_step_hyp_47996 : ∀ᶠ y in 𝓝 z, 0 ≤ μ y := by
    rcases (show (0 : ℝ) ≤ μ z from hz.2).eq_or_lt with h | h
    · have hr : ∀ᶠ y in 𝓝 z, μ y = 0 ∨ P y (μ y) = 0 := by
        filter_upwards [hnhds] with y hy
        exact witt_subspace_prop_of_mvpoly_poly_lem_138 y hy
      filter_upwards [core_arithmetic_eventually_of_cont_lem_2 h_step_hyp_42264 (hP z h_eq_hyp_8498) (hP0 z h_eq_hyp_8498) hr h.symm] with y hy
      exact hy.ge
    · filter_upwards [h_step_hyp_42264.eventually (lt_mem_nhds h)] with y hy
      exact hy.le
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 h_step_hyp_47996
  set y := max x (z - ε / 2) with h_step_hyp_61354
  have hxy : x ≤ y := le_max_left _ _
  have hyz : y < z := max_lt hxz (by linarith)
  have hdist : dist y z < ε := by
    rw [Real.dist_eq, abs_sub_lt_iff]
    constructor
    · linarith
    · have : z - ε / 2 ≤ y := le_max_right _ _
      linarith
  exact absurd (hball hdist) (not_le.2 (hlt y hxy hyz))

end Arithmetic2.Roth.Positivity
