import Proofs.ComplexAnalytic.ComplexAnalyticNs6CoreArithmeticNs1034
set_option autoImplicit false

namespace PureShimura.ComplexAnalyticNs6
open MatrixLinearNs2372.MatrixLinearNs1428 OptimalSubvarieties.MatrixLinearNs1428

open Filter Topology

theorem abs_eq_lem_432 : IsComplexAnalyticEqPred72 := by
  intro hC g d e _ _ h S Γ hS hpre F F' hF
  rcases S.eq_empty_or_nonempty with hE | ⟨p0, hp0⟩
  · left
    intro p hp
    simp [hE] at hp
  obtain ⟨r, hr, 𝓑, -, h_finite_hyp_156, hcov⟩ := hS.loc p0.1 (hS.mem p0 hp0).1
  have hw0 : p0.1 ∈ Metric.ball p0.1 r := Metric.mem_ball_self hr
  obtain ⟨-, -, σ, h_step_hyp_19880, -⟩ := hcov p0 hp0 hw0
  obtain ⟨h_step_hyp_1806, hmem⟩ := h_finite_hyp_156 σ h_step_hyp_19880
  have h_step_hyp_1302 : IsOpen (Metric.ball p0.1 r) := Metric.isOpen_ball
  have hcomp : ∀ G : WittSubspaceNs134 g d e → ℂ, (∀ p ∈ S, AnalyticAt ℂ G p) →
      AnalyticOnNhd ℂ (fun w => G (w, σ w)) (Metric.ball p0.1 r) := fun G hG w hw =>
    AnalyticAt.comp (f := fun x => (x, σ x)) (hG _ (hmem w hw)) (analyticAt_id.prod (h_step_hyp_1806 w hw))
  have MatrixLinearNs2798 : ∀ G : WittSubspaceNs134 g d e → ℂ, (∀ p ∈ S, AnalyticAt ℂ G p) →
      (∀ w ∈ Metric.ball p0.1 r, G (w, σ w) = 0) → ∀ p ∈ S, G p = 0 := by
    intro G hG h0
    refine hC g d e h S Γ hS hpre G (fun p hp => (hG p hp).restrictScalars)
      ⟨p0.1, σ, (h_step_hyp_1806 _ hw0).continuousAt, ?_⟩
    filter_upwards [h_step_hyp_1302.mem_nhds hw0] with w hw
    exact ⟨hmem w hw, h0 w hw⟩
  by_cases h1 : ∀ w ∈ Metric.ball p0.1 r, F (w, σ w) = 0
  · exact Or.inl (MatrixLinearNs2798 F (fun p hp => (hF p hp).1) h1)
  · right
    push Not at h1
    obtain ⟨abelianHeightsDef_260, hw1, coeff_ne_zero_of_val_lem⟩ := h1
    have matrix_linear_eq_of_mvpoly_poly_lem_12 : (fun w => F' (w, σ w)) =ᶠ[𝓝 abelianHeightsDef_260] 0 := by
      filter_upwards [(hcomp F (fun p hp => (hF p hp).1) abelianHeightsDef_260 hw1).continuousAt.eventually_ne coeff_ne_zero_of_val_lem,
        h_step_hyp_1302.mem_nhds hw1] with w hw hwB
      exact (mul_eq_zero.1 (hF _ (hmem w hwB)).2.2).resolve_left hw
    exact MatrixLinearNs2798 F' (fun p hp => (hF p hp).2.1) fun w hw =>
      (hcomp F' fun p hp => (hF p hp).2.1).eqOn_zero_of_preconnected_of_eventuallyEq_zero
        (convex_ball _ _).isPreconnected hw1 matrix_linear_eq_of_mvpoly_poly_lem_12 hw

end PureShimura.ComplexAnalyticNs6
