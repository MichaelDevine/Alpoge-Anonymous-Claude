import Mathlib
import Proofs.ComplexAnalytic.MatrixLinearNs1428PolynomialRingsMvpoly
import Proofs.ComplexAnalytic.MatrixLinearNs1428Field
set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace OptimalSubvarieties.MatrixLinearNs1428
open Matrix Complex Filter Topology Metric MatrixLinearNs2372 MatrixLinearNs2372.MatrixLinearNs1428
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

theorem core_arithmetic_eq_lem_20616 : IsMatrixLinearEqPred450 := by
  intro complex_analytic_mem_lem_50 val_fld_2152 G m _ U f hsep v core_arithmetic_eq_lem_15176 hinj
  obtain ⟨ψ, hψ, h1, -⟩ := val_fld_2152 _ (fun y p => U.x y (f p)) v
    (analyticAt_pi_iff.2 fun p => analyticAt_pi_iff.1 (U.matrix_linear_eq_lem_6810 v core_arithmetic_eq_lem_15176) _) hinj
  obtain ⟨N, hN, h_step_hyp_12358, h_card_hyp_180⟩ := _root_.eventually_nhds_iff.1 h1
  obtain ⟨K, hK1, hK2, h_mvpoly_poly_eq_hyp_2⟩ := U.proper _ (isCompact_closedBall (U.x v) 1)
  have hO : IsOpen {y | y ∈ U.Ω ∧ ∃ γ ∈ U.Γ, complexAnalyticDef_36 γ y ∈ N} := isOpen_iff_mem_nhds.2 fun y ⟨hy, γ, hγ, h⟩ =>
    Filter.Eventually.and (U.isOpen.mem_nhds hy)
      ((((complex_analytic_mem_lem_50 G y).2 γ (U.schemes_curves_eq_lem_3268 γ hγ y hy)).1.continuousAt.eventually (h_step_hyp_12358.mem_nhds h)).mono fun _ h => ⟨γ, hγ, h⟩)
  have hc := ((hK2.diff hO).image_of_continuousOn (U.matrix_linear_eq_lem_6810.continuousOn.mono fun _ h => hK1 h.1)).isClosed
  refine ⟨ψ, hψ, hN v h_card_hyp_180, ?_⟩
  filter_upwards [closedBall_mem_nhds (U.x v) one_pos, hc.isOpen_compl.mem_nhds (by
    rintro ⟨y, hy, h⟩
    obtain ⟨γ, hγ, h2⟩ := hsep y (hK1 hy.1) v core_arithmetic_eq_lem_15176 h
    exact hy.2 ⟨hK1 hy.1, γ, hγ, h2 ▸ h_card_hyp_180⟩)]
  rintro _ h2 h3 ⟨y, hy, rfl⟩
  obtain ⟨γ, hγ, h4⟩ := h_mvpoly_poly_eq_hyp_2 y hy h2
  obtain ⟨h5, δ, hδ, core_arithmetic_eq_lem_23628⟩ : complexAnalyticDef_36 γ y ∈ {y | y ∈ U.Ω ∧ ∃ γ ∈ U.Γ, complexAnalyticDef_36 γ y ∈ N} :=
    by_contra fun h => h3 ⟨_, ⟨h4, h⟩, (U.schemes_curves_eq_lem_248 γ hγ y hy).2⟩
  rw [← (U.schemes_curves_eq_lem_248 γ hγ y hy).2, ← (U.schemes_curves_eq_lem_248 δ hδ _ h5).2]
  exact congrArg U.x (hN _ core_arithmetic_eq_lem_23628)

end OptimalSubvarieties.MatrixLinearNs1428
