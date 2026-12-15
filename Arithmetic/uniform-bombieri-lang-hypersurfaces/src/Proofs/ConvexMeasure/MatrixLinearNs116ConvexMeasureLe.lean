import Proofs.PolynomialRings.MatrixLinearNs116SchemesCurvesNs708

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace Arithmetic2.MilnorWood.MatrixLinearNs116
open Hyperbolic (Space2 matrixNormSumDef)

namespace ConvexMeasureNs1610

theorem convex_measure_le_of_cont_tendsto_lem {v : ℂ → ℝ} {b : ℝ} (hb : 0 ≤ b) (hc : ContinuousOn v {s | 1 ≤ ‖s‖})
    (hlim : Tendsto v (Bornology.cobounded ℂ) (𝓝 0))
    (matrix_linear_exists_of_mvpoly_poly_lem_80 : ∀ s, 1 < ‖s‖ → 0 < v s → IsLocalMax v s → ∀ᶠ z in 𝓝 s, v z = v s)
    (h_step_hyp_41202 : ∀ s, ‖s‖ = 1 → v s ≤ b) {s : ℂ} (hs : 1 ≤ ‖s‖) : v s ≤ b := by
  by_contra hlt
  have hbs : b < v s := not_le.mp hlt
  have hpos : 0 < v s := hb.trans_lt hbs
  have polynomial_rings_eq_lem_148 : IsClosed {z : ℂ | 1 ≤ ‖z‖} := isClosed_le continuous_const continuous_norm
  have hK : IsCompact ({z : ℂ | 1 ≤ ‖z‖} ∩ v ⁻¹' Ici (v s)) := by
    refine Metric.isCompact_of_isClosed_isBounded (hc.preimage_isClosed_of_isClosed polynomial_rings_eq_lem_148 isClosed_Ici) ?_
    refine Bornology.IsBounded.subset ?_ inter_subset_right
    rw [Bornology.isBounded_def]
    filter_upwards [hlim.eventually (gt_mem_nhds hpos)] with z hz
    exact not_le.mpr hz
  obtain ⟨y, hy, h_step_hyp_18808⟩ := hK.exists_isMaxOn ⟨s, hs, le_refl (v s)⟩ (hc.mono inter_subset_left)
  have core_arithmetic_eq_lem_7230 : ∀ z : ℂ, 1 ≤ ‖z‖ → v z ≤ v y := fun z hz => by
    by_cases h : v s ≤ v z
    · exact h_step_hyp_18808 ⟨hz, h⟩
    · exact (not_le.mp h).le.trans hy.2
  have hK' : IsCompact ({z : ℂ | 1 ≤ ‖z‖} ∩ v ⁻¹' Ici (v y)) :=
    hK.of_isClosed_subset (hc.preimage_isClosed_of_isClosed polynomial_rings_eq_lem_148 isClosed_Ici)
      fun z hz => ⟨hz.1, le_trans (b := v y) hy.2 hz.2⟩
  obtain ⟨w, hw, h_step_hyp_21674⟩ := hK'.exists_isMaxOn ⟨y, hy.1, le_refl (v y)⟩ continuous_norm.continuousOn
  have h_step_hyp_14074 : v s ≤ v w := le_trans hy.2 hw.2
  have hw1 : 1 < ‖w‖ := lt_of_le_of_ne hw.1 fun h => absurd (h_step_hyp_41202 w h.symm) (not_le.mpr (hbs.trans_le h_step_hyp_14074))
  have h_step_hyp_47996 : ∀ᶠ z in 𝓝 w, 1 < ‖z‖ := (isOpen_lt continuous_const continuous_norm).mem_nhds hw1
  have hloc : IsLocalMax v w := h_step_hyp_47996.mono fun z hz => (core_arithmetic_eq_lem_7230 z hz.le).trans hw.2
  have hnorm : IsLocalMax (fun z : ℂ => ‖z‖) w := by
    filter_upwards [h_step_hyp_47996, matrix_linear_exists_of_mvpoly_poly_lem_80 w hw1 (hpos.trans_le h_step_hyp_14074) hloc] with z hz hz'
    exact h_step_hyp_21674 ⟨hz.le, show v y ≤ v z from hz' ▸ hw.2⟩
  have h_mem_hyp_3012 : Tendsto (fun t : ℝ => (t : ℂ) * w) (𝓝[>] 1) (𝓝 w) := by
    have : Continuous fun t : ℝ => (t : ℂ) * w := by fun_prop
    simpa using (this.tendsto 1).mono_left nhdsWithin_le_nhds
  obtain ⟨t, ht, core_arithmetic_eq_lem_1284⟩ := ((h_mem_hyp_3012.eventually hnorm).and self_mem_nhdsWithin).exists
  beta_reduce at ht
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith)] at ht
  nlinarith

theorem convex_measure_le_lem_1674 {u b K : ℝ} (hb : 0 ≤ b) (h : ∀ k : ℕ, u ^ k ≤ K * b ^ k) : u ≤ b := by
  by_contra hlt
  have hbu : b < u := not_le.mp hlt
  rcases hb.eq_or_lt with rfl | hb'
  · have := h 1
    simp at this
    linarith
  · obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt K ((one_lt_div hb').mpr hbu)
    rw [div_pow, lt_div_iff₀ (pow_pos hb' k)] at hk
    exact absurd (h k) (not_le.mpr hk)

end ConvexMeasureNs1610

end Arithmetic2.MilnorWood.MatrixLinearNs116
