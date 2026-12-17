import Proofs.Measure.MeasureMvpolyComplexLe4

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace aux_sym_5167.aux_sym_7962.AuxNs362
open AuxNs5459 (AuxStruct22 aux_sym_1914)

variable {n : ℕ}

theorem eventually_nhds_ne_zero_of_complex_lem_6 {η : ℂ → ℂ} {R : ℝ} (hη : DifferentiableOn ℂ η (ball 0 R)) {t₀ : ℂ}
    (h₀ : t₀ ∈ ball (0 : ℂ) R) (aux_sym_8036 : η t₀ ≠ 0) {t : ℂ} (ht : t ∈ ball (0 : ℂ) R) : ∀ᶠ s in 𝓝[≠] t, η s ≠ 0 := by
  have ha : AnalyticOnNhd ℂ η (ball 0 R) := hη.analyticOnNhd isOpen_ball
  rcases (ha t ht).eventually_eq_zero_or_eventually_ne_zero with h | h
  · exact absurd (ha.eqOn_zero_of_preconnected_of_eventuallyEq_zero (convex_ball 0 R).isPreconnected ht h h₀) aux_sym_8036
  · exact h

theorem complex_dist_ne_zero_of_deriv_lem {O : Set (AuxStruct22 n)} {h : AuxStruct22 n → ℂ} (hO : IsOpen O) (hh : DifferentiableOn ℂ h O)
    {ξ : AuxStruct22 n} (hξ : ξ ∈ O) (aux_sym_8036 : ∃ᶠ z in 𝓝 ξ, h z ≠ 0) : ∃ v : AuxStruct22 n, ∃ ρ > (0 : ℝ), ∀ z ∈ closedBall ξ ρ,
      (∀ t ∈ ball (0 : ℂ) 2, z + t • v ∈ O) ∧ ∀ t ∈ sphere (0 : ℂ) 1, h (z + t • v) ≠ 0 := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hO ξ hξ
  obtain ⟨z₀, hz₀, h_step_22955⟩ := (aux_sym_8036.and_eventually (ball_mem_nhds ξ (by positivity : 0 < ε / 4))).exists
  set w := z₀ - ξ with hw
  have hwn : ‖w‖ < ε / 4 := by simpa [hw, dist_eq_norm] using h_step_22955
  have hmem : ∀ z ∈ ball ξ (ε / 2), ∀ t ∈ ball (0 : ℂ) 2, z + t • w ∈ O := by
    intro z hz t ht
    refine hball (mem_ball_iff_norm.2 ?_)
    rw [mem_ball_iff_norm] at hz
    rw [mem_ball_zero_iff] at ht
    calc ‖z + t • w - ξ‖ = ‖(z - ξ) + t • w‖ := by congr 1; abel
      _ ≤ ‖z - ξ‖ + ‖t‖ * ‖w‖ := (norm_add_le _ _).trans (by rw [norm_smul])
      _ < ε := by nlinarith [norm_nonneg t, norm_nonneg w]
  have h_step_26704 : ξ ∈ ball ξ (ε / 2) := mem_ball_self (by positivity)
  have hη : DifferentiableOn ℂ (fun t : ℂ => h (ξ + t • w)) (ball 0 2) :=
    hh.comp (by fun_prop) fun t ht => hmem ξ h_step_26704 t ht
  have aux_sym_398 := eventually_nhds_ne_zero_of_complex_lem_6 hη (t₀ := 1) (by simp) (by simpa [hw] using hz₀) (t := 0) (by simp)
  obtain ⟨δ', aux_sym_5513, hsub⟩ := Metric.eventually_nhds_iff_ball.1 (eventually_nhdsWithin_iff.1 aux_sym_398)
  set δ : ℝ := min 1 (δ' / 2) with hδ
  have aux_sym_6035 : 0 < δ := lt_min one_pos (by positivity)
  have hδ1 : δ ≤ 1 := min_le_left _ _
  have hδ2 : δ < δ' := (min_le_right _ _).trans_lt (by linarith)
  have aux_sym_9897 : ∀ t ∈ ball (0 : ℂ) 2, t * δ ∈ ball (0 : ℂ) 2 := by
    intro t ht
    rw [mem_ball_zero_iff] at ht ⊢
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg aux_sym_6035.le]
    nlinarith [norm_nonneg t]
  have h_step_36366 : ∀ᶠ z in 𝓝 ξ, ∀ t ∈ sphere (0 : ℂ) 1, h (z + t • (δ : ℂ) • w) ≠ 0 := by
    refine (isCompact_sphere 0 1).eventually_forall_of_forall_eventually fun t ht => ?_
    have aux_sym_799 : ‖t‖ = 1 := mem_sphere_zero_iff_norm.1 ht
    have hn : ‖t * δ‖ = δ := by rw [norm_mul, aux_sym_799, one_mul, Complex.norm_real, Real.norm_of_nonneg aux_sym_6035.le]
    have aux_sym_7472 : ξ + t • (δ : ℂ) • w ∈ O := by
      rw [smul_smul]
      exact hmem ξ h_step_26704 _ (aux_sym_9897 t (by simp [aux_sym_799]))
    have hc : ContinuousAt (fun p : AuxStruct22 n × ℂ => h (p.1 + p.2 • (δ : ℂ) • w)) (ξ, t) :=
      ContinuousAt.comp (f := fun p : AuxStruct22 n × ℂ => p.1 + p.2 • (δ : ℂ) • w)
        (hh.continuousOn.continuousAt (hO.mem_nhds aux_sym_7472)) (by fun_prop)
    refine hc.eventually_ne ?_
    have h0 : t * δ ≠ 0 := by rw [← norm_pos_iff, hn]; exact aux_sym_6035
    simpa only [smul_smul] using hsub (t * δ) (by rw [mem_ball_zero_iff, hn]; exact hδ2) h0
  obtain ⟨ρ, hρ, h_step_28686⟩ := nhds_basis_closedBall.eventually_iff.1
    (h_step_36366.and (ball_mem_nhds ξ (by positivity : 0 < ε / 2)))
  refine ⟨(δ : ℂ) • w, ρ, hρ, fun z hz => ⟨fun t ht => ?_, (h_step_28686 hz).1⟩⟩
  rw [smul_smul]
  exact hmem z (h_step_28686 hz).2 _ (aux_sym_9897 t ht)

theorem measure_integral_eq_of_measurable_lem_2 {G : AuxStruct22 n → ℝ≥0∞} (hG : Measurable G) (v : AuxStruct22 n) (D : Set ℂ) :
    ∫⁻ z, ∫⁻ t in D, G (z + t • v) = volume D * ∫⁻ z, G z := by
  have hm : Measurable (Function.uncurry fun (z : AuxStruct22 n) (t : ℂ) => G (z + t • v)) :=
    hG.comp (by fun_prop : Continuous fun p : AuxStruct22 n × ℂ => p.1 + p.2 • v).measurable
  rw [lintegral_lintegral_swap hm.aemeasurable]
  simp only [lintegral_add_right_eq_self, lintegral_const, Measure.restrict_apply MeasurableSet.univ, univ_inter]
  rw [mul_comm]

theorem integral_complex_lt_of_measurable_lem_2 {G : AuxStruct22 n → ℝ≥0∞} (hG : Measurable G) (hfin : ∫⁻ z, G z < ⊤)
    (v : AuxStruct22 n) (R : ℝ) : ∀ᵐ z, ∫⁻ t in ball (0 : ℂ) R, G (z + t • v) < ⊤ := by
  have hm : Measurable (Function.uncurry fun (z : AuxStruct22 n) (t : ℂ) => G (z + t • v)) :=
    hG.comp (by fun_prop : Continuous fun p : AuxStruct22 n × ℂ => p.1 + p.2 • v).measurable
  refine ae_lt_top hm.lintegral_prod_right ?_
  rw [measure_integral_eq_of_measurable_lem_2 hG]
  exact ENNReal.mul_ne_top measure_ball_lt_top.ne hfin.ne

end aux_sym_5167.aux_sym_7962.AuxNs362
