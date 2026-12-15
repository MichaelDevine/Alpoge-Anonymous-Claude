import Proofs.CoreArithmetic.HyperbolicCoreArithmeticEqPart4

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff ComplexOrder

namespace Arithmetic2.Hyperbolic.ConvexMeasureNs1976

private lemma deriv_le_lem_2 {v : ℂ → ℝ} {z : ℂ} (core_arithmetic_eq_lem_15176 : ContDiffAt ℝ 2 v z) (artin_galois_exists_of_submodule_matrix_lem : IsLocalMin v z)
    (w : ℂ) : 0 ≤ fderiv ℝ (fderiv ℝ v) z w w := by
  set φ : ℝ → ℝ := fun t => v (z + t • w)
  have matrix_linear_eq_of_mvpoly_poly_lem_12 : ∀ᶠ y in 𝓝 z, ContDiffAt ℝ 2 v y := core_arithmetic_eq_lem_15176.eventually (by simp)
  have hlc : Continuous (fun t : ℝ => z + t • w) := by fun_prop
  have h_step_hyp_45128 : Tendsto (fun t : ℝ => z + t • w) (𝓝 0) (𝓝 z) := by
    simpa using hlc.tendsto 0
  have matrixLinearDef_1242 : ∀ t : ℝ, HasDerivAt (fun s : ℝ => z + s • w) w t := fun t => by
    simpa using ((hasDerivAt_id t).smul_const w).const_add z
  have h_deriv_hyp_22 : deriv φ =ᶠ[𝓝 0] fun t => fderiv ℝ v (z + t • w) w := by
    filter_upwards [h_step_hyp_45128.eventually matrix_linear_eq_of_mvpoly_poly_lem_12] with t ht
    have hd : DifferentiableAt ℝ v (z + t • w) := ht.differentiableAt (by norm_num)
    exact (hd.hasFDerivAt.comp_hasDerivAt t (matrixLinearDef_1242 t)).deriv
  have hfd : DifferentiableAt ℝ (fderiv ℝ v) z :=
    (core_arithmetic_eq_lem_15176.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have has_deriv_eq_lem_62 : HasDerivAt (fun t : ℝ => fderiv ℝ v (z + t • w) w) (fderiv ℝ (fderiv ℝ v) z w w) 0 := by
    have h1 : HasFDerivAt (fderiv ℝ v) (fderiv ℝ (fderiv ℝ v) z) (z + (0 : ℝ) • w) := by
      simpa using hfd.hasFDerivAt
    have h3 : HasDerivAt (fun t : ℝ => fderiv ℝ v (z + t • w)) (fderiv ℝ (fderiv ℝ v) z w) 0 :=
      HasFDerivAt.comp_hasDerivAt (0 : ℝ) h1 (matrixLinearDef_1242 0)
    have h4 := h3.clm_apply (hasDerivAt_const (0 : ℝ) w)
    simpa using h4
  have hφ2 : deriv (deriv φ) 0 = fderiv ℝ (fderiv ℝ v) z w w := by
    rw [h_deriv_hyp_22.deriv_eq]; exact has_deriv_eq_lem_62.deriv
  by_contra hneg
  push Not at hneg
  have hφ1 : deriv φ 0 = 0 := by
    rw [h_deriv_hyp_22.eq_of_nhds]; simp [artin_galois_exists_of_submodule_matrix_lem.fderiv_eq_zero]
  have hcont : ContinuousAt φ 0 := by
    have : ContinuousAt v (z + (0 : ℝ) • w) := by simpa using core_arithmetic_eq_lem_15176.continuousAt
    exact ContinuousAt.comp (g := v) (f := fun t : ℝ => z + t • w) (x := (0 : ℝ)) this hlc.continuousAt
  have hmax : IsLocalMax φ 0 := isLocalMax_of_deriv_deriv_neg (by rw [hφ2]; exact hneg) hφ1 hcont
  have h_step_hyp_45424 : IsLocalMin φ 0 := by
    have hm : IsLocalMin v (z + (0 : ℝ) • w) := by simpa using artin_galois_exists_of_submodule_matrix_lem
    exact IsLocalMin.comp_continuous (g := fun t : ℝ => z + t • w) (b := (0 : ℝ)) hm hlc.continuousAt
  have hconst : ∀ᶠ t in 𝓝 (0 : ℝ), φ t = φ 0 := by
    filter_upwards [hmax, h_step_hyp_45424] with t h1 h2 using le_antisymm h1 h2
  have core_arithmetic_exists_lem_828 : deriv φ =ᶠ[𝓝 0] fun _ => (0 : ℝ) := by
    filter_upwards [hconst.eventually_nhds] with t ht
    have : φ =ᶠ[𝓝 t] fun _ => φ 0 := ht
    rw [this.deriv_eq]; simp
  have : deriv (deriv φ) 0 = 0 := by rw [core_arithmetic_exists_lem_828.deriv_eq]; simp
  linarith

theorem convex_measure_le_of_cont_lem_6 {v : ℂ → ℝ} {r : ℝ} (core_arithmetic_eq_lem_15176 : ∀ z ∈ ball (0 : ℂ) r, ContDiffAt ℝ 2 v z)
    (hc : ContinuousOn v (closedBall 0 r)) (hneg : ∀ z ∈ ball (0 : ℂ) r, derivDef_60 v z 1 < 0)
    (hb : ∀ z ∈ sphere (0 : ℂ) r, 0 ≤ v z) : ∀ z ∈ closedBall (0 : ℂ) r, 0 ≤ v z := by
  intro z hz
  by_contra hlt
  push Not at hlt
  obtain ⟨z₀, hz₀, artin_galois_exists_of_submodule_matrix_lem⟩ := (isCompact_closedBall (0 : ℂ) r).exists_isMinOn ⟨z, hz⟩ hc
  have abs_sum_le_lem_246 : v z₀ < 0 := lt_of_le_of_lt (artin_galois_exists_of_submodule_matrix_lem hz) hlt
  have h_mem_hyp_1750 : z₀ ∈ ball (0 : ℂ) r := by
    rcases (mem_closedBall.1 hz₀).lt_or_eq with h | h
    · exact mem_ball.2 h
    · exact absurd (hb z₀ (mem_sphere.2 h)) (not_le.2 abs_sum_le_lem_246)
  have hloc : IsLocalMin v z₀ :=
    artin_galois_exists_of_submodule_matrix_lem.isLocalMin (mem_of_superset (isOpen_ball.mem_nhds h_mem_hyp_1750) ball_subset_closedBall)
  have h1 := deriv_le_lem_2 (core_arithmetic_eq_lem_15176 z₀ h_mem_hyp_1750) hloc 1
  have h2 := deriv_le_lem_2 (core_arithmetic_eq_lem_15176 z₀ h_mem_hyp_1750) hloc (I • 1)
  have h3 := hneg z₀ h_mem_hyp_1750
  unfold derivDef_60 at h3
  linarith

end Arithmetic2.Hyperbolic.ConvexMeasureNs1976
