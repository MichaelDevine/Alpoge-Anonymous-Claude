import Proofs.CoreArithmetic.HyperbolicCoreArithmeticEqPart4

noncomputable section

open Metric Set Filter Topology
open scoped ContDiff

namespace Arithmetic2.Hyperbolic

private lemma matrix_linear_eq_of_lin_indep_lem_8 {N k : ℕ} (B : Fin k → Space2 N)
    (hB : LinearIndependent ℂ B) :
    ∃ Λ : Space2 N →L[ℂ] (Fin k → ℂ), ∀ j, Λ (B j) = Pi.single j 1 := by
  obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective (Fintype.linearCombination ℂ B)
    (LinearMap.ker_eq_bot.mpr hB.fintypeLinearCombination_injective)
  refine ⟨LinearMap.toContinuousLinearMap g, fun j => ?_⟩
  have h := congrArg (fun h => h (Pi.single j (1 : ℂ))) hg
  simpa using h

private lemma matrix_linear_eq_lem_7644 {n : ℕ} {M : Type} [NormedAddCommGroup M] [NormedSpace ℂ M]
    {f g : Space2 n →L[ℂ] M} (h : ∀ j, f (convexMeasureDef_898 j) = g (convexMeasureDef_898 j)) : f = g := by
  apply ContinuousLinearMap.coe_injective
  refine (Pi.basisFun ℂ (Fin n)).ext fun j => ?_
  simpa [convexMeasureDef_898] using h j

private lemma matrix_linear_eq_of_norm_lem_26 {N : ℕ} (ℓ : Space2 N →L[ℂ] ℂ) (k : Space2 N → ℝ)
    (y₀ : Space2 N) (r : ℝ) (hk : ContDiff ℝ ∞ k) (hr : r < ‖y₀‖)
    (witt_subspace_eq_zero_lem_174 : ∀ z, r < dist z y₀ → k z = 0) :
    IsMatrixLinearNeZeroPred2 fun y => k ((ℓ y)⁻¹ • y) := by
  refine ⟨?_, fun c y hc => ?_⟩
  · intro y hy
    have hy0 : y ≠ 0 := hy
    refine ContDiffAt.contDiffWithinAt ?_
    by_cases hℓ : ℓ y = 0
    · apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
      have h_step_hyp_18182 : 0 < ‖y‖ := norm_pos_iff.mpr hy0
      set R := ‖y₀‖ + r with hR
      have h1 : ∀ᶠ z in 𝓝 y, ‖y‖ / 2 < ‖z‖ :=
        continuousAt_const.eventually_lt continuous_norm.continuousAt (by linarith)
      have h2 : ∀ᶠ z in 𝓝 y, ‖ℓ z‖ * R < ‖y‖ / 2 := by
        refine ((continuous_norm.comp ℓ.continuous).mul continuous_const).continuousAt.eventually_lt
          continuousAt_const ?_
        simp [hℓ, h_step_hyp_18182]
      filter_upwards [h1, h2] with z matrix_linear_eq_lem_13028 hz2
      apply witt_subspace_eq_zero_lem_174
      by_cases hz : ℓ z = 0
      · simpa [hz, dist_eq_norm] using hr
      · have hpos : 0 < ‖ℓ z‖ := norm_pos_iff.mpr hz
        have h_eq_hyp_6070 : R < ‖(ℓ z)⁻¹ • z‖ := by
          rw [norm_smul, norm_inv, lt_inv_mul_iff₀ hpos]
          linarith
        have := norm_sub_norm_le ((ℓ z)⁻¹ • z) y₀
        rw [dist_eq_norm]
        linarith
    · have hp : ContDiffAt ℂ ∞ (fun y => (ℓ y)⁻¹ • y) y :=
        (ℓ.contDiff.contDiffAt.inv hℓ).smul contDiffAt_id
      exact hk.contDiffAt.comp y (hp.restrict_scalars ℝ)
  · refine congrArg k ?_
    by_cases hℓ : ℓ y = 0
    · simp [hℓ]
    · rw [map_smul, smul_eq_mul, smul_smul, mul_inv, mul_assoc, mul_comm (ℓ y)⁻¹ c, ← mul_assoc,
        inv_mul_cancel₀ hc, one_mul]

theorem ArtinGaloisNs2140 : CoreArithmeticNs144 := by
  intro N n χ t₀ ψ hχ hB hψ
  obtain ⟨Λ, hΛ⟩ := matrix_linear_eq_of_lin_indep_lem_8 _ hB
  set h_deriv_eq_hyp_34 := fderiv ℂ χ t₀
  set y₀ := χ t₀ with hy₀
  let ℓ : Space2 N →L[ℂ] ℂ := (ContinuousLinearMap.proj 0).comp Λ
  let L : Space2 N →L[ℂ] Space2 n :=
    ContinuousLinearMap.pi fun j => (ContinuousLinearMap.proj j.succ).comp Λ
  have h_step_hyp_14400 : ℓ y₀ = 1 := by
    have := hΛ 0
    simp [derivDef_128] at this
    simp [ℓ, y₀, this]
  have h_step_hyp_56390 : L y₀ = 0 := by
    have := hΛ 0
    simp [derivDef_128] at this
    ext j
    simp [L, y₀, this, Fin.succ_ne_zero]
  have h_step_hyp_42786 : ℓ.comp h_deriv_eq_hyp_34 = 0 := by
    refine matrix_linear_eq_lem_7644 fun j => ?_
    have := hΛ j.succ
    simp [derivDef_128] at this
    simp [ℓ, h_deriv_eq_hyp_34, this, (Fin.succ_ne_zero j).symm]
  have h_le_hyp_1704 : L.comp h_deriv_eq_hyp_34 = ContinuousLinearMap.id ℂ _ := by
    refine matrix_linear_eq_lem_7644 fun j => ?_
    have := hΛ j.succ
    simp [derivDef_128, convexMeasureDef_898] at this
    ext i
    simp [L, h_deriv_eq_hyp_34, convexMeasureDef_898, this, Pi.single_apply]
  have h_step_hyp_23934 : HasFDerivAt χ h_deriv_eq_hyp_34 t₀ := hχ.differentiableAt.hasFDerivAt
  set G : Space2 n → Space2 n := fun t => (ℓ (χ t))⁻¹ • L (χ t)
  have h_cont_hyp_150 : ContDiffAt ℂ ω G t₀ := by
    have h_step_hyp_18932 : ContDiffAt ℂ ω χ t₀ := hχ.contDiffAt
    exact ((ℓ.contDiff.contDiffAt.comp t₀ h_step_hyp_18932).inv (by simpa [y₀] using h_step_hyp_14400.symm ▸ one_ne_zero)).smul
      (L.contDiff.contDiffAt.comp t₀ h_step_hyp_18932)
  have h_eq_hyp_7670 : HasFDerivAt G ((ContinuousLinearEquiv.refl ℂ (Space2 n) : Space2 n →L[ℂ] Space2 n)) t₀ := by
    have h1 : HasFDerivAt (fun t => ℓ (χ t)) (ℓ.comp h_deriv_eq_hyp_34) t₀ := ℓ.hasFDerivAt.comp t₀ h_step_hyp_23934
    have h_eq_hyp_8490 := (hasDerivAt_inv (show ℓ (χ t₀) ≠ 0 by simp [← hy₀, h_step_hyp_14400])).hasFDerivAt.comp t₀ h1
    have h2 : HasFDerivAt (fun t => L (χ t)) (L.comp h_deriv_eq_hyp_34) t₀ := L.hasFDerivAt.comp t₀ h_step_hyp_23934
    refine (h_eq_hyp_8490.smul h2).congr_fderiv ?_
    rw [h_step_hyp_42786, h_le_hyp_1704]
    simp [← hy₀, h_step_hyp_14400, h_step_hyp_56390]
  have hn : (ω : WithTop ℕ∞) ≠ 0 := by simp
  set H := h_cont_hyp_150.localInverse h_eq_hyp_7670 hn
  have h_ne_zero_hyp_124 : ContDiffAt ℂ ω H (G t₀) := h_cont_hyp_150.to_localInverse h_eq_hyp_7670 hn
  have hleft : ∀ᶠ t in 𝓝 t₀, H (G t) = t := (h_cont_hyp_150.hasStrictFDerivAt' h_eq_hyp_7670 hn).eventually_left_inverse
  have h_step_hyp_48812 : G t₀ = L y₀ := by simp [G, ← hy₀, h_step_hyp_14400]
  have h_step_hyp_3098 : H (G t₀) = t₀ := hleft.self_of_nhds
  have polynomial_rings_eq_of_mvpoly_poly_lem_560 : ∀ᶠ z in 𝓝 y₀, ContDiffAt ℝ ∞ (fun z => ψ (H (L z))) z := by
    have h_le_hyp_12380 : Tendsto L (𝓝 y₀) (𝓝 (G t₀)) := by
      rw [h_step_hyp_48812]; exact L.continuous.tendsto y₀
    have h_eq_hyp_7448 : Tendsto H (𝓝 (G t₀)) (𝓝 t₀) := by
      simpa [h_step_hyp_3098] using h_ne_zero_hyp_124.continuousAt.tendsto
    have e1 : ∀ᶠ z in 𝓝 y₀, ContDiffAt ℂ ω H (L z) := h_le_hyp_12380.eventually (h_ne_zero_hyp_124.eventually (by simp))
    have e2 : ∀ᶠ z in 𝓝 y₀, ContDiffAt ℝ ∞ ψ (H (L z)) := h_le_hyp_12380.eventually (h_eq_hyp_7448.eventually hψ)
    filter_upwards [e1, e2] with z matrix_linear_eq_lem_13028 hz2
    exact hz2.comp z (((matrix_linear_eq_lem_13028.of_le le_top).restrict_scalars ℝ).comp z (L.contDiff.contDiffAt.restrict_scalars ℝ))
  obtain ⟨r₀, hr₀, hball⟩ := Metric.eventually_nhds_iff_ball.mp polynomial_rings_eq_of_mvpoly_poly_lem_560
  have h_norm_lt_hyp_8 : 0 < ‖y₀‖ := norm_pos_iff.mpr fun h => by simp [h] at h_step_hyp_14400
  set ρ := min (r₀ / 2) (‖y₀‖ / 2)
  have h_lt_hyp_184 : 0 < ρ := lt_min (by linarith) (by linarith)
  have hρr : ρ ≤ r₀ / 2 := min_le_left _ _
  have h_mem_hyp_240 : ρ ≤ ‖y₀‖ / 2 := min_le_right _ _
  let β : ContDiffBump y₀ := ⟨ρ / 2, ρ, by linarith, by linarith⟩
  let k : Space2 N → ℝ := fun z => β z * ψ (H (L z))
  have witt_subspace_eq_zero_lem_174 : ∀ z, ρ < dist z y₀ → k z = 0 := fun z hz => by
    simp [k, β.zero_of_le_dist (x := z) (by exact hz.le)]
  have hk : ContDiff ℝ ∞ k := by
    refine contDiff_iff_contDiffAt.mpr fun z => ?_
    by_cases hz : dist z y₀ < r₀
    · exact β.contDiff.contDiffAt.mul (hball z hz)
    · apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
      have hlt : ρ < dist z y₀ := by linarith [not_lt.mp hz]
      filter_upwards [continuousAt_const.eventually_lt
        (continuous_id.dist continuous_const).continuousAt hlt] with w hw
      exact witt_subspace_eq_zero_lem_174 w hw
  refine ⟨fun y => k ((ℓ y)⁻¹ • y), matrix_linear_eq_of_norm_lem_26 ℓ k y₀ ρ hk (by linarith) witt_subspace_eq_zero_lem_174, ?_⟩
  have h_step_hyp_18932 := hχ.continuousAt
  have hpc : ContinuousAt (fun t => (ℓ (χ t))⁻¹ • χ t) t₀ :=
    ((ℓ.continuous.continuousAt.comp h_step_hyp_18932).inv₀ (by simp [← hy₀, h_step_hyp_14400])).smul h_step_hyp_18932
  have matrix_linear_exists_lem_288 : Tendsto (fun t => (ℓ (χ t))⁻¹ • χ t) (𝓝 t₀) (𝓝 y₀) := by
    simpa [← hy₀, h_step_hyp_14400] using hpc.tendsto
  have core_arithmetic_prop_lem_2620 : ∀ᶠ t in 𝓝 t₀, (ℓ (χ t))⁻¹ • χ t ∈ closedBall y₀ (ρ / 2) :=
    matrix_linear_exists_lem_288.eventually (closedBall_mem_nhds y₀ (by linarith))
  filter_upwards [core_arithmetic_prop_lem_2620, hleft] with t core_arithmetic_eq_lem_1284 polynomial_rings_eq_lem_2624
  have hL : L ((ℓ (χ t))⁻¹ • χ t) = G t := by simp [G]
  simp only [k]
  rw [β.one_of_mem_closedBall core_arithmetic_eq_lem_1284, hL, polynomial_rings_eq_lem_2624, one_mul]

end Arithmetic2.Hyperbolic
