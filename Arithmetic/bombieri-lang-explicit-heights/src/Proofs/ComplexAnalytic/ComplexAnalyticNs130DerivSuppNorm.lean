import Proofs.ConvexMeasure.HyperbolicMatrixNormSum

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff

namespace Arithmetic2.Hyperbolic.ComplexAnalyticNs130

theorem deriv_supp_norm_le_lem (n : ℕ) : ∃ χ : Space2 n → ℝ, ∃ δ > (0 : ℝ), ∃ K : ℝ, ContDiff ℝ ∞ χ ∧
    (∀ z, χ z ∈ Icc (0 : ℝ) 1) ∧ (∀ z ∈ ball 0 δ, χ z = 1) ∧ tsupport χ ⊆ closedBall 0 (1 / 2) ∧
    ∀ z, ‖fderiv ℝ χ z‖ ≤ K := by
  let φ : ContDiffBump (0 : ℝ) := ⟨1 / 16, 1 / 4, by norm_num, by norm_num⟩
  let χ : Space2 n → ℝ := fun z => ∏ j, φ (‖z j‖ ^ 2)
  have hsmooth : ContDiff ℝ ∞ χ := by
    apply contDiff_prod
    intro j _
    exact φ.contDiff.comp ((contDiff_norm_sq ℝ).comp (contDiff_apply ℝ ℂ j))
  have hsupp : Function.support χ ⊆ ball (0 : Space2 n) (1 / 2) := by
    intro z hz
    rw [mem_ball_zero_iff, pi_norm_lt_iff (by norm_num)]
    intro j
    have h0 : φ (‖z j‖ ^ 2) ≠ 0 := by
      intro h0
      exact hz (Finset.prod_eq_zero (Finset.mem_univ j) h0)
    have hm : ‖z j‖ ^ 2 ∈ ball (0 : ℝ) (1 / 4) := by
      rw [← φ.support_eq]
      exact h0
    rw [mem_ball_zero_iff, Real.norm_eq_abs, abs_of_nonneg (by positivity)] at hm
    nlinarith [norm_nonneg (z j)]
  have primeSpectrumIdealPrimeDef : tsupport χ ⊆ closedBall 0 (1 / 2) :=
    closure_minimal (hsupp.trans ball_subset_closedBall) isClosed_closedBall
  have hcs : HasCompactSupport χ := (isCompact_closedBall _ _).of_isClosed_subset (isClosed_tsupport _) primeSpectrumIdealPrimeDef
  obtain ⟨K, hK⟩ := (hsmooth.continuous_fderiv (by simp)).bounded_above_of_compact_support
    (hcs.fderiv (𝕜 := ℝ))
  refine ⟨χ, 1 / 4, by norm_num, K, hsmooth, fun z => ⟨?_, ?_⟩, fun z hz => ?_, primeSpectrumIdealPrimeDef, hK⟩
  · exact Finset.prod_nonneg fun j _ => φ.nonneg
  · exact Finset.prod_le_one₀ (fun j _ => φ.nonneg) fun j _ => φ.le_one
  · apply Finset.prod_eq_one
    intro j _
    apply φ.one_of_mem_closedBall
    rw [mem_closedBall_zero_iff, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have hj : ‖z j‖ < 1 / 4 := lt_of_le_of_lt (norm_le_pi_norm z j) (mem_ball_zero_iff.mp hz)
    show ‖z j‖ ^ 2 ≤ 1 / 16
    nlinarith [norm_nonneg (z j)]


theorem supp_subset_of_analytic_deriv_lem {n : ℕ} {χ : Space2 n → ℝ} {δ K : ℝ} (hχ : ContDiff ℝ ∞ χ)
    (h1 : ∀ z ∈ ball 0 δ, χ z = 1)
    (hsupp : tsupport χ ⊆ closedBall 0 (1 / 2)) (hK : ∀ z, ‖fderiv ℝ χ z‖ ≤ K)
    {H : Space2 n → ℂ} {y : Space2 n} {ρ : ℝ} (hρ : 0 < ρ) (hH : AnalyticOnNhd ℂ H (ball y ρ)) :
    ContDiff ℝ ∞ (fun z => (χ (ρ⁻¹ • (z - y)) : ℂ) * H z) ∧
    HasCompactSupport (fun z => (χ (ρ⁻¹ • (z - y)) : ℂ) * H z) ∧
    tsupport (fun z => (χ (ρ⁻¹ • (z - y)) : ℂ) * H z) ⊆ closedBall y (ρ / 2) ∧
    (∀ z ∈ ball y (δ * ρ), (χ (ρ⁻¹ • (z - y)) : ℂ) * H z = H z) ∧
    ∀ z, matrixNormSumDef (fun j => derivDef_32 (fun z => (χ (ρ⁻¹ • (z - y)) : ℂ) * H z) z (convexMeasureDef_898 j)) ≤
      if δ * ρ ≤ ‖z - y‖ ∧ ‖z - y‖ ≤ ρ / 2 then n * K ^ 2 / ρ ^ 2 * ‖H z‖ ^ 2 else 0 := by
  set c : Space2 n → ℝ := fun z => χ (ρ⁻¹ • (z - y)) with hc
  set g : Space2 n → ℂ := fun z => (c z : ℂ) * H z with hg
  have hnorm : ∀ z, ‖ρ⁻¹ • (z - y)‖ = ‖z - y‖ / ρ := by
    intro z
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hρ, inv_mul_eq_div]
  have matrix_linear_le_lem_796 : ∀ z ∈ ball y (δ * ρ), c z = 1 := by
    intro z hz
    apply h1
    rw [mem_ball_zero_iff, hnorm, div_lt_iff₀ hρ]
    exact mem_ball_iff_norm.mp hz
  have h_supp_subset_hyp : Function.support g ⊆ closedBall y (ρ / 2) := by
    intro z hz
    have hcz : c z ≠ 0 := by
      intro h0
      apply hz
      simp [hg, h0]
    have hm : ρ⁻¹ • (z - y) ∈ closedBall (0 : Space2 n) (1 / 2) := hsupp (subset_tsupport _ hcz)
    rw [mem_closedBall_zero_iff, hnorm, div_le_iff₀ hρ] at hm
    rw [mem_closedBall_iff_norm]
    linarith
  have h_supp_subset_hyp_36 : tsupport g ⊆ closedBall y (ρ / 2) := closure_minimal h_supp_subset_hyp isClosed_closedBall
  have hcs : HasCompactSupport g := (isCompact_closedBall _ _).of_isClosed_subset (isClosed_tsupport _) h_supp_subset_hyp_36
  have witt_subspace_eq_zero_lem_174 : ∀ z, ρ / 2 < ‖z - y‖ → g =ᶠ[𝓝 z] 0 := by
    intro z hz
    apply notMem_tsupport_iff_eventuallyEq.mp
    intro hm
    have := h_supp_subset_hyp_36 hm
    rw [mem_closedBall_iff_norm] at this
    linarith
  have hcd : ∀ z, HasFDerivAt c ((fderiv ℝ χ (ρ⁻¹ • (z - y))).comp
      (ρ⁻¹ • ContinuousLinearMap.id ℝ (Space2 n))) z := by
    intro z
    have h_eq_hyp_8490 : HasFDerivAt (fun z : Space2 n => ρ⁻¹ • (z - y)) (ρ⁻¹ • ContinuousLinearMap.id ℝ (Space2 n)) z :=
      ((hasFDerivAt_id z).sub_const y).const_smul ρ⁻¹
    exact (hχ.differentiable (by simp) _).hasFDerivAt.comp z h_eq_hyp_8490
  have h_deriv_norm_le_hyp_4 : ∀ z v, |fderiv ℝ c z v| ≤ K / ρ * ‖v‖ := by
    intro z v
    rw [(hcd z).fderiv, ContinuousLinearMap.comp_apply, smul_apply,
      ContinuousLinearMap.id_apply, ← Real.norm_eq_abs]
    calc ‖fderiv ℝ χ (ρ⁻¹ • (z - y)) (ρ⁻¹ • v)‖ ≤ ‖fderiv ℝ χ (ρ⁻¹ • (z - y))‖ * ‖ρ⁻¹ • v‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ ≤ K * (ρ⁻¹ * ‖v‖) := by
          rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hρ]
          exact mul_le_mul_of_nonneg_right (hK _) (by positivity)
      _ = K / ρ * ‖v‖ := by ring
  have sumDef_264 : ∀ z ∈ ball y ρ, ∀ v, derivDef_32 g z v =
      H z * (((fderiv ℝ c z v : ℝ) : ℂ) + I * ((fderiv ℝ c z (I • v) : ℝ) : ℂ)) / 2 := by
    intro z hz v
    have h_step_hyp_52890 : HasFDerivAt H ((fderiv ℂ H z).restrictScalars ℝ) z :=
      ((hH z hz).differentiableAt.hasFDerivAt).restrictScalars ℝ
    have hcc : HasFDerivAt (fun z => ((c z : ℝ) : ℂ)) (ofRealCLM.comp (fderiv ℝ c z)) z :=
      ofRealCLM.hasFDerivAt.comp z ((hcd z).differentiableAt.hasFDerivAt)
    have hgd := hcc.mul h_step_hyp_52890
    have hfd : fderiv ℝ g z = ((c z : ℝ) : ℂ) • (fderiv ℂ H z).restrictScalars ℝ +
        H z • ofRealCLM.comp (fderiv ℝ c z) := hgd.fderiv
    simp only [derivDef_32, hfd, add_apply, smul_apply, smul_eq_mul,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_restrictScalars', map_smul, ofRealCLM_apply]
    linear_combination (((c z : ℝ) : ℂ) * fderiv ℂ H z v / 2) * I_mul_I
  have h_norm_lt_hyp_44 : ∀ z, ρ / 2 < ‖z - y‖ → ∀ v, derivDef_32 g z v = 0 := by
    intro z hz v
    have : fderiv ℝ g z = 0 := by
      rw [(witt_subspace_eq_zero_lem_174 z hz).fderiv_eq]
      exact fderiv_const_apply 0
    simp [derivDef_32, this]
  refine ⟨?_, hcs, h_supp_subset_hyp_36, fun z hz => by
    show ((c z : ℝ) : ℂ) * H z = H z
    rw [matrix_linear_le_lem_796 z hz]
    simp, fun z => ?_⟩
  · rw [contDiff_iff_contDiffAt]
    intro z
    by_cases hz : z ∈ ball y ρ
    · have h_lt_hyp_1960 : ContDiffAt ℝ ∞ H z := ((hH z hz).contDiffAt).restrict_scalars ℝ
      have hc' : ContDiffAt ℝ ∞ (fun z => ((c z : ℝ) : ℂ)) z :=
        (ofRealCLM.contDiff.comp (hχ.comp ((contDiff_id.sub contDiff_const).const_smul ρ⁻¹))).contDiffAt
      exact hc'.mul h_lt_hyp_1960
    · have : ρ / 2 < ‖z - y‖ := by
        rw [mem_ball_iff_norm, not_lt] at hz
        linarith
      exact contDiffAt_const.congr_of_eventuallyEq (witt_subspace_eq_zero_lem_174 z this)
  · have h_step_hyp_46254 : ∀ f : Fin n → ℂ, (∀ j, f j = 0) → matrixNormSumDef f = 0 := by
      intro f hf
      simp [matrixNormSumDef, hf]
    by_cases hout : ρ / 2 < ‖z - y‖
    · rw [h_step_hyp_46254 _ fun j => h_norm_lt_hyp_44 z hout _]
      split_ifs <;> [positivity; exact le_rfl]
    have core_arithmetic_prop_lem_2620 : z ∈ ball y ρ := by
      rw [mem_ball_iff_norm]
      linarith
    by_cases h_norm_lt_hyp_26 : ‖z - y‖ < δ * ρ
    · have hc0 : fderiv ℝ c z = 0 := by
        have : c =ᶠ[𝓝 z] fun _ => 1 :=
          Filter.eventually_of_mem (isOpen_ball.mem_nhds (mem_ball_iff_norm.mpr h_norm_lt_hyp_26)) matrix_linear_le_lem_796
        rw [this.fderiv_eq]
        exact fderiv_const_apply 1
      rw [h_step_hyp_46254 _ fun j => by rw [sumDef_264 z core_arithmetic_prop_lem_2620, hc0]; simp]
      split_ifs <;> [positivity; exact le_rfl]
    simp only [not_lt.mp h_norm_lt_hyp_26, not_lt.mp hout, and_self, ↓reduceIte]
    have hK0 : 0 ≤ K := (norm_nonneg _).trans (hK 0)
    have hj : ∀ j, ‖derivDef_32 g z (convexMeasureDef_898 j)‖ ≤ ‖H z‖ * (K / ρ) := by
      intro j
      have hax : ‖(convexMeasureDef_898 j : Space2 n)‖ ≤ 1 := by
        refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i => ?_
        by_cases hij : i = j
        · subst hij
          simp [convexMeasureDef_898]
        · simp [convexMeasureDef_898, hij]
      rw [sumDef_264 z core_arithmetic_prop_lem_2620, norm_div, norm_mul, Complex.norm_two]
      have h2 : ‖((fderiv ℝ c z (convexMeasureDef_898 j) : ℝ) : ℂ) + I * ((fderiv ℝ c z (I • convexMeasureDef_898 j) : ℝ) : ℂ)‖ ≤
          K / ρ * ‖(convexMeasureDef_898 j : Space2 n)‖ + K / ρ * ‖I • (convexMeasureDef_898 j : Space2 n)‖ := by
        refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
        · rw [Complex.norm_real, Real.norm_eq_abs]
          exact h_deriv_norm_le_hyp_4 z _
        · rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
          exact h_deriv_norm_le_hyp_4 z _
      rw [norm_smul, Complex.norm_I, one_mul] at h2
      have h_le_hyp_1650 : 0 ≤ K / ρ := div_nonneg hK0 hρ.le
      have h3 : K / ρ * ‖(convexMeasureDef_898 j : Space2 n)‖ ≤ K / ρ := by
        simpa using mul_le_mul_of_nonneg_left hax h_le_hyp_1650
      calc ‖H z‖ * ‖((fderiv ℝ c z (convexMeasureDef_898 j) : ℝ) : ℂ) + I * ((fderiv ℝ c z (I • convexMeasureDef_898 j) : ℝ) : ℂ)‖ / 2
          ≤ ‖H z‖ * (K / ρ + K / ρ) / 2 := by gcongr; linarith
        _ = ‖H z‖ * (K / ρ) := by ring
    calc matrixNormSumDef (fun j => derivDef_32 g z (convexMeasureDef_898 j)) = ∑ j : Fin n, ‖derivDef_32 g z (convexMeasureDef_898 j)‖ ^ 2 := rfl
      _ ≤ ∑ _j : Fin n, (‖H z‖ * (K / ρ)) ^ 2 := by
          gcongr with j
          exact hj j
      _ = n * K ^ 2 / ρ ^ 2 * ‖H z‖ ^ 2 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          field_simp

end Arithmetic2.Hyperbolic.ComplexAnalyticNs130
