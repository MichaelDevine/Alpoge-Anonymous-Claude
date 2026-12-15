module
public import Proofs.MatrixLinear.PolynomialRingsNs260MatrixLinearNs2920
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

@[expose] public section

noncomputable section

namespace Arithmetic2.PolynomialRingsNs260

theorem MatrixLinearNs2920.matrix_linear_mem_of_diff_on_diff_lem {ι : Type} [Fintype ι] [DecidableEq ι] {U : TopologicalSpace.Opens (ι → ℂ)}
    (f : ι → MatrixLinearNs2920 U) (x₀ : U) (h : (MatrixLinearNs2920.matrixDetDerivDef f).1 x₀ ≠ 0) :
    ∃ (r : ℝ) (ψ : (ι → ℂ) → ι → ℂ), 0 < r ∧ DifferentiableOn ℂ ψ (Metric.ball (fun i => (f i).1 x₀) r) ∧
      ψ (fun i => (f i).1 x₀) = x₀.1 ∧ ∀ v ∈ Metric.ball (fun i => (f i).1 x₀) r,
        ∃ core_arithmetic_eq_lem_15176 : ψ v ∈ U, ∀ i, (f i).1 ⟨ψ v, core_arithmetic_eq_lem_15176⟩ = v i := by
  let F : (ι → ℂ) → ι → ℂ := fun x i => MatrixLinearNs2920.extend_2 (f i) x
  have h_step_hyp_61286 : ContDiffOn ℂ ((⊤ : ℕ∞) : WithTop ℕ∞) F U := contDiffOn_pi.2 fun i => MatrixLinearNs2920.matrix_linear_eq_lem_1984 (f i)
  have val_fld_1424 : ContDiffAt ℂ 1 F x₀ := (h_step_hyp_61286.contDiffAt (U.isOpen.mem_nhds x₀.2)).of_le (by exact_mod_cast le_top)
  have hdiff : ∀ i, DifferentiableAt ℂ (MatrixLinearNs2920.extend_2 (f i)) x₀ :=
    fun i => MatrixLinearNs2920.diff_prop_lem_32 (f i) x₀.2
  have diff_det_eq_of_matrix_lem_6 : LinearMap.det (fderiv ℂ F x₀ : (ι → ℂ) →ₗ[ℂ] ι → ℂ) ≠ 0 := by
    rw [MatrixLinearNs2920.matrix_det_deriv_eq_lem_14] at h
    rw [← LinearMap.det_toMatrix']
    convert h using 2
    ext s t
    simp [LinearMap.toMatrix'_apply, F, fderiv_pi hdiff]
  let e : (ι → ℂ) ≃L[ℂ] ι → ℂ := (LinearMap.equivOfDetNeZero _ diff_det_eq_of_matrix_lem_6).toContinuousLinearEquiv
  have he : (e : (ι → ℂ) →L[ℂ] ι → ℂ) = fderiv ℂ F x₀ := rfl
  have hF' : HasFDerivAt F (e : (ι → ℂ) →L[ℂ] ι → ℂ) x₀ := by
    rw [he]
    exact (val_fld_1424.differentiableAt one_ne_zero).hasFDerivAt
  have hs : HasStrictFDerivAt F (e : (ι → ℂ) →L[ℂ] ι → ℂ) x₀ := val_fld_1424.hasStrictFDerivAt' hF' one_ne_zero
  have h_step_hyp_23498 : ContDiffAt ℂ 1 (hs.localInverse F e x₀) (F x₀) := val_fld_1424.to_localInverse hF' one_ne_zero
  have hx₀ : F x₀ = fun i => (f i).1 x₀ := funext fun i => MatrixLinearNs2920.matrix_linear_eq_lem_10724 (f i) x₀
  have hU : hs.localInverse F e x₀ ⁻¹' U ∈ nhds (F x₀) := by
    apply hs.localInverse_continuousAt.preimage_mem_nhds
    rw [hs.localInverse_apply_image]
    exact U.isOpen.mem_nhds x₀.2
  have matrix_linear_eq_of_mvpoly_poly_lem_12 : ∀ᶠ y in nhds (F x₀), DifferentiableAt ℂ (hs.localInverse F e x₀) y ∧
      hs.localInverse F e x₀ y ∈ U ∧ F (hs.localInverse F e x₀ y) = y := by
    filter_upwards [h_step_hyp_23498.eventually (by simp), hs.eventually_right_inverse, hU] with y h₁ h₂ h₃
    exact ⟨h₁.differentiableAt one_ne_zero, h₃, h₂⟩
  rw [hx₀] at matrix_linear_eq_of_mvpoly_poly_lem_12
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.1 matrix_linear_eq_of_mvpoly_poly_lem_12
  refine ⟨r, hs.localInverse F e x₀, hr, fun y hy => (hball y hy).1.differentiableWithinAt, ?_,
    fun v core_arithmetic_eq_lem_15176 => ⟨(hball v core_arithmetic_eq_lem_15176).2.1, fun i => ?_⟩⟩
  · rw [← hx₀]
    exact hs.localInverse_apply_image
  · rw [← MatrixLinearNs2920.matrix_linear_eq_lem_10724]
    exact congrFun (hball v core_arithmetic_eq_lem_15176).2.2 i

end Arithmetic2.PolynomialRingsNs260
