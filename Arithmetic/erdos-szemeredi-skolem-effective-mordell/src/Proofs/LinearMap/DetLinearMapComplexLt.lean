module
public import Proofs.Convex.ConvexDerivationMatrix
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

@[expose] public section

noncomputable section

namespace aux_sym_5167.AuxStruct51

theorem AuxNs6910.complex_deriv_lt_lem_3 {ι : Type} [Fintype ι] [DecidableEq ι] {U : TopologicalSpace.Opens (ι → ℂ)}
    (f : ι → AuxNs6910 U) (x₀ : U) (h : (AuxNs6910.aux_sym_343 f).1 x₀ ≠ 0) :
    ∃ (r : ℝ) (ψ : (ι → ℂ) → ι → ℂ), 0 < r ∧ DifferentiableOn ℂ ψ (Metric.ball (fun i => (f i).1 x₀) r) ∧
      ψ (fun i => (f i).1 x₀) = x₀.1 ∧ ∀ v ∈ Metric.ball (fun i => (f i).1 x₀) r,
        ∃ aux_sym_6589 : ψ v ∈ U, ∀ i, (f i).1 ⟨ψ v, aux_sym_6589⟩ = v i := by
  let F : (ι → ℂ) → ι → ℂ := fun x i => AuxNs6910.aux_sym_383 (f i) x
  have h_step_54226 : ContDiffOn ℂ ((⊤ : ℕ∞) : WithTop ℕ∞) F U := contDiffOn_pi.2 fun i => AuxNs6910.complex_lem_50 (f i)
  have aux_sym_2568 : ContDiffAt ℂ 1 F x₀ := (h_step_54226.contDiffAt (U.isOpen.mem_nhds x₀.2)).of_le (by exact_mod_cast le_top)
  have hdiff : ∀ i, DifferentiableAt ℂ (AuxNs6910.aux_sym_383 (f i)) x₀ :=
    fun i => AuxNs6910.complex_deriv_lem_153 (f i) x₀.2
  have aux_sym_6395 : LinearMap.det (fderiv ℂ F x₀ : (ι → ℂ) →ₗ[ℂ] ι → ℂ) ≠ 0 := by
    rw [AuxNs6910.matrix_det_lem_21] at h
    rw [← LinearMap.det_toMatrix']
    convert h using 2
    ext s t
    simp [LinearMap.toMatrix'_apply, F, fderiv_pi hdiff]
  let e : (ι → ℂ) ≃L[ℂ] ι → ℂ := (LinearMap.equivOfDetNeZero _ aux_sym_6395).toContinuousLinearEquiv
  have he : (e : (ι → ℂ) →L[ℂ] ι → ℂ) = fderiv ℂ F x₀ := rfl
  have hF' : HasFDerivAt F (e : (ι → ℂ) →L[ℂ] ι → ℂ) x₀ := by
    rw [he]
    exact (aux_sym_2568.differentiableAt one_ne_zero).hasFDerivAt
  have hs : HasStrictFDerivAt F (e : (ι → ℂ) →L[ℂ] ι → ℂ) x₀ := aux_sym_2568.hasStrictFDerivAt' hF' one_ne_zero
  have h_step_20810 : ContDiffAt ℂ 1 (hs.localInverse F e x₀) (F x₀) := aux_sym_2568.to_localInverse hF' one_ne_zero
  have hx₀ : F x₀ = fun i => (f i).1 x₀ := funext fun i => AuxNs6910.aux_eq_lem_12587 (f i) x₀
  have hU : hs.localInverse F e x₀ ⁻¹' U ∈ nhds (F x₀) := by
    apply hs.localInverse_continuousAt.preimage_mem_nhds
    rw [hs.localInverse_apply_image]
    exact U.isOpen.mem_nhds x₀.2
  have aux_sym_398 : ∀ᶠ y in nhds (F x₀), DifferentiableAt ℂ (hs.localInverse F e x₀) y ∧
      hs.localInverse F e x₀ y ∈ U ∧ F (hs.localInverse F e x₀ y) = y := by
    filter_upwards [h_step_20810.eventually (by simp), hs.eventually_right_inverse, hU] with y h₁ h₂ h₃
    exact ⟨h₁.differentiableAt one_ne_zero, h₃, h₂⟩
  rw [hx₀] at aux_sym_398
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.1 aux_sym_398
  refine ⟨r, hs.localInverse F e x₀, hr, fun y hy => (hball y hy).1.differentiableWithinAt, ?_,
    fun v aux_sym_6589 => ⟨(hball v aux_sym_6589).2.1, fun i => ?_⟩⟩
  · rw [← hx₀]
    exact hs.localInverse_apply_image
  · rw [← AuxNs6910.aux_eq_lem_12587]
    exact congrFun (hball v aux_sym_6589).2.2 i

end aux_sym_5167.AuxStruct51
