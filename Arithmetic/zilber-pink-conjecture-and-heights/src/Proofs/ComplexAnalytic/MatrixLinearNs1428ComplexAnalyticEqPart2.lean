import Mathlib
import Proofs.MatrixLinear.MatrixLinearNs1428ConstantZero

set_option autoImplicit false
noncomputable section
open Matrix Complex Filter Topology Metric
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
namespace MatrixLinearNs2372.MatrixLinearNs1428

private lemma complex_analytic_eq_lem_228 {g : ℕ} (matrix_eq_zero_lem_168 : IsAnalyticMatrixMatrixEqPred ℝ (IsAbsExistsPred380 (g := g)) (ArtinGaloisNs2080 g)) (α : ℂ → complexAnalyticDef_90 g)
    (u : ℂ) (hα : AnalyticAt ℂ α u) (hu : α u ∈ ArtinGaloisNs2080 g) (φ : AbelianHeightsNs14 g ℝ →ₗ[ℝ] ℝ) :
    AnalyticAt ℝ (fun z => φ (IsAbsExistsPred380 (α z))) u := by
  classical
  have hα' : AnalyticAt ℝ α u := hα.restrictScalars (𝕜 := ℝ)
  have h_step_hyp_1538 : ∀ i j, AnalyticAt ℝ (fun z => IsAbsExistsPred380 (α z) i j) u := fun i j =>
    (matrix_eq_zero_lem_168 i j (α u) hu).comp hα'
  have matrix_linear_eq_lem_5150 : (fun z => φ (IsAbsExistsPred380 (α z))) =
      fun z => ∑ i, ∑ j, IsAbsExistsPred380 (α z) i j * φ (Matrix.single i j 1) := by
    funext z
    conv_lhs => rw [Matrix.matrix_eq_sum_single (IsAbsExistsPred380 (α z))]
    simp only [map_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [← smul_eq_mul, ← map_smul, Matrix.smul_single, smul_eq_mul, mul_one]
  rw [matrix_linear_eq_lem_5150]
  refine Finset.analyticAt_fun_sum _ fun i _ => ?_
  refine Finset.analyticAt_fun_sum _ fun j _ => ?_
  exact (h_step_hyp_1538 i j).mul analyticAt_const

theorem complex_analytic_eq_lem_950 : core_arithmetic_eq_lem_13350 := by
  intro mvpolyPolyDef_950 prop_fld_68 val_fld_3018 g α Δ L hΔ hα hmaps core_arithmetic_eq_lem_20322 hu2 hN hL matrix_linear_eq_of_mvpoly_poly_lem_12
  have matrix_eq_zero_lem_168 : IsAnalyticMatrixMatrixEqPred ℝ (IsAbsExistsPred380 (g := g)) (ArtinGaloisNs2080 g) := (prop_fld_68 g).2.1
  have hdiff : ∀ u ∈ Δ, IsAbsExistsPred380 (α u) - IsAbsExistsPred380 (α core_arithmetic_eq_lem_20322) ∈ L := by
    intro u hu
    refine (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff L _).1 fun φ hφ => ?_
    have h_mvpoly_poly_hyp_50 : ∀ x ∈ L, φ x = 0 := fun x hx => (Submodule.mem_dualAnnihilator φ).1 hφ x hx
    have han : AnalyticOnNhd ℝ (fun z => φ (IsAbsExistsPred380 (α z)) - φ (IsAbsExistsPred380 (α core_arithmetic_eq_lem_20322))) Δ := fun z hz =>
      (complex_analytic_eq_lem_228 matrix_eq_zero_lem_168 α z (hα z hz) (hmaps hz) φ).sub analyticAt_const
    have witt_subspace_eq_zero_lem_174 : (fun z => φ (IsAbsExistsPred380 (α z)) - φ (IsAbsExistsPred380 (α core_arithmetic_eq_lem_20322))) =ᶠ[𝓝 core_arithmetic_eq_lem_20322] 0 := by
      filter_upwards [matrix_linear_eq_of_mvpoly_poly_lem_12] with z hz
      simp [← map_sub, h_mvpoly_poly_hyp_50 _ hz]
    have := han.eqOn_zero_of_preconnected_of_eventuallyEq_zero hΔ hu2 witt_subspace_eq_zero_lem_174 hu
    simpa [← map_sub] using this
  have hnorm : ∀ u ∈ Δ, PolynomialRingsNs74 (IsAbsExistsPred380 (α u)) L := by
    intro u hu a ha
    have hd := hdiff u hu
    have key : IsAbsExistsPred380 (α u) * a - a * IsAbsExistsPred380 (α u) =
        (IsAbsExistsPred380 (α core_arithmetic_eq_lem_20322) * a - a * IsAbsExistsPred380 (α core_arithmetic_eq_lem_20322)) +
          ((IsAbsExistsPred380 (α u) - IsAbsExistsPred380 (α core_arithmetic_eq_lem_20322)) * a - a * (IsAbsExistsPred380 (α u) - IsAbsExistsPred380 (α core_arithmetic_eq_lem_20322))) := by
      noncomm_ring
    rw [key]
    exact L.add_mem (hN a ha) (hL _ hd a ha)
  have hsq : ∀ u ∈ Δ, IsAbsExistsPred380 (α u) * IsAbsExistsPred380 (α u) = -1 := fun u hu =>
    ((mvpolyPolyDef_950 g (sym (α u)) (hmaps hu)).2.1).1
  have hcont : ContinuousOn (fun u => IsAbsExistsPred380 (α u)) Δ := by
    refine continuousOn_pi.2 fun i => continuousOn_pi.2 fun j => ?_
    intro u hu
    exact (matrix_eq_zero_lem_168 i j (α u) (hmaps hu)).continuousAt.comp
      ((hα u hu).restrictScalars (𝕜 := ℝ)).continuousAt |>.continuousWithinAt
  intro u hu
  exact ⟨hnorm u hu, hdiff u hu,
    val_fld_3018 g ℂ Δ (fun u => IsAbsExistsPred380 (α u)) L hΔ hcont (fun x hx => ⟨hsq x hx, hnorm x hx⟩) u hu core_arithmetic_eq_lem_20322 hu2⟩

end MatrixLinearNs2372.MatrixLinearNs1428
