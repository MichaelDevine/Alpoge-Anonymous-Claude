import Mathlib
import Proofs.Convex.ConvexMvpolyMatrix6

set_option autoImplicit false
noncomputable section
open Matrix Complex Filter Topology Metric
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
namespace aux_sym_9078.aux_sym_5475

private lemma analytic_of_linear_map_complex_lem {g : ℕ} (aux_sym_5952 : matrixDef_329 ℝ (aux_sym_10930 (g := g)) (aux_sym_7103 g)) (α : ℂ → complexDef_360 g)
    (u : ℂ) (hα : AnalyticAt ℂ α u) (hu : α u ∈ aux_sym_7103 g) (φ : AuxNs196 g ℝ →ₗ[ℝ] ℝ) :
    AnalyticAt ℝ (fun z => φ (aux_sym_10930 (α z))) u := by
  classical
  have hα' : AnalyticAt ℝ α u := hα.restrictScalars (𝕜 := ℝ)
  have h_step_1308 : ∀ i j, AnalyticAt ℝ (fun z => aux_sym_10930 (α z) i j) u := fun i j =>
    (aux_sym_5952 i j (α u) hu).comp hα'
  have aux_sym_4200 : (fun z => φ (aux_sym_10930 (α z))) =
      fun z => ∑ i, ∑ j, aux_sym_10930 (α z) i j * φ (Matrix.single i j 1) := by
    funext z
    conv_lhs => rw [Matrix.matrix_eq_sum_single (aux_sym_10930 (α z))]
    simp only [map_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [← smul_eq_mul, ← map_smul, Matrix.smul_single, smul_eq_mul, mul_one]
  rw [aux_sym_4200]
  refine Finset.analyticAt_fun_sum _ fun i _ => ?_
  refine Finset.analyticAt_fun_sum _ fun j _ => ?_
  exact (h_step_1308 i j).mul analyticAt_const

theorem aux_lem_30714 : aux_decl_736 := by
  intro aux_sym_7167 aux_sym_725 aux_sym_5123 g α Δ L hΔ hα hmaps aux_sym_8753 hu2 hN hL aux_sym_398
  have aux_sym_5952 : matrixDef_329 ℝ (aux_sym_10930 (g := g)) (aux_sym_7103 g) := (aux_sym_725 g).2.1
  have hdiff : ∀ u ∈ Δ, aux_sym_10930 (α u) - aux_sym_10930 (α aux_sym_8753) ∈ L := by
    intro u hu
    refine (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff L _).1 fun φ hφ => ?_
    have h_step_18507 : ∀ x ∈ L, φ x = 0 := fun x hx => (Submodule.mem_dualAnnihilator φ).1 hφ x hx
    have han : AnalyticOnNhd ℝ (fun z => φ (aux_sym_10930 (α z)) - φ (aux_sym_10930 (α aux_sym_8753))) Δ := fun z hz =>
      (analytic_of_linear_map_complex_lem aux_sym_5952 α z (hα z hz) (hmaps hz) φ).sub analyticAt_const
    have aux_sym_6647 : (fun z => φ (aux_sym_10930 (α z)) - φ (aux_sym_10930 (α aux_sym_8753))) =ᶠ[𝓝 aux_sym_8753] 0 := by
      filter_upwards [aux_sym_398] with z hz
      simp [← map_sub, h_step_18507 _ hz]
    have := han.eqOn_zero_of_preconnected_of_eventuallyEq_zero hΔ hu2 aux_sym_6647 hu
    simpa [← map_sub] using this
  have hnorm : ∀ u ∈ Δ, AuxNs285 (aux_sym_10930 (α u)) L := by
    intro u hu a ha
    have hd := hdiff u hu
    have key : aux_sym_10930 (α u) * a - a * aux_sym_10930 (α u) =
        (aux_sym_10930 (α aux_sym_8753) * a - a * aux_sym_10930 (α aux_sym_8753)) +
          ((aux_sym_10930 (α u) - aux_sym_10930 (α aux_sym_8753)) * a - a * (aux_sym_10930 (α u) - aux_sym_10930 (α aux_sym_8753))) := by
      noncomm_ring
    rw [key]
    exact L.add_mem (hN a ha) (hL _ hd a ha)
  have hsq : ∀ u ∈ Δ, aux_sym_10930 (α u) * aux_sym_10930 (α u) = -1 := fun u hu =>
    ((aux_sym_7167 g (sym (α u)) (hmaps hu)).2.1).1
  have hcont : ContinuousOn (fun u => aux_sym_10930 (α u)) Δ := by
    refine continuousOn_pi.2 fun i => continuousOn_pi.2 fun j => ?_
    intro u hu
    exact (aux_sym_5952 i j (α u) (hmaps hu)).continuousAt.comp
      ((hα u hu).restrictScalars (𝕜 := ℝ)).continuousAt |>.continuousWithinAt
  intro u hu
  exact ⟨hnorm u hu, hdiff u hu,
    aux_sym_5123 g ℂ Δ (fun u => aux_sym_10930 (α u)) L hΔ hcont (fun x hx => ⟨hsq x hx, hnorm x hx⟩) u hu aux_sym_8753 hu2⟩

end aux_sym_9078.aux_sym_5475
