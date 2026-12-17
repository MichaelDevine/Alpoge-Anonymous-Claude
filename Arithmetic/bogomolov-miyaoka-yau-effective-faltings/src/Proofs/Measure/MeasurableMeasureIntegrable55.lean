import Proofs.General.AuxLemmas735

noncomputable section

namespace aux_sym_5167.AuxNs4944

open aux_sym_5167.AuxNs4562

namespace AuxNs2575

open MeasureTheory

theorem integrable_complex_lem_8 (R : ℝ) :
    IntegrableOn (fun z : ℂ => ‖z‖⁻¹) (Metric.ball (0 : ℂ) R) := by
  refine integrableOn_ball_of_norm_le_rpow (μ := volume)
    (by rw [Complex.finrank_real_complex]; norm_num) (C := 1) (α := 1)
    (by rw [Complex.finrank_real_complex]; norm_num) ?_ ?_
  · refine Filter.Eventually.of_forall fun x => ?_
    rw [Real.rpow_neg_one, one_mul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.2 (norm_nonneg _))]
  · exact (continuous_norm.measurable.inv).aestronglyMeasurable

theorem integrable_complex_lem_3 (R : ℝ) (b : Prop) [Decidable b] :
    Integrable ((Metric.ball (0 : ℂ) R).indicator fun z => if b then (1 : ℝ) else ‖z‖⁻¹) := by
  rw [integrable_indicator_iff measurableSet_ball]
  by_cases hb : b
  · simp only [hb, ite_true]
    exact integrableOn_const measure_ball_lt_top.ne
  · simp only [hb, ite_false]
    exact integrable_complex_lem_8 R

theorem aux_decl_21 : integrableComplexContinuousDef := by
  intro n U C g l hU hC h_step_43362 hg h_step_46364
  classical
  obtain ⟨M, hM⟩ := hC.exists_bound_of_continuousOn (hg.mono h_step_43362)
  obtain ⟨R, hR⟩ := hC.isBounded.subset_ball (0 : Fin n → ℂ)
  obtain ⟨F, hF⟩ : ∃ F : Fin n → ℂ → ℝ, F = fun i =>
      (Metric.ball (0 : ℂ) R).indicator fun z => if i = l then (1 : ℝ) else ‖z‖⁻¹ := ⟨_, rfl⟩
  have h_step_30909 : ∀ i, Integrable (F i) := fun i => by rw [hF]; exact integrable_complex_lem_3 R (i = l)
  have h_step_52744 : ∀ i z, 0 ≤ F i z := fun i z => by
    rw [hF]
    exact Set.indicator_nonneg (fun z _ => by split_ifs <;> positivity) z
  have h_step_41502 : Integrable (fun w : Fin n → ℂ => ∏ i, F i (w i)) :=
    Integrable.fintype_prod (μ := fun _ => volume) h_step_30909
  have hG : Integrable (fun w : Fin n → ℂ => max M 0 * ∏ i, F i (w i)) := h_step_41502.const_mul _
  have hcont : Continuous (auxDef_259 l : (Fin n → ℂ) → ℂ) := by
    unfold auxDef_259
    fun_prop
  have hmeas : AEStronglyMeasurable (fun w => g w / auxDef_259 l w) (volume.restrict U) := by
    have h1 := hg.aestronglyMeasurable (μ := volume) hU.measurableSet
    have h2 : Measurable (fun w : Fin n → ℂ => (auxDef_259 l w)⁻¹) := hcont.measurable.inv
    simp only [div_eq_mul_inv]
    exact h1.mul h2.aestronglyMeasurable
  refine Integrable.mono' hG.integrableOn hmeas ?_
  filter_upwards [ae_restrict_mem hU.measurableSet] with w hw
  by_cases h_step_52511 : w ∈ C
  · have hball : ∀ i, w i ∈ Metric.ball (0 : ℂ) R := fun i => by
      have h := hR h_step_52511
      rw [mem_ball_zero_iff] at h ⊢
      exact (norm_le_pi_norm w i).trans_lt h
    have aux_sym_8200 : ∏ i, F i (w i) = ∏ i ∈ Finset.univ.erase l, ‖w i‖⁻¹ := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ l)]
      rw [hF]
      simp only [Set.indicator_of_mem (hball _), ite_true, one_mul]
      refine Finset.prod_congr rfl fun i hi => ?_
      simp only [Finset.ne_of_mem_erase hi, ite_false]
    rw [aux_sym_8200, norm_div, auxDef_259, norm_prod, div_eq_mul_inv, ← Finset.prod_inv_distrib]
    exact mul_le_mul_of_nonneg_right ((hM w h_step_52511).trans (le_max_left _ _))
      (Finset.prod_nonneg fun i _ => inv_nonneg.2 (norm_nonneg _))
  · rw [h_step_46364 w ⟨hw, h_step_52511⟩, zero_div, norm_zero]
    exact mul_nonneg (le_max_right _ _) (Finset.prod_nonneg fun i _ => h_step_52744 i (w i))

end AuxNs2575

theorem AuxNs2575 : integrableComplexContinuousDef := by
  exact AuxNs2575.aux_decl_21

end aux_sym_5167.AuxNs4944
