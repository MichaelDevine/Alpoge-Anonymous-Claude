import Proofs.General.AuxLemmas957

noncomputable section

open Set Filter Topology Polynomial

namespace aux_sym_5167.aux_sym_7962.AuxNs5779.PolyComplexNs9

private lemma eval_sum_eq_of_complex_lem_2 {d : ℕ} (b : Fin d → ℂ) (z : ℂ) :
    (aux_decl_332 b).eval z = z ^ d + ∑ j, b j * z ^ (j : ℕ) := by
  simp [aux_decl_332, eval_finsetSum]

private lemma deriv_of_complex_continuous_lem_2 {q r : ℂ → ℂ} {w₀ q' : ℂ} (hq : HasDerivAt q q' w₀)
    (aux_sym_2439 : q w₀ = 0) (hr : ContinuousAt r w₀) (hr0 : r w₀ ≠ 0) :
    HasDerivAt (fun w => q w / r w) (q' / r w₀) w₀ := by
  rw [hasDerivAt_iff_tendsto_slope] at hq ⊢
  have h_step_44231 : slope (fun w => q w / r w) w₀ = fun w => slope q w₀ w / r w := by
    funext w
    simp only [slope_def_field, aux_sym_2439, zero_div, sub_zero]
    ring
  rw [h_step_44231]
  exact hq.div (hr.tendsto.mono_left nhdsWithin_le_nhds) hr0

theorem complex_deriv_of_eventually_lem_6 {d : ℕ} {c F : ℂ → Fin d → ℂ} {w₀ : ℂ}
    (hc : DifferentiableAt ℂ c w₀) (hF : ContinuousAt F w₀)
    (hFc : ∀ᶠ w in 𝓝 w₀, aux_decl_332 (c w) = ∏ i, (X - C (F w i)))
    (hinj : Function.Injective (F w₀)) : DifferentiableAt ℂ F w₀ := by
  rw [differentiableAt_pi]
  intro i
  set z₀ := F w₀ i with hz₀
  have hcj : ∀ j, DifferentiableAt ℂ (fun w => c w j) w₀ := differentiableAt_pi.1 hc
  have h_step_28428 : ∀ j, ContinuousAt (fun w => F w j) w₀ := fun j =>
    (continuous_apply j).continuousAt.comp hF
  set q : ℂ → ℂ := fun w => (aux_decl_332 (c w)).eval z₀ with h_step_4024
  set r : ℂ → ℂ := fun w => ∏ j ∈ Finset.univ.erase i, (z₀ - F w j) with h_step_19755
  have hq : DifferentiableAt ℂ q w₀ := by
    simp only [h_step_4024, eval_sum_eq_of_complex_lem_2]
    exact (differentiableAt_const _).add
      (DifferentiableAt.fun_sum fun j _ => (hcj j).mul_const _)
  have hfac : ∀ᶠ w in 𝓝 w₀, q w = (z₀ - F w i) * r w := by
    filter_upwards [hFc] with w hw
    simp only [h_step_4024, h_step_19755, hw, eval_prod, eval_sub, eval_X, eval_C]
    exact (Finset.mul_prod_erase _ (fun j => z₀ - F w j) (Finset.mem_univ i)).symm
  have hr : ContinuousAt r w₀ := by
    simp only [h_step_19755]
    exact tendsto_finsetProd _ fun j _ => (continuousAt_const.sub (h_step_28428 j) : ContinuousAt _ w₀)
  have hr0 : r w₀ ≠ 0 := by
    simp only [h_step_19755]
    refine Finset.prod_ne_zero_iff.2 fun j hj => sub_ne_zero.2 fun h => ?_
    exact (Finset.ne_of_mem_erase hj) (hinj h).symm
  have aux_sym_2439 : q w₀ = 0 := by
    have := hfac.self_of_nhds
    rw [this, hz₀, sub_self, zero_mul]
  have h_step_23729 : ∀ᶠ w in 𝓝 w₀, r w ≠ 0 := hr.eventually_ne hr0
  have heq : (fun w => F w i) =ᶠ[𝓝 w₀] fun w => z₀ - q w / r w := by
    filter_upwards [hfac, h_step_23729] with w hw hw'
    rw [hw, mul_div_cancel_right₀ _ hw']
    ring
  rw [heq.differentiableAt_iff]
  exact (differentiableAt_const _).sub
    (deriv_of_complex_continuous_lem_2 hq.hasDerivAt aux_sym_2439 hr hr0).differentiableAt

end aux_sym_5167.aux_sym_7962.AuxNs5779.PolyComplexNs9
