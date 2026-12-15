import Mathlib
import Proofs.MatrixLinear.ADiffOnDiff

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace PolynomialRingsNs360.A.ComplexAnalyticNs116

open Complex Metric Filter Topology

theorem norm_le_lem_228 (f : ℂ → ℂ) (ζ : ℂ) (ρ M : ℝ) (hρ : 0 < ρ)
    (hf : DiffContOnCl ℂ f (ball ζ ρ)) (hM : ∀ t ∈ closedBall ζ ρ, ‖f t‖ ≤ M) (l : ℕ) :
    ‖PolynomialRingsNs360.artinGaloisDef_152 l f ζ‖ * ρ ^ l ≤ M := by
  have h := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le l hρ hf
    (fun z hz => hM z (sphere_subset_closedBall hz))
  have hfac : (0 : ℝ) < l.factorial := by exact_mod_cast Nat.factorial_pos l
  have h_le_hyp_9478 : 0 < ρ ^ l := pow_pos hρ l
  rw [le_div_iff₀ h_le_hyp_9478] at h
  have e1 : ‖PolynomialRingsNs360.artinGaloisDef_152 l f ζ‖ = (l.factorial : ℝ)⁻¹ * ‖iteratedDeriv l f ζ‖ := by
    rw [PolynomialRingsNs360.artinGaloisDef_152, norm_smul, norm_inv, Complex.norm_natCast]
  rw [e1]
  calc (l.factorial : ℝ)⁻¹ * ‖iteratedDeriv l f ζ‖ * ρ ^ l
      = (l.factorial : ℝ)⁻¹ * (‖iteratedDeriv l f ζ‖ * ρ ^ l) := by ring
    _ ≤ (l.factorial : ℝ)⁻¹ * (l.factorial * M) :=
        mul_le_mul_of_nonneg_left h (inv_nonneg.mpr hfac.le)
    _ = M := by field_simp

theorem norm_sum_le_lem_8 (f : ℂ → ℂ) (ζ : ℂ) (ρ M : ℝ) (hρ : 0 < ρ)
    (hf : DiffContOnCl ℂ f (ball ζ ρ)) (hM : ∀ t ∈ closedBall ζ ρ, ‖f t‖ ≤ M) (n : ℕ) (t : ℂ)
    (ht : ‖t - ζ‖ ≤ ρ / 2) :
    ‖f t - ∑ j ∈ Finset.range n, PolynomialRingsNs360.artinGaloisDef_152 j f ζ * (t - ζ) ^ j‖ ≤ 2 * M * (‖t - ζ‖ / ρ) ^ n := by
  have val_prod_le_lem_4 : t ∈ ball ζ ρ := by
    rw [mem_ball, dist_eq_norm]
    linarith
  have hs := Complex.hasSum_taylorSeries_on_ball hf.differentiableOn val_prod_le_lem_4
  have hs' : HasSum (fun j : ℕ => PolynomialRingsNs360.artinGaloisDef_152 j f ζ * (t - ζ) ^ j) (f t) := by
    have e : (fun j : ℕ => PolynomialRingsNs360.artinGaloisDef_152 j f ζ * (t - ζ) ^ j) =
        (fun n : ℕ => ((n.factorial : ℂ))⁻¹ • (t - ζ) ^ n • iteratedDeriv n f ζ) := by
      funext j
      rw [PolynomialRingsNs360.artinGaloisDef_152, smul_eq_mul, smul_eq_mul, smul_eq_mul]
      ring
    rw [e]
    exact hs
  have htail := (hasSum_nat_add_iff' n).mpr hs'
  have prop_fld_1538 : 0 ≤ M := (norm_nonneg _).trans (hM ζ (mem_closedBall_self hρ.le))
  generalize h_step_hyp_2560 : ‖t - ζ‖ = s at ht ⊢
  have hs0 : 0 ≤ s := h_step_hyp_2560 ▸ norm_nonneg _
  have hx0 : 0 ≤ s / ρ := div_nonneg hs0 hρ.le
  have hx1 : s / ρ ≤ 1 / 2 := by
    rw [div_le_iff₀ hρ]
    linarith
  have hg : HasSum (fun j : ℕ => M * (s / ρ) ^ n * (s / ρ) ^ j) (M * (s / ρ) ^ n * (1 - s / ρ)⁻¹) :=
    (hasSum_geometric_of_lt_one hx0 (by linarith)).mul_left (M * (s / ρ) ^ n)
  have hb : ∀ j : ℕ, ‖PolynomialRingsNs360.artinGaloisDef_152 (j + n) f ζ * (t - ζ) ^ (j + n)‖ ≤ M * (s / ρ) ^ n * (s / ρ) ^ j := by
    intro j
    have hc := norm_le_lem_228 f ζ ρ M hρ hf hM (j + n)
    have h_padic_norm_hyp : 0 < ρ ^ (j + n) := pow_pos hρ _
    have e2 : s ^ (j + n) = (s / ρ) ^ (j + n) * ρ ^ (j + n) := by
      rw [div_pow, div_mul_cancel₀ _ h_padic_norm_hyp.ne']
    rw [norm_mul, norm_pow, h_step_hyp_2560, e2]
    calc ‖PolynomialRingsNs360.artinGaloisDef_152 (j + n) f ζ‖ * ((s / ρ) ^ (j + n) * ρ ^ (j + n))
        = (s / ρ) ^ (j + n) * (‖PolynomialRingsNs360.artinGaloisDef_152 (j + n) f ζ‖ * ρ ^ (j + n)) := by ring
      _ ≤ (s / ρ) ^ (j + n) * M := mul_le_mul_of_nonneg_left hc (pow_nonneg hx0 _)
      _ = M * (s / ρ) ^ n * (s / ρ) ^ j := by rw [pow_add]; ring
  have hle := htail.norm_le_of_bounded hg hb
  have h2 : (1 - s / ρ)⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ (by linarith) (by norm_num)]
    norm_num
    linarith
  calc _ ≤ M * (s / ρ) ^ n * (1 - s / ρ)⁻¹ := hle
    _ ≤ M * (s / ρ) ^ n * 2 := mul_le_mul_of_nonneg_left h2 (mul_nonneg prop_fld_1538 (pow_nonneg hx0 n))
    _ = 2 * M * (s / ρ) ^ n := by ring

theorem norm_sum_exists_lem (μ : ℕ) (κ ρ : ℝ) (f : ℂ → ℂ) (ζ : ℂ) (hρ : 0 < ρ) (val_fld_256 : PolynomialRingsNs360.A.IsDiffOnDiffNormExistsPred μ κ ρ f ζ)
    (t : ℂ) (ht : ‖t - ζ‖ ≤ ρ / 2) :
    ∃ l ≤ μ, ‖f t - ∑ j ∈ Finset.range (μ + 1), PolynomialRingsNs360.artinGaloisDef_152 j f ζ * (t - ζ) ^ j‖ ≤
      2 * κ * (‖t - ζ‖ / ρ) * (‖PolynomialRingsNs360.artinGaloisDef_152 l f ζ‖ * ‖t - ζ‖ ^ l) := by
  obtain ⟨hκ, hdiff, l, h_step_hyp_36690, -, hbound⟩ := val_fld_256
  refine ⟨l, h_step_hyp_36690, ?_⟩
  have h_step_hyp_42794 : DiffContOnCl ℂ f (ball ζ ρ) :=
    (hdiff.mono (closure_ball_subset_closedBall.trans
      (closedBall_subset_ball (by linarith)))).diffContOnCl
  have h := norm_sum_le_lem_8 f ζ ρ (κ * ‖PolynomialRingsNs360.artinGaloisDef_152 l f ζ‖ * ρ ^ l) hρ h_step_hyp_42794 hbound (μ + 1) t ht
  refine h.trans ?_
  generalize h_step_hyp_2560 : ‖t - ζ‖ = s at ht ⊢
  have h_ne_zero_hyp_1368 := norm_nonneg (PolynomialRingsNs360.artinGaloisDef_152 l f ζ)
  generalize ‖PolynomialRingsNs360.artinGaloisDef_152 l f ζ‖ = A at h_ne_zero_hyp_1368 ⊢
  have hs0 : 0 ≤ s := h_step_hyp_2560 ▸ norm_nonneg _
  have hx0 : 0 ≤ s / ρ := div_nonneg hs0 hρ.le
  have hx1 : s / ρ ≤ 1 := by
    rw [div_le_iff₀ hρ]
    linarith
  have h_le_hyp_5262 : 0 ≤ κ := by linarith
  have deriv_coeff_nat_deg_le_lem_6 : (s / ρ) ^ (μ + 1) ≤ (s / ρ) ^ (l + 1) :=
    pow_le_pow_of_le_one hx0 hx1 (by omega)
  have hnn : 0 ≤ 2 * (κ * A * ρ ^ l) :=
    mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg h_le_hyp_5262 h_ne_zero_hyp_1368) (pow_nonneg hρ.le l))
  calc 2 * (κ * A * ρ ^ l) * (s / ρ) ^ (μ + 1) ≤ 2 * (κ * A * ρ ^ l) * (s / ρ) ^ (l + 1) :=
        mul_le_mul_of_nonneg_left deriv_coeff_nat_deg_le_lem_6 hnn
    _ = 2 * κ * (s / ρ) * (A * s ^ l) := by
        rw [pow_succ, div_pow]
        field_simp

theorem complex_analytic_eq_lem_792 : IsOpen PolynomialRingsNs360.MatrixLinearNs4 := isOpen_lt continuous_const Complex.continuous_im

theorem convex_abs_lt_lem : IsPreconnected PolynomialRingsNs360.MatrixLinearNs4 := by
  have h : Convex ℝ {w : ℂ | (0 : ℝ) < Complex.imLm w} :=
    convex_halfSpace_gt Complex.imLm.isLinear 0
  exact h.isPreconnected

theorem abs_eq_zero_of_diff_on_diff_lem_2 (f : ℂ → ℂ) (hf : DifferentiableOn ℂ f PolynomialRingsNs360.MatrixLinearNs4) (p : ℂ)
    (hp : p ∈ PolynomialRingsNs360.MatrixLinearNs4) (hfp : f p ≠ 0) : {u | u ∈ PolynomialRingsNs360.MatrixLinearNs4 ∧ f u = 0}.Countable := by
  have hA : AnalyticOnNhd ℂ f PolynomialRingsNs360.MatrixLinearNs4 := hf.analyticOnNhd complex_analytic_eq_lem_792
  apply (HereditarilyLindelofSpace.isLindelof _).countable_of_isDiscrete
  refine IsDiscrete.of_nhdsWithin fun x hx => ?_
  have h : ∀ᶠ z in 𝓝[≠] x, f z ≠ 0 := by
    rcases (hA x hx.1).eventually_eq_zero_or_eventually_ne_zero with h | h
    · exact absurd (hA.eqOn_zero_of_preconnected_of_eventuallyEq_zero convex_abs_lt_lem hx.1 h hp)
        hfp
    · exact h
  rw [le_pure_iff, mem_nhdsWithin_iff_eventually]
  rw [eventually_nhdsWithin_iff] at h
  filter_upwards [h] with z hz h_eq_hyp_194
  by_contra coeff_ne_zero_of_val_lem
  exact hz coeff_ne_zero_of_val_lem h_eq_hyp_194.2

end PolynomialRingsNs360.A.ComplexAnalyticNs116

namespace PolynomialRingsNs360.A

theorem complex_analytic_eq_lem_20 : PolynomialRingsNs360.A.IsNormLePred42 := fun f ζ ρ M hρ hf hM l =>
  ComplexAnalyticNs116.norm_le_lem_228 f ζ ρ M hρ hf hM l

theorem complex_analytic_eq_lem_552 : PolynomialRingsNs360.A.IsNormSumLePred14 := fun f ζ ρ M hρ hf hM n t ht =>
  ComplexAnalyticNs116.norm_sum_le_lem_8 f ζ ρ M hρ hf hM n t ht

theorem complex_analytic_eq_lem_776 : PolynomialRingsNs360.A.IsNormSumExistsPred := fun μ κ ρ f ζ hρ val_fld_256 t ht =>
  ComplexAnalyticNs116.norm_sum_exists_lem μ κ ρ f ζ hρ val_fld_256 t ht

theorem complex_analytic_eq_lem_272 : PolynomialRingsNs360.A.IsDiffOnDiffAbsExistsPred := fun f hf ⟨p, hp, hfp⟩ =>
  ComplexAnalyticNs116.abs_eq_zero_of_diff_on_diff_lem_2 f hf p hp hfp

end PolynomialRingsNs360.A
